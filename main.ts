import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// CRC32 table for PNG chunks
const CRC_TABLE = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c >>> 0;
}

function crc32(buf: Uint8Array, start = 0, end = buf.length): number {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function u32be(n: number): Uint8Array {
  const b = new Uint8Array(4);
  b[0] = (n >>> 24) & 0xff;
  b[1] = (n >>> 16) & 0xff;
  b[2] = (n >>> 8) & 0xff;
  b[3] = n & 0xff;
  return b;
}

function readU32be(buf: Uint8Array, off: number): number {
  return ((buf[off] << 24) | (buf[off + 1] << 16) | (buf[off + 2] << 8) | buf[off + 3]) >>> 0;
}

function makeChunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  out[0] = (data.length >>> 24) & 0xff;
  out[1] = (data.length >>> 16) & 0xff;
  out[2] = (data.length >>> 8) & 0xff;
  out[3] = data.length & 0xff;
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  const c = crc32(out, 4, 8 + data.length);
  out[8 + data.length] = (c >>> 24) & 0xff;
  out[9 + data.length] = (c >>> 16) & 0xff;
  out[10 + data.length] = (c >>> 8) & 0xff;
  out[11 + data.length] = c & 0xff;
  return out;
}

const PNG_SIG = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);

function buildPng(chunks: [string, Uint8Array][]): Uint8Array {
  const built = chunks.map(([t, d]) => makeChunk(t, d));
  let total = PNG_SIG.length;
  for (const c of built) total += c.length;
  const out = new Uint8Array(total);
  out.set(PNG_SIG, 0);
  let pos = PNG_SIG.length;
  for (const c of built) {
    out.set(c, pos);
    pos += c.length;
  }
  return out;
}

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function decodeStoredOrRgbaPng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  let pos = 8;
  let width = 0;
  let height = 0;
  let colorType = 6;
  const idatParts: Uint8Array[] = [];
  while (pos + 12 <= bytes.length) {
    const len = readU32be(bytes, pos);
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = readU32be(data, 0);
      height = readU32be(data, 4);
      colorType = data[9];
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  const idat = Buffer.concat(idatParts);
  const raw = inflateSync(idat);
  const bpp = colorType === 6 ? 4 : colorType === 2 ? 3 : colorType === 4 ? 2 : 1;
  const stride = width * bpp;
  const rgba = new Uint8Array(width * height * 4);
  const prev = new Uint8Array(stride);
  const cur = new Uint8Array(stride);

  for (let y = 0; y < height; y++) {
    const rowOff = y * (stride + 1);
    const f = raw[rowOff];
    for (let x = 0; x < stride; x++) {
      const v = raw[rowOff + 1 + x];
      const left = x >= bpp ? cur[x - bpp] : 0;
      const up = prev[x];
      const upleft = x >= bpp ? prev[x - bpp] : 0;
      let val = v;
      if (f === 1) val = (v + left) & 0xff;
      else if (f === 2) val = (v + up) & 0xff;
      else if (f === 3) val = (v + ((left + up) >> 1)) & 0xff;
      else if (f === 4) val = (v + paeth(left, up, upleft)) & 0xff;
      cur[x] = val;
    }
    prev.set(cur);
    const dstOff = y * width * 4;
    if (colorType === 6) {
      rgba.set(cur, dstOff);
    } else if (colorType === 2) {
      for (let x = 0; x < width; x++) {
        rgba[dstOff + x * 4] = cur[x * 3];
        rgba[dstOff + x * 4 + 1] = cur[x * 3 + 1];
        rgba[dstOff + x * 4 + 2] = cur[x * 3 + 2];
        rgba[dstOff + x * 4 + 3] = 255;
      }
    }
  }
  return { width, height, rgba };
}

function applyFilterRow(
  px: Uint8Array,
  rowOff: number,
  prevOff: number,
  stride: number,
  bpp: number,
  f: number,
  out: Uint8Array,
  outOff: number
): number {
  let sad = 0;
  if (f === 0) {
    for (let x = 0; x < stride; x++) {
      const v = px[rowOff + x];
      out[outOff + x] = v;
      sad += v < 128 ? v : 256 - v;
    }
  } else if (f === 1) {
    for (let x = 0; x < stride; x++) {
      const left = x >= bpp ? px[rowOff + x - bpp] : 0;
      const v = (px[rowOff + x] - left) & 0xff;
      out[outOff + x] = v;
      sad += v < 128 ? v : 256 - v;
    }
  } else if (f === 2) {
    for (let x = 0; x < stride; x++) {
      const up = prevOff >= 0 ? px[prevOff + x] : 0;
      const v = (px[rowOff + x] - up) & 0xff;
      out[outOff + x] = v;
      sad += v < 128 ? v : 256 - v;
    }
  } else if (f === 3) {
    for (let x = 0; x < stride; x++) {
      const left = x >= bpp ? px[rowOff + x - bpp] : 0;
      const up = prevOff >= 0 ? px[prevOff + x] : 0;
      const v = (px[rowOff + x] - ((left + up) >> 1)) & 0xff;
      out[outOff + x] = v;
      sad += v < 128 ? v : 256 - v;
    }
  } else {
    for (let x = 0; x < stride; x++) {
      const left = x >= bpp ? px[rowOff + x - bpp] : 0;
      const up = prevOff >= 0 ? px[prevOff + x] : 0;
      const upleft = prevOff >= 0 && x >= bpp ? px[prevOff + x - bpp] : 0;
      const v = (px[rowOff + x] - paeth(left, up, upleft)) & 0xff;
      out[outOff + x] = v;
      sad += v < 128 ? v : 256 - v;
    }
  }
  return sad;
}

function encodeBestFiltered(px: Uint8Array, width: number, height: number, bpp: number, colorType: number, extraChunks: [string, Uint8Array][]): Uint8Array {
  const stride = width * bpp;
  const rowSize = stride + 1;

  // Build adaptive Min-SAD + fixed filter 0 (and 4 for non-palette)
  const candStrategies = colorType === 3 ? [0, -1] : [0, 4, -1];
  const scratch = new Uint8Array(stride);
  let bestCompressed: Uint8Array | null = null;

  for (const strat of candStrategies) {
    const raw = new Uint8Array(rowSize * height);
    for (let y = 0; y < height; y++) {
      const rowOff = y * stride;
      const prevOff = y > 0 ? (y - 1) * stride : -1;
      const outOff = y * rowSize;
      if (strat >= 0) {
        raw[outOff] = strat;
        applyFilterRow(px, rowOff, prevOff, stride, bpp, strat, raw, outOff + 1);
      } else {
        let bestF = 0;
        let bestSad = 0x7fffffff;
        for (let f = 0; f < 5; f++) {
          const sad = applyFilterRow(px, rowOff, prevOff, stride, bpp, f, scratch, 0);
          if (sad < bestSad) {
            bestSad = sad;
            bestF = f;
            raw.set(scratch, outOff + 1);
          }
        }
        raw[outOff] = bestF;
      }
    }
    const comp = new Uint8Array(deflateSync(raw, { level: 9, memLevel: 9, strategy: 0 }));
    if (!bestCompressed || comp.length < bestCompressed.length) {
      bestCompressed = comp;
    }
  }

  const ihdr = new Uint8Array(13);
  ihdr.set(u32be(width), 0);
  ihdr.set(u32be(height), 4);
  ihdr[8] = 8; // bit depth
  ihdr[9] = colorType;
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;

  return buildPng([['IHDR', ihdr], ...extraChunks, ['IDAT', bestCompressed!], ['IEND', new Uint8Array(0)]]);
}

function squeezePng(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const numPixels = width * height;
  let isOpaque = true;
  let isGray = true;
  const colorMap = new Map<number, number>();
  const colors: number[] = [];

  for (let i = 0; i < numPixels; i++) {
    const off = i * 4;
    const r = rgba[off];
    const g = rgba[off + 1];
    const b = rgba[off + 2];
    const a = rgba[off + 3];
    if (a !== 255) isOpaque = false;
    if (r !== g || g !== b) isGray = false;
    if (colors.length <= 256) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      if (!colorMap.has(key)) {
        colorMap.set(key, colors.length);
        colors.push(key);
      }
    }
  }

  let bestPng: Uint8Array | null = null;

  // Candidate 1: Grayscale / Grayscale+Alpha / RGB / RGBA
  if (isGray && isOpaque) {
    const buf = new Uint8Array(numPixels);
    for (let i = 0; i < numPixels; i++) buf[i] = rgba[i * 4];
    bestPng = encodeBestFiltered(buf, width, height, 1, 0, []);
  } else if (isGray && !isOpaque) {
    const buf = new Uint8Array(numPixels * 2);
    for (let i = 0; i < numPixels; i++) {
      buf[i * 2] = rgba[i * 4];
      buf[i * 2 + 1] = rgba[i * 4 + 3];
    }
    bestPng = encodeBestFiltered(buf, width, height, 2, 4, []);
  } else if (isOpaque) {
    const buf = new Uint8Array(numPixels * 3);
    for (let i = 0; i < numPixels; i++) {
      buf[i * 3] = rgba[i * 4];
      buf[i * 3 + 1] = rgba[i * 4 + 1];
      buf[i * 3 + 2] = rgba[i * 4 + 2];
    }
    bestPng = encodeBestFiltered(buf, width, height, 3, 2, []);
  } else {
    bestPng = encodeBestFiltered(rgba, width, height, 4, 6, []);
  }

  // Candidate 2: Palette (Color Type 3) if <= 256 unique RGBA colors
  if (colors.length <= 256) {
    // Sort palette by alpha then luminance for better spatial coherence
    const sorted = colors.slice().sort((k1, k2) => {
      const a1 = k1 & 0xff, a2 = k2 & 0xff;
      if (a1 !== a2) return a1 - a2;
      const lum1 = ((k1 >>> 24) & 0xff) * 299 + ((k1 >>> 16) & 0xff) * 587 + ((k1 >>> 8) & 0xff) * 114;
      const lum2 = ((k2 >>> 24) & 0xff) * 299 + ((k2 >>> 16) & 0xff) * 587 + ((k2 >>> 8) & 0xff) * 114;
      return lum1 - lum2;
    });
    const remap = new Map<number, number>();
    const plte = new Uint8Array(sorted.length * 3);
    let lastNonOpaque = -1;
    for (let i = 0; i < sorted.length; i++) {
      const k = sorted[i];
      remap.set(k, i);
      plte[i * 3] = (k >>> 24) & 0xff;
      plte[i * 3 + 1] = (k >>> 16) & 0xff;
      plte[i * 3 + 2] = (k >>> 8) & 0xff;
      if ((k & 0xff) !== 255) lastNonOpaque = i;
    }
    const extra: [string, Uint8Array][] = [['PLTE', plte]];
    if (lastNonOpaque >= 0) {
      const trns = new Uint8Array(lastNonOpaque + 1);
      for (let i = 0; i <= lastNonOpaque; i++) trns[i] = sorted[i] & 0xff;
      extra.push(['tRNS', trns]);
    }
    const idxBuf = new Uint8Array(numPixels);
    for (let i = 0; i < numPixels; i++) {
      const off = i * 4;
      const key = ((rgba[off] << 24) | (rgba[off + 1] << 16) | (rgba[off + 2] << 8) | rgba[off + 3]) >>> 0;
      idxBuf[i] = remap.get(key)!;
    }
    const palPng = encodeBestFiltered(idxBuf, width, height, 1, 3, extra);
    if (!bestPng || palPng.length < bestPng.length) {
      bestPng = palPng;
    }
  }

  return bestPng!;
}

for (const id of readdirSync(I).sort()) {
  const { width, height, rgba } = decodeStoredOrRgbaPng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeezePng(rgba, width, height));
}
