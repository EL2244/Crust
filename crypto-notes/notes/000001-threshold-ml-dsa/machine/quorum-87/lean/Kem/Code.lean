import Prog.Code.Pack
import Lang.KeccakProg
/-! ML-KEM-1024 on words in [0, 3329). The hash functions are the sponge itself, not oracles. -/
namespace Threshold.KCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Lang.Kp Threshold.Code

def kem_zetas : Table := ⟨"kem_zetas", .u32, #[
  1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746,
  296, 2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821,
  289, 331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915,
  2319, 1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910,
  17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050,
  1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641,
  1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594,
  2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]⟩
def kem_gammas : Table := ⟨"kem_gammas", .u32, #[
  17, 3312, 2761, 568, 583, 2746, 2649, 680, 1637, 1692, 723, 2606, 2288, 1041, 1100, 2229,
  1409, 1920, 2662, 667, 3281, 48, 233, 3096, 756, 2573, 2156, 1173, 3015, 314, 3050, 279,
  1703, 1626, 1651, 1678, 2789, 540, 1789, 1540, 1847, 1482, 952, 2377, 1461, 1868, 2687, 642,
  939, 2390, 2308, 1021, 2437, 892, 2388, 941, 733, 2596, 2337, 992, 268, 3061, 641, 2688,
  1584, 1745, 2298, 1031, 2037, 1292, 3220, 109, 375, 2954, 2549, 780, 2090, 1239, 1645, 1684,
  1063, 2266, 319, 3010, 2773, 556, 757, 2572, 2099, 1230, 561, 2768, 2466, 863, 2594, 735,
  2804, 525, 1092, 2237, 403, 2926, 1026, 2303, 1143, 2186, 2150, 1179, 2775, 554, 886, 2443,
  1722, 1607, 1212, 2117, 1874, 1455, 1029, 2300, 2110, 1219, 2935, 394, 885, 2444, 2154, 1175]⟩

/-- The sponge with this rate and suffix on a followed by b. -/
proc kem_sha (out : mut u8[]) (a b : u8[]) (rate d : pub u64) {
  local st : u64[25];
  let p : u64 := sponge_absorb(0, rate, st, a);
  p := sponge_absorb(p, rate, st, b);
  sponge_squeeze(p, rate, d, st, out);
}
/-- x mod 3329, for x < 2 * 3329. kem_red reduces a word of 32 bits. -/
proc kem_csub (x : u32) : u32 {
  let t : u32 := x -% 3329;
  return t +% ((t >> 16) & 3329);
}
proc kem_red (p : u32) : u32 {
  let m : u64 := p * 1290167;
  let h : u32 := m >> 32;
  return kem_csub(p - h * 3329);
}
proc kem_add (a : mut u32[256]) (b : u32[256]) { for j in 0..256 { a[j] := kem_csub(a[j] + b[j]); } }
proc kem_sub (a : mut u32[256]) (b : u32[256]) { for j in 0..256 { a[j] := kem_csub(a[j] + 3329 - b[j]); } }

/-- Algorithm 9. -/
proc kem_ntt (a : mut u32[256]) {
  for l in 0..7 {
    let h : u64 := 128 >> l;
    let nb : u64 := 1 << l;
    for b in 0..nb {
      let z : u32 := kem_zetas[nb + b];
      let s : u64 := 2 * h * b;
      for j in s..s + h {
        let t : u32 := kem_red(z * a[j + h]);
        let u : u32 := a[j];
        a[j + h] := kem_csub(u + 3329 - t);
        a[j] := kem_csub(u + t);
      }
    }
  }
}
/-- Algorithm 10. -/
proc kem_intt (a : mut u32[256]) {
  for l in 0..7 {
    let h : u64 := 2 << l;
    let top : u64 := (128 >> l) - 1;
    for b in 0..64 >> l {
      let z : u32 := kem_zetas[top - b];
      let s : u64 := 2 * h * b;
      for j in s..s + h {
        let t : u32 := a[j];
        let v : u32 := a[j + h];
        a[j] := kem_csub(t + v);
        a[j + h] := kem_red(z * (v + 3329 - t));
      }
    }
  }
  for j in 0..256 { a[j] := kem_red(3303 * a[j]); }
}
/-- The inner product of two vectors of transforms (Algorithms 11 and 12). -/
proc kem_dot (w : mut u32[256]) (u v : u32[1024]) {
  for i in 0..128 {
    let j : u64 := 2 * i;
    let hi : u32 := kem_red(u[j + 1] * v[j + 1] + u[j + 257] * v[j + 257] + u[j + 513] * v[j + 513] + u[j + 769] * v[j + 769]);
    w[j] := kem_red(u[j] * v[j] + u[j + 256] * v[j + 256] + u[j + 512] * v[j + 512] + u[j + 768] * v[j + 768] + hi * kem_gammas[i]);
    w[j + 1] := kem_red(u[j] * v[j + 1] + u[j + 1] * v[j] + u[j + 256] * v[j + 257] + u[j + 257] * v[j + 256]
      + u[j + 512] * v[j + 513] + u[j + 513] * v[j + 512] + u[j + 768] * v[j + 769] + u[j + 769] * v[j + 768]);
  }
}
/-- Algorithm 7 on rho, x, y. -/
proc kem_sample (a : mut pub u32[256]) (rho : pub u8[32]) (x y : pub u8) {
  local ix : pub u8[2];
  local s : pub u8[840];
  local v : pub u32[560];
  ix[0] := x;
  ix[1] := y;
  kem_sha(s, rho, ix, 168, 31);
  unpack(v, s, 12);
  let n : u64 := 0;
  for t in 0..560 {
    if v[t] < 3329 && n < 256 {
      a[n] := v[t];
      n := n + 1;
    }
  }
  for j in n..256 { a[j] := 0; }
}
/-- Algorithm 8 on PRF(s, b). -/
proc kem_noise (a : mut u32[256]) (s : u8[32]) (b : pub u8) {
  local ix : pub u8[1];
  local t : u8[128];
  ix[0] := b;
  kem_sha(t, s, ix, 136, 31);
  unpack(a, t, 4);
  for j in 0..256 {
    let x : u32 := a[j];
    a[j] := kem_csub((x & 1) + ((x >> 1) & 1) + 3329 - ((x >> 2) & 1) - (x >> 3));
  }
}
/-- The transforms of the noise at 0, 1, 2, 3. -/
proc kem_secret (y : mut u32[1024]) (s : u8[32]) {
  for i in 0..4 {
    kem_noise(y[256 * i :+ _], s, i);
    kem_ntt(y[256 * i :+ _]);
  }
}
/-- ByteDecode at 12 bits, on four polynomials. -/
proc kem_decode (a : mut u32[1024]) (b : u8[1536]) {
  for i in 0..4 { unpack(a[256 * i :+ 256], b[384 * i :+ 384], 12); }
  for j in 0..1024 { a[j] := kem_csub(a[j]); }
}
/-- Compress and ByteEncode, ByteDecode and Decompress, at d bits. 20642679 / 2^36 divides by 3329. -/
proc kem_compress (o : mut u8[]) (a : mut u32[256]) (d : pub u64) {
  for j in 0..256 {
    let t : u32 := (a[j] << d) + 1664;
    let m : u64 := t * 20642679;
    a[j] := (m >> 36) & ((1 << d) - 1);
  }
  pack(o, a, d);
}
proc kem_decompress (a : mut u32[256]) (o : u8[]) (d : pub u64) {
  unpack(a, o, d);
  for j in 0..256 { a[j] := (6658 * a[j] + (1 << d)) >> (d + 1); }
}

/-- Algorithm 14. -/
proc kem_encrypt (c : mut sec u8[1568]) (ek : pub u8[1568]) (m r : sec u8[32]) {
  local y : sec u32[1024];
  local A : pub u32[1024];
  local w : sec u32[256];
  local e : sec u32[256];
  kem_secret(y, r);
  for i in 0..4 {
    for j in 0..4 { kem_sample(A[256 * j :+ _], ek[1536 :+ _], i, j); }
    kem_dot(w, A, y);
    kem_intt(w);
    kem_noise(e, r, 4 + i);
    kem_add(w, e);
    kem_compress(c[352 * i :+ 352], w, 11);
  }
  kem_decode(A, ek[0 :+ _]);
  kem_dot(w, A, y);
  kem_intt(w);
  kem_noise(e, r, 8);
  kem_add(w, e);
  kem_decompress(e, m, 1);
  kem_add(w, e);
  kem_compress(c[1408 :+ 160], w, 5);
}
/-- Algorithm 15. -/
proc kem_decrypt (m : mut sec u8[32]) (s : sec u8[1536]) (c : pub u8[1568]) {
  local t : sec u32[1024];
  local u : pub u32[1024];
  local v : sec u32[256];
  local w : sec u32[256];
  for i in 0..4 {
    kem_decompress(u[256 * i :+ _], c[352 * i :+ 352], 11);
    kem_ntt(u[256 * i :+ _]);
  }
  kem_decode(t, s);
  kem_dot(w, t, u);
  kem_intt(w);
  kem_decompress(v, c[1408 :+ 160], 5);
  kem_sub(v, w);
  kem_compress(m, v, 1);
}

/-- Algorithm 13: the key ek and the encoded secret s. The seed rho of the matrix turns public. -/
proc kem_gen (ek : mut sec u8[1568]) (s : mut sec u8[1536]) (d : sec u8[32]) {
  local ix : pub u8[1];
  local g : sec u8[64];
  local rho : pub u8[32];
  local y : sec u32[1024];
  local A : pub u32[1024];
  local w : sec u32[256];
  local e : sec u32[256];
  ix[0] := 4;
  kem_sha(g, d, ix, 72, 6);
  reveal rho[0 :+ 32] := g[0 :+ 32];
  kem_secret(y, g[32 :+ _]);
  for i in 0..4 {
    for j in 0..4 { kem_sample(A[256 * j :+ _], rho, j, i); }
    kem_dot(w, A, y);
    kem_noise(e, g[32 :+ _], 4 + i);
    kem_ntt(e);
    kem_add(w, e);
    pack(ek[384 * i :+ 384], w, 12);
    pack(s[384 * i :+ 384], y[256 * i :+ 256], 12);
  }
  bcopy(ek[1536 :+ 32], rho);
}
/-- Algorithm 17. -/
proc kem_enc (c : mut sec u8[1568]) (k : mut sec u8[32]) (ek : pub u8[1568]) (m : sec u8[32]) {
  local h : pub u8[32];
  local g : sec u8[64];
  kem_sha(h, ek, ek[0 :+ 0], 136, 6);
  kem_sha(g, m, h, 72, 6);
  kem_encrypt(c, ek, m, g[32 :+ _]);
  bcopy(k, g[0 :+ 32]);
}
/-- Algorithm 18, on the key s, ek, H(ek), z. -/
proc kem_dec (k : mut sec u8[32]) (s : sec u8[1536]) (z : sec u8[32]) (ek : pub u8[1568]) (c : pub u8[1568]) {
  local h : pub u8[32];
  local g : sec u8[64];
  local m : sec u8[32];
  local b : sec u8[1568];
  kem_decrypt(m, s, c);
  kem_sha(h, ek, ek[0 :+ 0], 136, 6);
  kem_sha(g, m, h, 72, 6);
  kem_encrypt(b, ek, m, g[32 :+ _]);
  kem_sha(k, z, c, 136, 31);
  let ok : u64 := same(b, c);
  for i in 0..32 { k[i] := sel(ok, g[i], k[i]); }
}
/-- Section 7.2: 1 if the values of ek are below 3329. -/
proc kem_ok (ek : pub u8[1568]) : u64 {
  local t : pub u32[1024];
  unpack(t, ek[0 :+ 1536], 12);
  return vin(t, 0, 3329);
}
end Threshold.KCode
