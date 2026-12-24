import Sponge.Sha
/-! ML-KEM-1024 on words in [0, 3329). The hash functions are oracles. -/
namespace Threshold.KCode.Ora
open Threshold.Lang Threshold.Lang.Notation Threshold.Lang.Kp Threshold.Code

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
end Threshold.KCode.Ora
