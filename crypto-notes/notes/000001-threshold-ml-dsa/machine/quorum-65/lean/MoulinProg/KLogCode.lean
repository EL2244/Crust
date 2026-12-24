import MoulinProg.KDealCode
/-! Relations in the log: masks, opened values, and the message of a Reveal. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The n words at dst become those at dst (if keep is 1, else 0) less those at src. -/
proc j_submask (a : mut u8[]) (dst src n keep : pub u64) {
  local u : u64[512];
  local v : u64[512];
  for b in 0..(n + 511) >> 9 {
    let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
    if keep == 1 { j_ld(u[0 :+ m], a[dst + 4096 * b :+ 8 * m]); } else { j_zero(u); }
    j_ld(v[0 :+ m], a[src + 4096 * b :+ 8 * m]);
    j_vsub(u[0 :+ m], v[0 :+ m], P);
    j_st(a[dst + 4096 * b :+ 8 * m], u[0 :+ m]);
  }
}
/-- The words of a become the packed values of s less the words of a. -/
proc j_absorb (a : mut u8[]) (s : pub u8[]) {
  local u : u64[512];
  local v : u64[512];
  let n : u64 := len(a) >> 3;
  for b in 0..(n + 511) >> 9 {
    let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
    j_unpack(u[0 :+ m], s[2304 * b :+ j_bytes(m, P)], P);
    j_ld(v[0 :+ m], a[4096 * b :+ 8 * m]);
    j_vsub(u[0 :+ m], v[0 :+ m], P);
    j_st(a[4096 * b :+ 8 * m], u[0 :+ m]);
  }
}
/-- The words at dst become those at src plus z. -/
proc j_plus (a : mut u8[]) (z : pub u64[]) (dst src : pub u64) {
  for k in 0..len(z) { j_st8(a[dst + 8 * k :+ 8], j_add(load64(a[src + 8 * k :+ 8]), z[k], P)); }
}
/-- n bytes are copied. -/
proc j_kmove (a : mut u8[]) (dst src n : pub u64) { for k in 0..n { a[dst + k] := a[src + k]; } }
/-- The words at dst become w / 2^44 times the values of n relations with m products each: factors at x and y, linear parts at z. -/
proc j_kseg (a : mut u8[]) (dst x y z n m w : pub u64) {
  local u : u64[128];
  local v : u64[128];
  for j in 0..n {
    j_ld(u[0 :+ m], a[x + 8 * m * j :+ 8 * m]);
    j_ld(v[0 :+ m], a[y + 8 * m * j :+ 8 * m]);
    let r : u64 := j_add(j_up(j_dot1(u[0 :+ m], v, 0, 1, P), P), load64(a[z + 8 * j :+ 8]), P);
    j_st8(a[dst + 8 * j :+ 8], j_montp(r, w));
  }
}
/-- The n words at src get the pad of the round and are packed to place dst. -/
proc j_showw (a : mut u8[]) (hd : pub u8[608]) (ks : u8[75048]) (dst src n : pub u64) {
  local v : u64[512];
  for b in 0..240 {
    if 512 * b < n {
      let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
      j_ld(v[0 :+ m], a[src + 4096 * b :+ 8 * m]);
      j_pad(v, hd, ks, 5 + hd[9], 2 * hd[3] + 1, P, b);
      j_pack(a[dst + 2304 * b :+ j_bytes(m, P)], v[0 :+ m], P);
    }
  }
}
/-- Round 3: the squares of the n words at src, weighted, padded and packed to place dst. -/
proc j_squares (a : mut u8[]) (hd : pub u8[608]) (ks : u8[75048]) (dst src n : pub u64) {
  local u : u64[512];
  local v : u64[512];
  let w : u64 := j_up(j_wt(hd, 2 * hd[3] + 1, P), P);
  for b in 0..4000 {
    if 512 * b < n {
      let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
      j_ld(u[0 :+ m], a[src + 4096 * b :+ 8 * m]);
      j_copy(v, u);
      j_vmont(v, u, P);
      j_vscale(v, w, P);
      j_pad(v, hd, ks, 7, 2 * hd[3] + 1, P, b);
      j_pack(a[dst + 2304 * b :+ j_bytes(m, P)], v[0 :+ m], P);
    }
  }
}
/-- The signs of the sources from number n on (n even, at most 512), from their roots in r; the squares go to the log. -/
proc j_signs (s : mut u64[]) (a : mut u8[]) (r : pub u8[]) (d : pub u64[18]) (n : pub u64) {
  local x : pub u64[512];
  local y : pub u64[512];
  let m : u64 := len(s);
  j_unpack(x[0 :+ m], r[9 * (n >> 1) :+ j_bytes(m, P)], P);
  for k in 0..m { y[k] := j_mul(x[k], x[k], P); }
  j_st(a[d[6] + 8 * n :+ 8 * m], y[0 :+ m]);
  j_binv(x[0 :+ m], y[0 :+ m], P);
  j_ld(s, a[d[0] + 8 * n :+ 8 * m]);
  j_vmont(s, x[0 :+ m], P);
}
/-- The same, as bits, for any even length. -/
proc j_bits (s : mut u64[]) (a : mut u8[]) (r : pub u8[]) (d : pub u64[18]) (n : pub u64) {
  for b in 0..(len(s) + 511) >> 9 {
    let m : u64 := sel(len(s) - 512 * b < 512, len(s) - 512 * b, 512);
    j_signs(s[512 * b :+ m], a, r, d, n + 512 * b);
  }
  for k in 0..len(s) { s[k] := j_montp(s[k] + 1, 14958002397); }
}
end Threshold.JCode
