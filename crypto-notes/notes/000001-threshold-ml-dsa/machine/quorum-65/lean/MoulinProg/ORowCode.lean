import MoulinProg.OPartsCode
/-! Masks, rows, keys, streams and tickets. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_bit (m : pub u8[16]) (j : pub u64) : u64 { return (m[j >> 3] >> (j & 7)) & 1; }
/-- 1 if the mask m names holders only. -/
proc j_inside (hd : pub u8[608]) (m : pub u8[16]) : u64 {
  let ok : u64 := 1;
  for j in 0..128 {
    let hit : u64 := j_bit(m, j) ^ 1;
    for k in 0..hd[7] { hit := hit | (hd[16 + k] == j); }
    ok := ok & hit;
  }
  return ok;
}
/-- 1 if the holders in u, with the own place, bind a request for which those in a are asked. -/
proc j_broad (hd : pub u8[608]) (u a : pub u8[16]) : u64 {
  let c : u64 := 0;
  let d : u64 := 0;
  for k in 0..hd[7] {
    let j : u64 := hd[16 + k];
    let x : u64 := (j == hd[2]) | j_bit(u, j);
    c := c + x;
    d := d + (x & j_bit(a, j));
  }
  let t : u64 := hd[344];
  let s : u64 := hd[7];
  return (t <= c) & (2 * hd[3] < c) & (s + hd[347] <= 2 * c) & (t <= d);
}
/-- The first 128 places take the pair values from 7,680 on of phase number p, in the range of the owner l toward k. -/
proc j_late (v : mut sec u64[256]) (key : sec u8[64]) (rid : pub u8[64]) (l k p : pub u64) {
  local h : pub u8[6];
  local s : sec u8[2048];
  let b : u64 := sel(l < k, 527, 1039) + 16 * p;
  h[0] := 75;
  h[1] := b & 255;
  h[2] := b >> 8;
  h[3] := sel(l < k, l, k);
  h[4] := sel(l < k, k, l);
  xof cshake s[0 :+ 1024] (h[0 :+ 3], key, rid, h[3 :+ 3]);
  j_digits(v, s, 8, P);
}
/-- Rows of 60 values: the sums for the keys, then the own values toward each peer; x takes 0 and the points of the peers. -/
proc j_owns (a : mut sec u64[7680]) (x : mut pub u64[128]) (hd : pub u8[608]) (ks : sec u8[75048]) (p : pub u64) {
  local v : sec u64[256];
  let c : u64 := 1;
  j_zero(a[0 :+ 60]);
  x[0] := 0;
  for k in 0..128 {
    if k < hd[7] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_late(v, ks[1320 + 64 * j :+ 64], hd[480 :+ 64], hd[2], j, p);
        j_vadd(a[0 :+ 60], v[0 :+ 60], P);
        j_copy(a[60 * c :+ 60], v[60 :+ 60]);
        x[c] := j + 1;
        c := c + 1;
      }
    }
  }
}
/-- The values of the rows of each peer. -/
proc j_fars (a : mut sec u64[7680]) (hd : pub u8[608]) (ks : sec u8[75048]) (p : pub u64) {
  local v : sec u64[256];
  let c : u64 := 0;
  for k in 0..128 {
    if k < hd[7] {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        j_late(v, ks[1320 + 64 * j :+ 64], hd[480 :+ 64], j, hd[2], p);
        j_copy(a[60 * c :+ 60], v[60 :+ 60]);
        c := c + 1;
      }
    }
  }
}
/-- In the columns 20 h + s + e, h < n: the polynomials through rows 0 to d give m at y, and rows d + 1 to g become the corrections. -/
proc j_rests (a : mut sec u64[7680]) (m : mut sec u64[60]) (x : pub u64[128]) (y g d s n : pub u64) {
  local dn : pub u64[128];
  local w : pub u64[128];
  j_dens(dn[0 :+ d + 1], w[0 :+ d + 1], x[0 :+ d + 1], P);
  j_nums(w[0 :+ d + 1], dn[0 :+ d + 1], x[0 :+ d + 1], y, P);
  for t in 0..10 * n {
    let z : u64 := 20 * (t / 10) + s + t % 10;
    m[z] := j_dot1(w[0 :+ d + 1], a, z, 60, P);
  }
  for c in d + 1..g + 1 {
    j_nums(w[0 :+ d + 1], dn[0 :+ d + 1], x[0 :+ d + 1], x[c], P);
    for t in 0..10 * n {
      let z : u64 := 20 * (t / 10) + s + t % 10;
      let r : u64 := j_dot1(w[0 :+ d + 1], a, z, 60, P);
      a[60 * c + z] := j_sub(r, a[60 * c + z], P);
    }
  }
}
/-- Part j on the share x, from the corrections in a and the rows b, whose last one holds the own points. -/
proc j_part (v : mut sec u64[3791]) (a b : sec u64[7680]) (x : sec u64) (g f j : pub u64) {
  let u : u64 := j_up(x, P);
  v[0] := x;
  for t in 0..10 * (g + 1) {
    let z : u64 := 60 * (t / 10) + 20 * j + t % 10;
    v[1 + t] := j_add(j_montp(b[z], u), b[z + 10], P);
  }
  for t in 0..10 * (g - f) { v[11 + 10 * g + t] := a[60 * (f + 1 + t / 10) + 20 * j + t % 10]; }
  for t in 0..10 * (g - 2 * f) { v[11 + 10 * (2 * g - f) + t] := a[60 * (2 * f + 1 + t / 10) + 20 * j + 10 + t % 10]; }
}
/-- The key K_j(1), K_j(-1) or K_j(0) for s = 0, 1, 2. -/
proc j_key (x : mut sec u64[10]) (xi : sec u64[60]) (j s : pub u64) {
  j_zero(x);
  for u in 0..j + 1 { j_vadd(x, xi[20 * u + 10 :+ 10], P); }
  if s == 0 { j_vadd(x, xi[20 * j :+ 10], P); } else if s == 1 { j_vsub(x, xi[20 * j :+ 10], P); }
}
/-- The byte c, five bytes for each of the values x, and a last byte. -/
proc j_six (b : mut u8[52]) (x : u64[10]) (c : pub u64) {
  b[0] := c;
  for k in 0..10 { for i in 0..5 { b[1 + 5 * k + i] := low8(x[k] >> (8 * i)); } }
}
/-- The stream of the key x with the first byte a is added to s. -/
proc j_shut (s : mut sec u8[]) (x : sec u64[10]) (a : pub u64) {
  local b : sec u8[52];
  local y : sec u8[64];
  j_six(b, x, a);
  for c in 0..268 {
    if 64 * c < len(s) {
      b[0] := a - (c >> 8);
      b[51] := c & 255;
      xof shake256 y (b);
      for i in 0..sel(len(s) - 64 * c < 64, len(s) - 64 * c, 64) { s[64 * c + i] := s[64 * c + i] ^ y[i]; }
    }
  }
}
/-- The term of k on x for place j of the owner i. -/
proc j_term (r : mut sec u64[10]) (key : sec u8[64]) (rid : pub u8[64]) (x i k p j : pub u64) {
  local v : sec u64[256];
  j_late(v, key, rid, i, k, p);
  let u : u64 := j_up(x, P);
  for e in 0..10 { r[e] := j_add(j_montp(v[60 + 20 * j + e], u), v[70 + 20 * j + e], P); }
}
/-- The ticket of i on the values y, x first. -/
proc j_ticket (t : mut sec u8[32]) (key : sec u8[64]) (rid : pub u8[64]) (y : pub u64[11]) (i k p j : pub u64) {
  local u : pub u64[14];
  local b : pub u8[63];
  local nm : pub u8[1];
  u[0] := k; u[1] := p; u[2] := j;
  j_copy(u[3 :+ 11], y);
  j_pack(b, u, P);
  nm[0] := 14;
  j_tag(t, key, rid, nm, b, i, i, 14, 0);
}
end Threshold.JCode
