import MoulinProg.CFoldCode
import MoulinProg.LStreamCode
/-! The steps of the checks: coins, sums, lists and tests. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- A message with the entry (a, b), which is also kept at the start of sx. -/
proc j_list (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (a b : sec u64[]) {
  let x : u64 := load64(hd[288 :+ 8]) + res[0];
  let n : u64 := j_bytes(len(a), P);
  bzero(sx[x :+ 48]);
  j_pack(sx[x + 48 :+ n], a, P);
  j_pack(sx[x + 48 + n :+ 3 * len(b)], b, q);
  j_pack(sx[0 :+ n], a, P);
  j_pack(sx[n :+ 3 * len(b)], b, q);
  res[1] := 48 + n + 3 * len(b);
  res[2] := len(a);
  res[3] := len(b);
}
/-- A message whose sum is the n words from o on under the pad of this round over the first g places. -/
proc j_sum (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) (o n g : pub u64) {
  let x : u64 := load64(hd[288 :+ 8]) + res[0];
  j_padw(sx[o :+ 8 * n], hd, ks, 4 + ((hd[9] + 1) & 31), g, P);
  bzero(sx[x :+ 48]);
  j_packw(sx, x + 48, o, n, P);
  res[1] := 48 + j_bytes(n, P);
  res[2] := 0;
  res[3] := 0;
}
/-- Rows to, to + 64, .. are the masks from fr on plus the sums in s. -/
proc j_masked (sx : mut sec u8[]) (s : pub u8[]) (to fr n : pub u64) {
  local a : sec u64[8];
  local b : sec u64[8];
  for i in 0..n {
    j_ld(a, sx[fr + 64 * i :+ 64]);
    j_unpack(b, s[36 * i :+ 36], P);
    j_vadd(a, b, P);
    j_st(sx[to + 64 * i :+ 64], a);
  }
}
/-- Row to is z less the n rows from o on. -/
proc j_rest (sx : mut sec u8[]) (z : sec u64[8]) (to o n : pub u64) {
  local a : sec u64[8];
  local b : sec u64[8];
  j_copy(a, z);
  for i in 0..n { j_ld(b, sx[o + 64 * i :+ 64]); j_vsub(a, b, P); }
  j_st(sx[to :+ 64], a);
}
/-- Row i from to on is e times row i of h; e is scaled. -/
proc j_terma (sx : mut sec u8[]) (h : sec u64[]) (e : pub u64[8]) (to : pub u64) {
  local a : sec u64[8];
  for i in 0..len(h) >> 3 { j_emont(a, h[8 * i :+ 8], e, P); j_st(sx[to + 64 * i :+ 64], a); }
}
/-- Row i from to on is, or for add = 1 grows by, c times row i of h less mask i; c is scaled. -/
proc j_termb (sx : mut sec u8[]) (h : sec u64[]) (to fr c add : pub u64) {
  local a : sec u64[8];
  local b : sec u64[8];
  for i in 0..len(h) >> 3 {
    j_copy(a, h[8 * i :+ 8]);
    j_ld(b, sx[fr + 64 * i :+ 64]);
    j_vsub(a, b, P);
    j_vscale(a, c, P);
    if add == 1 { j_ld(b, sx[to + 64 * i :+ 64]); j_vadd(a, b, P); }
    j_st(sx[to + 64 * i :+ 64], a);
  }
}
/-- The claim after the first fold: z at the coin y from the rows at oh, of which row 0 is formed here; it is written to oz. -/
proc j_claim1 (sx : mut sec u8[]) (z : mut sec u64[8]) (x : pub u64[5120]) (y : pub u64[8]) (oh oz : pub u64) {
  local l : pub u64[15544];
  j_rest(sx, z, oh, oh + 64, 971);
  j_lagr(l, x, y, 1);
  j_edot(z, sx, l, oh);
  j_st(sx[oz :+ 64], z);
}
/-- The claim after the second fold. -/
proc j_claim2 (z : mut sec u64[8]) (sx : mut sec u8[]) (x : pub u64[5120]) (y : pub u64[8]) (m oh oz : pub u64) {
  local l : pub u64[40960];
  j_ld(z, sx[oz :+ 64]);
  j_rest(sx, z, oh + 64, oh + 128, m - 1);
  j_lagi(l[0 :+ 8 * (2 * m + 1)], x, y);
  j_edot(z, sx, l[0 :+ 8 * (2 * m + 1)], oh);
}
/-- The blind of len(r) words after the n words of s bytes from o on, plus their combination. -/
proc j_blind (r : mut sec u64[]) (sx : sec u8[]) (g : pub u64[]) (o n s p : pub u64) {
  if s == 8 { j_ld(r, sx[o + 8 * n :+ 8 * len(r)]); } else { j_ld4(r, sx[o + 4 * n :+ 4 * len(r)]); }
  j_combw(r, g, sx[o :+ s * n], 0, s, p);
}
/-- Fit at degree f on the list of the 2f + 1 dealers, and the values at 0; skip is the place of the values in an entry. -/
proc j_coin (r : mut pub u64[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (skip p : pub u64) : u64 {
  local v : pub u64[1];
  let ok : u64 := j_fits(r, v, inp, ix, hd, 8, 0, 2 * hd[3] + 1, 0, 0, skip, skip, 0, hd[3], 0, p);
  return ok;
}
/-- 1 if y is none of the points 1 to m. -/
proc j_off (y : pub u64[8]) (m : pub u64) : u64 {
  let r : u64 := y[1] | y[2] | y[3] | y[4] | y[5] | y[6] | y[7];
  return r != 0 || y[0] == 0 || m < y[0];
}
proc j_count (x : mut pub u64[5120]) { for k in 0..5120 { x[k] := k; } }

/-- The row of a key generation, and in n the numbers of working values, of output values modulo P and q, and of relations, and the
place of the elements of the check. -/
proc j_rowk (q : mut pub u64[128]) (n : mut pub u64[5]) (d : pub u64[11]) {
  q[0] := 1;
  q[1] := 18728;
  q[2] := d[0];
  q[5] := d[4];
  q[6] := d[5];
  q[11] := 43;
  j_cseg(q, 28092, 1); j_cseg(q, 2816, 0); j_cseg(q, 325, 11); j_cseg(q, 325, 5); j_cseg(q, 1472, 1); j_cseg(q, 64, 2);
  j_cseg(q, 1, 127); j_cseg(q, 1380, 1); j_cseg(q, 165, 0); j_cseg(q, 4380, 1); j_cseg(q, 1, 74); j_cseg(q, 1, 72);
  q[7] := q[13];
  n[0] := 44178;
  n[1] := 3204;
  n[2] := 2865;
  n[3] := q[14];
  n[4] := d[0] + 223312;
}
/-- The list of an element at place o, or an empty message outside the dealers. -/
proc j_elt (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (o : pub u64) {
  local a : sec u64[8];
  local b : sec u64[1];
  if hd[10] <= 2 * hd[3] { j_ld(a, sx[o :+ 64]); j_list(sx, res, hd, a, b[0 :+ 0]); } else { j_list(sx, res, hd, a[0 :+ 0], b[0 :+ 0]); }
}
proc j_ckK0 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (d : pub u64[11]) {
  local q : pub u64[128];
  local n : pub u64[5];
  local a : sec u64[8];
  local b : sec u64[16];
  j_rowk(q, n, d);
  if hd[10] <= 2 * hd[3] { j_ld(a, sx[n[4] :+ 64]); j_ld4(b, sx[d[2] :+ 64]); j_list(sx, res, hd, a, b); }
  else { j_list(sx, res, hd, a[0 :+ 0], b[0 :+ 0]); }
}
/-- Step 2 at a dealer. -/
proc j_k2 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) (gam : pub u64[8]) (d : pub u64[11]) {
  local q : pub u64[128];
  local n : pub u64[5];
  local tl : sec u64[2080];
  local h : sec u64[40960];
  j_rowk(q, n, d);
  j_fold1(h, sx, tl, gam, q);
  let m : u64 := 1942;
  j_termb(sx, h[8 :+ 8 * m], d[7], n[4] + 192, j_wt(hd, 2 * hd[3] + 1, P), 0);
  j_sum(sx, res, hd, ks, d[7], 8 * m, 2 * hd[3] + 1);
}
/-- Steps 3 and 4 at a dealer. -/
proc j_k4 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) (gam y : pub u64[8]) (d : pub u64[11]) {
  local q : pub u64[128];
  local n : pub u64[5];
  local tl : sec u64[2080];
  local h : sec u64[40960];
  local l : pub u64[7776];
  local x : pub u64[5120];
  local z : sec u64[8];
  j_rowk(q, n, d);
  let m : u64 := d[10];
  let v : u64 := d[7] + 64 * (1944 + 2 * m + 2);
  let e : u64 := n[4] + 64 * (1944 + 1);
  j_pts(x);
  j_lagr(l, x, y, 0);
  j_eval1(sx, tl, l, gam, q, v + 64, v + 64 * (m + 2));
  j_ld(z, sx[e :+ 64]);
  j_st(sx[v :+ 64], z);
  j_ld(z, sx[e + 64 :+ 64]);
  j_st(sx[v + 64 * (m + 1) :+ 64], z);
  j_zero(z);
  j_combw(z, gam, sx[d[6] :+ 8 * n[3]], 0, 8, P);
  j_claim1(sx, z, x, y, d[7], v + 256 * (m + 1));
  j_fold2(h, sx, v, v + 64 * (m + 1), m);
  j_termb(sx, h[0 :+ 16 * m], d[7], e + 128, j_wt(hd, 2 * hd[3] + 1, P), 0);
  j_sum(sx, res, hd, ks, d[7], 16 * m, 2 * hd[3] + 1);
}
/-- Step 6. -/
proc j_k6 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (gam y : pub u64[8]) (gq : pub u64[16]) (d : pub u64[11]) {
  local r : pub u64[128];
  local n : pub u64[5];
  local l : pub u64[20480];
  local x : pub u64[5120];
  local a : sec u64[40];
  local b : sec u64[16];
  j_rowk(r, n, d);
  j_blind(a[0 :+ 8], sx, gam, d[1], n[1], 8, P);
  j_blind(b, sx, gq, d[3], n[2], 4, q);
  if hd[10] <= 2 * hd[3] {
    let m : u64 := d[10];
    let v : u64 := d[7] + 64 * (1944 + 2 * m + 2);
    j_count(x);
    j_lagi(l[0 :+ 8 * (m + 1)], x, y);
    j_edot(a[8 :+ 8], sx, l[0 :+ 8 * (m + 1)], v);
    j_edot(a[16 :+ 8], sx, l[0 :+ 8 * (m + 1)], v + 64 * (m + 1));
    j_claim2(a[24 :+ 8], sx, x, y, m, d[7], v + 256 * (m + 1));
    j_blind(a[32 :+ 8], sx, gam, d[0], n[0], 8, P);
    j_list(sx, res, hd, a, b);
  } else { j_list(sx, res, hd, a[0 :+ 8], b); }
}
/-- The tests on the lists of step 6. -/
proc j_k7 (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local v : pub u64[1];
  local a : pub u64[32];
  local e : pub u64[8];
  let f : u64 := hd[3];
  let k1 : u64 := j_fits(a[0 :+ 8], v, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, f, 0, P);
  let k2 : u64 := j_fits(a[0 :+ 16], v, inp, ix, hd, 8, 0, hd[7], 0, 2 * f + 1, 180, 36, 0, f, 0, q);
  let k3 : u64 := j_fits(a, v, inp, ix, hd, 8, 0, 2 * f + 1, 8, 0, 0, 0, 0, f, 0, P);
  j_emul(e, a[0 :+ 8], a[8 :+ 8], P);
  return k1 & k2 & k3 & j_same(e, a[16 :+ 8]);
}
/-- The rows of masks plus sums after the second fold: points 0, then 2 to 2m. -/
proc j_second (sx : mut sec u8[]) (inp : pub u8[]) (s oh fr m : pub u64) {
  j_masked(sx, inp[s :+ 36], oh, fr, 1);
  j_masked(sx, inp[s + 36 :+ 36 * (2 * m - 1)], oh + 128, fr + 64, 2 * m - 1);
}
/-- The replies from the list of the first coins to the lists of step 6. -/
proc j_ckK (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75040]) (inp : pub u8[])
    (ix : pub u64[1288]) (d : pub u64[11]) : u64 {
  local r : pub u64[128];
  local n : pub u64[5];
  local gam : pub u64[8];
  local y : pub u64[8];
  local gq : pub u64[16];
  local a : sec u64[1];
  let s : u64 := hd[9] - 17;
  let deal : u64 := hd[10] <= 2 * hd[3];
  let ok : u64 := 1;
  j_rowk(r, n, d);
  if s == 0 {
    ok := j_coin(gam, inp, ix, hd, 0, P);
    let k : u64 := j_coin(gq, inp, ix, hd, 36, q);
    ok := ok & k;
    j_st(px[d[8] :+ 64], gam);
    j_st4(px[d[8] + 64 :+ 64], gq);
  } else {
    j_ld(gam, px[d[8] :+ 64]);
    j_ld4(gq, px[d[8] + 64 :+ 64]);
  }
  if s == 2 || s == 4 { ok := j_coin(y, inp, ix, hd, 0, P); }
  if s == 4 { ok := ok & j_off(y, d[10]); }
  if s == 5 { ok := j_k7(hd, inp, ix); }
  if ok == 1 {
    if s == 4 { j_k6(sx, res, hd, gam, y, gq, d); }
    else if s == 5 || deal == 0 { j_list(sx, res, hd, a[0 :+ 0], y[0 :+ 0]); }
    else if s == 0 { j_k2(sx, res, hd, ks, gam, d); }
    else if s == 1 {
      j_masked(sx, inp[ix[0] :+ 36 * 1942], d[7] + 64, n[4] + 192, 1942);
      j_elt(sx, res, hd, n[4] + 64);
    } else if s == 2 { j_k4(sx, res, hd, ks, gam, y, d); }
    else {
      j_second(sx, inp, ix[0], d[7], n[4] + 64 * (1944 + 3), d[10]);
      j_elt(sx, res, hd, n[4] + 128);
    }
  }
  return 1 + ok;
}
end Threshold.JCode
