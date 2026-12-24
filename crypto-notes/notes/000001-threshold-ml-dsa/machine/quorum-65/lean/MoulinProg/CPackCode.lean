import MoulinProg.CStepCode
/-! The steps of the check of a packed batch. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- P^12 - 2 in words of 32 bits, the highest first. -/
def j_invE : Table := ⟨"j_invE", .u32, #[8872057, 1674505100, 472766984, 4050010064, 2418005897, 1959066847, 1948715414, 216763502, 3689724957, 255406317, 3082606139, 83376055, 1407981471]⟩
/-- The scaled inverse of a. -/
proc j_einv (r : mut pub u64[12]) (a : pub u64[12]) {
  local b : pub u64[12];
  local t : pub u64[12];
  j_epow(b, a, 1, P);
  j_epow(r, a, 0, P);
  for i in 0..416 {
    j_copy(t, r);
    j_eby(r, t, P);
    if (j_invE[i >> 5] >> (31 - (i & 31))) & 1 == 1 { j_eby(r, b, P); }
  }
}
/-- The sum of x^(h + 1) over h < n. -/
proc j_cgeo (s : mut pub u64[12]) (x : pub u64[12]) (n : pub u64) {
  local b : pub u64[12];
  local w : pub u64[12];
  local t : pub u64[12];
  j_epow(b, x, 1, P);
  j_epow(w, x, 0, P);
  j_zero(s);
  for i in 0..32 {
    j_emont(t, s, w, P);
    j_vadd(s, t, P);
    j_copy(t, w);
    j_eby(w, t, P);
    if (n >> (31 - i)) & 1 == 1 {
      s[0] := j_add(s[0], 1, P);
      j_eby(s, b, P);
      j_eby(w, b, P);
    }
  }
}
proc j_slotpt (x : mut pub u64[]) { for g in 0..len(x) { x[g] := sel(g == 0, 0, 128 + g); } }
/-- The scaled weight of the own place for the slots, with the powers of sg. -/
proc j_lsig (e : mut pub u64[12]) (hd : pub u8[608]) (sg : pub u64[12]) {
  local x : pub u64[128];
  local d : pub u64[128];
  local w : pub u64[128];
  local u : pub u64[12];
  let m : u64 := hd[7] + hd[8];
  j_points(x[0 :+ m], hd, 0);
  j_dens(d[0 :+ m], w[0 :+ m], x[0 :+ m], P);
  j_zero(e);
  for g in 0..hd[6] {
    j_nums(w[0 :+ m], d[0 :+ m], x[0 :+ m], sel(g == 0, 0, 128 + g), P);
    j_epow(u, sg, g + 1, P);
    j_axpy(e, u, w[hd[10]], P);
  }
}
/-- The right factors of the c pairs for the mixed relations, at the own point. -/
proc j_ups (tl : mut sec u64[6240]) (hd : pub u8[608]) (gam sg : pub u64[12]) (c : pub u64) {
  local a : pub u64[3840];
  local x : pub u64[64];
  local w : pub u64[64];
  local b : pub u64[12];
  local u : pub u64[12];
  local t : pub u64[12];
  let k : u64 := hd[6];
  j_epow(b, gam, 1, P);
  for g in 0..k {
    j_epow(u, sg, g + 1, P);
    j_vscale(u, 1, P);
    for r in 0..c { j_copy(a[12 * (c * g + r) :+ 12], u); j_eby(u, b, P); }
  }
  j_had(a[0 :+ 3072], 12);
  j_vscale(a[0 :+ 3072], j_up(j_inv(256, P), P), P);
  j_slotpt(x[0 :+ k]);
  j_lag(w[0 :+ k], x[0 :+ k], (hd[2] & 127) + 1, P);
  j_einv(b, sg);
  j_vscale(b, 1, P);
  for r in 0..c { j_zero(tl[24 * r + 36 :+ 12]); }
  for g in 0..k {
    j_epow(u, b, g + 1, P);
    j_vscale(u, w[g], P);
    for r in 0..c { j_emont(t, a[12 * (c * g + r) :+ 12], u, P); j_vadd(tl[24 * r + 36 :+ 12], t, P); }
  }
}
/-- The left factors of these pairs; the n c mixed values stand from o on, and e relations come before them. -/
proc j_mixed (tl : mut sec u64[6240]) (sx : sec u8[]) (gam : pub u64[12]) (o c n e : pub u64) {
  local w : pub u64[12];
  local b : pub u64[12];
  j_epow(w, gam, e + 1, P);
  j_epow(b, gam, c, P);
  for r in 0..c { j_zero(tl[24 * r + 24 :+ 12]); }
  for u in 0..n {
    for r in 0..c {
      let a : u64 := load64(sx[o + 8 * (c * u + r) :+ 8]);
      for k in 0..12 { tl[24 * r + 24 + k] := j_sub(tl[24 * r + 24 + k], j_montw(a, w[k]), P); }
    }
    j_eby(w, b, P);
  }
}
/-- The left factor of pair r + 1 is multiplied by gam^(c - 1 - r). -/
proc j_slide (tl : mut sec u64[6240]) (gam : pub u64[12]) (c : pub u64) {
  local w : pub u64[12];
  local b : pub u64[12];
  j_epow(w, gam, 0, P);
  j_epow(b, gam, 1, P);
  for i in 0..c { j_eby(tl[24 * (c - i) :+ 12], w, P); j_eby(w, b, P); }
}
/-- The first row with its tail. -/
proc j_rowp (q : mut pub u64[128]) (tl : mut sec u64[6240]) (sx : sec u8[]) (hd : pub u8[608]) (gam sg : pub u64[12]) (d : pub u64[26]) {
  local u : pub u64[12];
  local s : pub u64[12];
  let c : u64 := d[16];
  let G : u64 := d[17];
  let b : u64 := d[18];
  let R : u64 := d[19];
  q[0] := 2;
  q[1] := 2 * R;
  q[2] := d[0] + 8 * d[25];
  q[3] := d[0] + 8 * (d[20] - 12);
  q[4] := q[3] + 8 * R;
  q[5] := d[3];
  q[6] := d[4];
  q[9] := c + 1;
  q[11] := d[15];
  j_cseg(q, 2 * R, 1);
  j_cseg(q, b, 9); j_cseg(q, b, 4); j_cseg(q, b + 356 * G, 1); j_cseg(q, b, 10); j_cseg(q, b + 346 * G, 1); j_cseg(q, 64 * G, 8);
  j_cseg(q, 766 * G, 1); j_cseg(q, 28 * G, 64); j_cseg(q, 82 * G, 1); j_cseg(q, 2 * G, 0); j_cseg(q, 246 * G, 2);
  q[7] := q[13];
  j_emul(u, gam, gam, P);
  j_cgeo(s, u, R);
  j_zero(tl[0 :+ 24]);
  j_vsub(tl[0 :+ 12], s, P);
  j_combw(tl[0 :+ 12], gam, sx[d[5] :+ 8 * (5 * b + 1890 * G)], 2 * R, 8, P);
  tl[12] := 1;
  j_mixed(tl, sx, gam, d[6], c, 11 * hd[5], 2 * R + 3 * b + 356 * G - c);
  j_slide(tl, gam, c);
  j_ups(tl, hd, gam, sg, c);
}
/-- The second row has 242 columns. -/
proc j_rowq (q : mut pub u64[128]) (hd : pub u8[608]) (d : pub u64[26]) {
  q[5] := d[7];
  q[6] := d[8];
  q[8] := 2 * d[19] + 5 * d[18] + 1890 * d[17];
  q[11] := 242;
  j_cseg(q, 648 * hd[5], 11);
  q[7] := q[13];
}
/-- The claim z of a signer. -/
proc j_target (z : mut sec u64[12]) (sx : sec u8[]) (hd : pub u8[608]) (gam sg : pub u64[12]) (d : pub u64[26]) {
  local t : sec u64[12];
  local u : pub u64[12];
  let G : u64 := d[17];
  let b : u64 := d[18];
  let n : u64 := 2 * d[19] + 5 * b + 1642 * G;
  j_zero(z);
  j_combw(z, gam, sx[d[9] :+ 5184 * hd[5]], n + 248 * G, 8, P);
  for g in 0..hd[6] {
    j_zero(t);
    j_combw(t, gam, sx[d[10] + 8 * b * g :+ 8 * b], n - b - 1127 * G, 8, P);
    j_combw(t, gam, sx[d[11] + 1984 * G * g :+ 1984 * G], n, 8, P);
    j_epow(u, sg, g + 1, P);
    j_eby(t, u, P);
    j_vadd(z, t, P);
  }
}
proc j_ckP0 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (d : pub u64[26]) {
  local a : sec u64[24];
  local b : sec u64[32];
  if hd[10] <= 2 * hd[3] {
    j_ld(a, sx[d[1] + 8 * d[23] :+ 192]);
    j_ld4(b, sx[d[2] + 4 * (2816 * d[24] + 32) :+ 128]);
    j_list(sx, res, hd, a, b);
  } else { j_list(sx, res, hd, a[0 :+ 0], b[0 :+ 0]); }
}
/-- Round 13. -/
proc j_p2 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) (gam sg : pub u64[12]) (d : pub u64[26]) {
  local r : pub u64[128];
  local r2 : pub u64[128];
  local tl : sec u64[6240];
  local h : sec u64[122880];
  local e : pub u64[12];
  let m : u64 := 1942;
  j_rowp(r, tl, sx, hd, gam, sg, d);
  j_fold1(h, sx, tl, gam, r);
  j_lsig(e, hd, sg);
  j_terma(sx, h[12 :+ 12 * m], e, d[12]);
  if hd[10] <= 2 * hd[3] {
    j_rowq(r2, hd, d);
    j_fold1(h, sx, tl, gam, r2);
    j_termb(sx, h[12 :+ 12 * m], d[12], d[1] + 8 * d[23] + 384, j_wt(hd, 2 * hd[3] + 1, P), 1);
  }
  j_sum(sx, res, hd, ks, d[12], 12 * m, hd[7] + hd[8]);
}
/-- The element at place fr is copied to place to. -/
proc j_cmove (sx : mut sec u8[]) (to fr : pub u64) {
  local z : sec u64[12];
  j_ld(z, sx[fr :+ 96]);
  j_st(sx[to :+ 96], z);
}
/-- The vectors and the claim after the first fold. -/
proc j_p3 (sx : mut sec u8[]) (hd : pub u8[608]) (gam sg y : pub u64[12]) (d : pub u64[26]) {
  local r : pub u64[128];
  local r2 : pub u64[128];
  local tl : sec u64[6240];
  local l : pub u64[11664];
  local x : pub u64[10240];
  local z : sec u64[12];
  let m : u64 := d[15];
  let v : u64 := d[12] + 96 * (1944 + 2 * m + 2);
  let e : u64 := d[1] + 8 * d[23] + 96 * (1944 + 2);
  j_rowp(r, tl, sx, hd, gam, sg, d);
  j_pts(x);
  j_lagr(l, x, y, 0);
  j_eval1(sx, tl, l, gam, r, v + 96, v + 96 * (m + 2));
  j_cmove(sx, v, d[0] + 8 * (d[20] - 36));
  j_cmove(sx, v + 96 * (m + 1), d[0] + 8 * (d[20] - 24));
  if hd[10] < hd[7] {
    j_rowq(r2, hd, d);
    j_eval1(sx, tl, l, gam, r2, v + 96 * (2 * m + 3), v + 96 * (3 * m + 4));
    bzero(sx[v + 96 * (2 * m + 245) :+ 96 * (m - 242)]);
    bzero(sx[v + 96 * (3 * m + 246) :+ 96 * (m - 242)]);
    j_cmove(sx, v + 192 * (m + 1), e);
    j_cmove(sx, v + 288 * (m + 1), e + 96);
    j_target(z, sx, hd, gam, sg, d);
    j_claim1(sx, z, x, gam, y, d[12], v + 384 * (m + 1));
  }
}
/-- Round 15. -/
proc j_p4 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) (sg : pub u64[12]) (d : pub u64[26]) {
  local h : sec u64[122880];
  local e : pub u64[12];
  let m : u64 := d[15];
  let v : u64 := d[12] + 96 * (1944 + 2 * m + 2);
  j_fold2(h, sx, v, v + 96 * (m + 1), m, m);
  j_lsig(e, hd, sg);
  j_terma(sx, h[0 :+ 24 * m], e, d[12]);
  if hd[10] <= 2 * hd[3] {
    j_fold2(h, sx, v + 192 * (m + 1), v + 288 * (m + 1), m, 242);
    j_termb(sx, h[0 :+ 24 * m], d[12], d[1] + 8 * d[23] + 96 * (1944 + 4), j_wt(hd, 2 * hd[3] + 1, P), 1);
  }
  j_sum(sx, res, hd, ks, d[12], 24 * m, hd[7] + hd[8]);
}
/-- Round 17. -/
proc j_p6 (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (gam y : pub u64[12]) (gq : pub u64[32]) (d : pub u64[26]) {
  local l : pub u64[61440];
  local x : pub u64[10240];
  local a : sec u64[84];
  local b : sec u64[32];
  let m : u64 := d[15];
  let v : u64 := d[12] + 96 * (1944 + 2 * m + 2);
  j_count(x);
  j_lagi(l[0 :+ 12 * (m + 1)], x, y);
  j_edot(a[0 :+ 12], sx, l[0 :+ 12 * (m + 1)], v);
  j_edot(a[12 :+ 12], sx, l[0 :+ 12 * (m + 1)], v + 96 * (m + 1));
  j_blind(a[24 :+ 12], sx, gam, d[0], d[21], 8, P);
  if hd[10] < hd[7] {
    j_edot(a[36 :+ 12], sx, l[0 :+ 12 * (m + 1)], v + 192 * (m + 1));
    j_edot(a[48 :+ 12], sx, l[0 :+ 12 * (m + 1)], v + 288 * (m + 1));
    j_claim2(a[60 :+ 12], sx, x, y, m, d[12], v + 384 * (m + 1));
    j_blind(a[72 :+ 12], sx, gam, d[1], d[22], 8, P);
    j_blind(b, sx, gq, d[2], 2816 * d[24], 4, q);
    j_list(sx, res, hd, a, b);
  } else { j_list(sx, res, hd, a[0 :+ 36], b[0 :+ 0]); }
}
/-- The tests on the lists of round 17. -/
proc j_p7 (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) (sg : pub u64[12]) : u64 {
  local v : pub u64[1];
  local a : pub u64[48];
  local e : pub u64[12];
  local t : pub u64[12];
  local u : pub u64[12];
  let f : u64 := hd[3];
  let m : u64 := hd[7] + hd[8];
  let ok : u64 := j_fits(a[0 :+ 36], v, inp, ix, hd, 8, 0, m, 0, 0, 0, 0, 0, f + hd[6] - 1, 0, P);
  for g in 0..hd[6] {
    let k : u64 := j_fits(a[0 :+ 24], v, inp, ix, hd, 8, 0, m, 0, 0, 0, 0, 0, f + hd[6] - 1, sel(g == 0, 0, 128 + g), P);
    ok := ok & k;
    j_emul(t, a[0 :+ 12], a[12 :+ 12], P);
    j_epow(u, sg, g + 1, P);
    j_eby(t, u, P);
    j_vadd(e, t, P);
  }
  let k2 : u64 := j_fits(a[0 :+ 32], v, inp, ix, hd, 8, 0, hd[7], 0, 0, 378, 378, 0, f, 0, q);
  let k3 : u64 := j_fits(a, v, inp, ix, hd, 8, 0, hd[7], 36, 0, 0, 0, 0, f, 0, P);
  j_emul(t, a[0 :+ 12], a[12 :+ 12], P);
  j_vadd(e, t, P);
  return ok & k2 & k3 & j_same(e, a[24 :+ 12]);
}
/-- The replies to rounds 12 to 17. -/
proc j_ckP (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[75048]) (inp : pub u8[])
    (ix : pub u64[1288]) (d : pub u64[26]) : u64 {
  local c : pub u64[24];
  local y : pub u64[12];
  local gq : pub u64[32];
  local a : sec u64[1];
  let s : u64 := hd[9] - 12;
  let e : u64 := d[1] + 8 * d[23];
  let ok : u64 := 1;
  if s == 0 {
    ok := j_coin(c, inp, ix, hd, 0, P);
    let k : u64 := j_coin(gq, inp, ix, hd, 108, q);
    ok := ok & k & (j_same(c[12 :+ 12], y) ^ 1);
    j_st(px[d[13] :+ 192], c);
    j_st4(px[d[13] + 192 :+ 128], gq);
  } else {
    j_ld(c, px[d[13] :+ 192]);
    j_ld4(gq, px[d[13] + 192 :+ 128]);
  }
  if s == 2 || s == 4 { ok := j_coin(y, inp, ix, hd, 0, P); }
  if s == 4 { ok := ok & j_off(y, d[15]); }
  if s == 5 { ok := j_p7(hd, inp, ix, c[12 :+ 12]); }
  if ok == 1 {
    if s == 0 { j_p2(sx, res, hd, ks, c[0 :+ 12], c[12 :+ 12], d); }
    else if s == 1 {
      if hd[10] < hd[7] { j_masked(sx, inp[ix[0] :+ 54 * 1942], d[12] + 96, e + 384, 1942); }
      j_elt(sx, res, hd, e + 192);
    } else if s == 2 {
      j_p3(sx, hd, c[0 :+ 12], c[12 :+ 12], y, d);
      j_p4(sx, res, hd, ks, c[12 :+ 12], d);
    } else if s == 3 {
      if hd[10] < hd[7] { j_second(sx, inp, ix[0], d[12], e + 96 * (1944 + 4), d[15]); }
      j_elt(sx, res, hd, e + 288);
    } else if s == 4 { j_p6(sx, res, hd, c[0 :+ 12], y, gq, d); }
    else { j_list(sx, res, hd, a[0 :+ 0], y[0 :+ 0]); }
  }
  return 1 + ok;
}
end Threshold.JCode
