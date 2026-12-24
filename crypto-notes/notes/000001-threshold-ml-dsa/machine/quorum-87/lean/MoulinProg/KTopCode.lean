import MoulinProg.KStepCode
import MoulinProg.CStepCode
import MoulinProg.LExtCode
/-! The engines of key generation and resharing. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The lengths of the awaited reply. -/
proc j_planK (pl : mut pub u64[2320]) (hd : pub u8[608]) {
  local d : pub u64[18];
  local g0 : pub u64[7];
  local g1 : pub u64[7];
  let r : u64 := hd[9] - 2;
  j_offK(d, hd);
  j_kgeo(g0, hd, 0);
  j_kgeo(g1, hd, 1);
  if hd[1] == 3 { if r == 2 { pl[0] := 3984; pl[1] := 1824; } }
  else if r == 1 { pl[0] := d[16]; }
  else if 2 <= r && r < 15 { pl[0] := j_rowT[20 * (r - 2)]; }
  else if r == 16 { pl[0] := 23304; }
  else if r == 18 { pl[0] := 8112; }
  if r == 0 {
    for e in 0..g0[0] {
      let j : u64 := hd[16 + e];
      let a : u64 := j_sends(g0, e, hd[10]);
      let b : u64 := j_sends(g1, e, hd[10]);
      pl[528 + 2 * j] := a * ((d[12] + g0[1] - 1) / g0[1]);
      pl[529 + 2 * j] := a * ((d[14] + g0[1] - 1) / g0[1]);
      pl[1040 + 2 * j] := b * ((d[13] + g0[1] - 1) / g0[1]);
      pl[1041 + 2 * j] := b * ((d[15] + g0[1] - 1) / g0[1]);
    }
  }
}
/-- The reply to round 2: shares, then the squares. The text goes on at s; the result is its end. -/
proc j_step3 (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[]) (ix : pub u64[1288]) (d : pub u64[18]) (s : pub u64) : u64 {
  let e : u64 := s;
  j_shares(a, inp, ix, hd, ks, d);
  if hd[10] <= 2 * hd[3] {
    j_squares(a, hd, ks, s, d[0], d[16]);
    e := s + j_bytes(d[16], P);
  }
  return e;
}
proc j_nextK (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (rho : pub u8[32])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local d : pub u64[18];
  let r : u64 := hd[9] - 2;
  let x : u64 := res[0];
  let s : u64 := load64(hd[288 :+ _]) + x;
  let v : u64 := 2;
  j_offK(d, hd);
  if r < 15 {
    bzero(sx[s :+ 64]);
    if r == 0 { let e : u64 := j_step3(sx, hd, ks, inp, ix, d, s + 64); res[1] := e; }
    else { v := j_keyStep(px, sx, res, hd, ks, inp, d, s + 64); }
    res[0] := x;
    res[1] := res[1] - s;
    res[2] := 0;
    res[3] := 0;
    if r == 14 && v == 2 { j_ckK0(sx, res, hd, d[0 :+ _]); }
  } else if r < 21 {
    v := j_ckK(px, sx, res, hd, ks, inp, ix, d[0 :+ _]);
    if r == 20 && v == 2 { bzero(sx[d[0] :+ d[17] - d[0]]); }
  }
  return v;
}

/-- The parts i^h p(0) of the values of the kept deal. -/
proc j_parts (v : mut u64[]) (hd : pub u8[608]) (ks : u8[85672]) (p : pub u64) {
  local g : pub u64[7];
  local V : u64[32768];
  local o : u64[2048];
  local x : pub u64[64];
  local z : pub u64[128];
  j_kgeo(g, hd, 1);
  let n : u64 := g[4] + 1;
  j_seedpts(x[0 :+ n], hd, g);
  j_lag(z[0 :+ n], x[0 :+ n], 0, p);
  for b in 0..4 {
    if 512 * b * g[1] < len(v) {
      j_seedrows(V, hd, ks, g, 1, p, b);
      j_comb(o[512 * b :+ 512], z[0 :+ n], V[0 :+ 512 * n], p);
    }
  }
  j_powers(z, (hd[2] & 127) + 1, p);
  for k in 0..len(v) { v[k] := j_mont(o[k / g[1]], z[k % g[1]], p); }
}
/-- The entry of round 4 in one modulus: v holds the len(t) values of the share and the blind; the text goes to place dst. -/
proc j_hand (a : mut sec u8[]) (v : mut u64[4096]) (t : mut u64[]) (hd : pub u8[608]) (ks : sec u8[85672]) (dst p : pub u64) {
  let n : u64 := len(t);
  j_vscale(v, j_wt(hd, hd[7], p), p);
  j_parts(t, hd, ks, p);
  j_vsub(v[0 :+ n], t, p);
  for b in 0..8 { if 512 * b < n { j_pad(v[512 * b :+ _], hd, ks, 37, hd[7], p, b); } }
  j_pack(a[dst :+ j_bytes(n, p)], v[0 :+ n], p);
}
/-- An entry of 16 and 32 values goes to sent and to the text at s. -/
proc j_entry (a : mut sec u8[]) (res : mut pub u64[4]) (x : u64[16]) (y : u64[32]) (s : pub u64) {
  j_pack(a[0 :+ 72], x, P);
  j_pack(a[72 :+ 96], y, q);
  j_kmove(a, s + 64, 0, 168);
  res[1] := 232;
  res[2] := 16;
  res[3] := 32;
}
/-- Round 4 at an old party. -/
proc j_resh4 (a : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[85672]) (d : pub u64[18]) (s : pub u64) {
  local v : u64[4096];
  local t : u64[3984];
  j_ld(v[0 :+ 3968], ks[46760 :+ 31744]);
  j_ld(v[3968 :+ 16], a[d[0] + 128 :+ 128]);
  j_hand(a, v, t, hd, ks, s, P);
  j_zero(v);
  j_ld4(v[0 :+ 1792], ks[78504 :+ 7168]);
  j_ld4(v[1792 :+ 32], a[d[2] + 128 :+ 128]);
  j_hand(a, v, t[0 :+ 1824], hd, ks, s + 17928, q);
}
/-- The reply to round 5: Fit on the coin (the result), and the rows. -/
proc j_resh6 (px : mut pub u8[]) (a : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (inp : pub u8[])
    (ix : pub u64[1288]) (d : pub u64[18]) (s : pub u64) : u64 {
  local g : pub u64[16];
  local h : pub u64[32];
  local e : pub u64[1];
  local x : u64[16];
  local y : u64[32];
  let u : u64 := j_fits(g, e, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 0, 0, hd[3], 0, P);
  let v : u64 := j_fits(h, e, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, 72, 0, hd[3], 0, q);
  j_st(px[292896 :+ 128], g);
  j_st(px[293024 :+ 256], h);
  if hd[10] < hd[7] {
    j_ld(x, a[d[0] + 128 :+ 128]);
    j_ld4(y, a[d[2] + 128 :+ 128]);
    j_combw(x, g, ks[46760 :+ 31744], 0, 8, P);
    j_combw(y, h, ks[78504 :+ 7168], 0, 4, q);
  } else {
    j_ld(x, a[d[1] + 31744 :+ 128]);
    j_ld4(y, a[d[3] + 7168 :+ 128]);
    j_combw(x, g, a[d[1] :+ 31744], 0, 8, P);
    j_combw(y, h, a[d[3] :+ 7168], 0, 4, q);
  }
  j_entry(a, res, x, y, s);
  return u & v;
}
/-- Fit on both lists and Agree in one modulus: g is the coin, w the values of d, x the blind of d, y and z are room. -/
proc j_agree (x y z : mut pub u64[]) (g : pub u64[]) (w : pub u8[]) (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) (skip s p : pub u64) : u64 {
  let u : u64 := j_fits(y, g, inp, ix, hd, 8, 0, hd[7], 0, 0, 0, skip, 0, hd[3], 0, p);
  let v : u64 := j_fits(z, g, inp, ix, hd, 8, hd[7], hd[8], 0, 0, 0, skip, 0, hd[4], 0, p);
  j_combw(x, g, w, 0, s, p);
  j_vsub(y, z, p);
  return u & v & j_same(x, y);
}
proc j_resh7 (px : pub u8[]) (hd : pub u8[608]) (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local g : pub u64[32];
  local x : pub u64[32];
  local y : pub u64[32];
  local z : pub u64[32];
  j_ld(g[0 :+ 16], px[292896 :+ 128]);
  j_ld(x[0 :+ 16], px[31776 :+ 128]);
  let u : u64 := j_agree(x[0 :+ 16], y[0 :+ 16], z[0 :+ 16], g[0 :+ 16], px[32 :+ 31744], hd, inp, ix, 0, 8, P);
  j_ld(g, px[293024 :+ 256]);
  j_ld4(x, px[39072 :+ 128]);
  let v : u64 := j_agree(x, y, z, g, px[31904 :+ 7168], hd, inp, ix, 72, 4, q);
  return u & v;
}
proc j_nextR (px : mut pub u8[]) (sx : mut sec u8[]) (res : mut pub u64[4]) (hd : pub u8[608]) (ks : sec u8[85672]) (rho : pub u8[32])
    (inp : pub u8[]) (ix : pub u64[1288]) : u64 {
  local d : pub u64[18];
  local z : pub u64[1824];
  local x : u64[16];
  local y : u64[32];
  let r : u64 := hd[9] - 2;
  let s : u64 := load64(hd[288 :+ _]) + res[0];
  let v : u64 := 2;
  j_offK(d, hd);
  bzero(sx[s :+ 64]);
  res[1] := 64;
  res[2] := 0;
  res[3] := 0;
  if r == 0 { j_shares(sx, inp, ix, hd, ks, d); }
  else if r == 1 { if hd[10] < hd[7] { j_resh4(sx, hd, ks, d, s + 64); res[1] := 23464; } }
  else if r == 2 {
    j_unpackw(px[32 :+ 31872], inp[8 :+ 17928], P);
    j_unpack(z, inp[17936 :+ 5472], q);
    j_st4(px[31904 :+ 7296], z);
    if hd[10] < hd[7] { j_ld(x, sx[d[0] :+ 128]); j_ld4(y, sx[d[2] :+ 128]); j_entry(sx, res, x, y, s); }
  } else if r == 3 {
    v := j_resh6(px, sx, res, hd, ks, inp, ix, d, s);
    v := v + 1;
    if hd[10] < hd[7] { bzero(sx[d[0] :+ d[17] - d[0]]); }
  } else {
    v := 1 + j_resh7(px, hd, inp, ix);
    j_kmove(sx, 8192, d[1], 31744);
    j_kmove(sx, 39936, d[3], 7168);
    bzero(sx[d[0] :+ d[17] - d[0]]);
  }
  return v;
}
end Threshold.JCode
