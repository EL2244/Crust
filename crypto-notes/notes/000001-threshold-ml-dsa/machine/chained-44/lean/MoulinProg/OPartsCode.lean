import MoulinProg.OPickCode
import MoulinProg.LPolyCode
import MoulinProg.LFftCode
import MoulinProg.LGaussCode
import MoulinProg.LStreamCode
import MoulinProg.SCode
/-! Parts of the steps after the outputs: symbols, tags, the key, the attempts. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_move (a : mut u8[]) (dst src n : pub u64) { for i in 0..n { a[dst + i] := a[src + i]; } }
/-- The symbols at y of the n values that are packed at src, packed at dst. -/
proc j_symbols (a : mut u8[]) (src dst n f y p : pub u64) {
  local v : u64[4096];
  local r : u64[64];
  let c : u64 := 64 * (f + 1);
  for b in 0..(n + c - 1) / c {
    let m : u64 := sel(n - c * b < c, n - c * b, c);
    let g : u64 := (m + f) / (f + 1);
    j_unpack(v[0 :+ m], a[src + j_bytes(c * b, p) :+ j_bytes(m, p)], p);
    j_sym(r[0 :+ g], v[0 :+ m], f, y, p);
    j_pack(a[dst + j_bytes(64 * b, p) :+ j_bytes(g, p)], r[0 :+ g], p);
  }
}
/-- Tags under th for the first n places but the own one, from x on: on the np and nq values at src (sym = 0), or on their symbols, which
are formed at buf (sym = 1). The result is the end of the tags. -/
proc j_otags (sx : mut sec u8[]) (ks : sec u8[67872]) (hd : pub u8[608]) (th : pub u8[64]) (nm : pub u8[]) (n np nq sym src buf x : pub u64) : u64 {
  local t : sec u8[32];
  let f : u64 := hd[3];
  let y : u64 := x;
  for k in 0..128 {
    if k < n {
      let j : u64 := hd[16 + k];
      if j != hd[2] {
        if sym == 0 { j_tag(t, ks[1312 + 64 * j :+ 64], th, nm, sx[src :+ j_bytes(np, P) + 3 * nq], hd[2], j, np, nq); }
        else {
          let gp : u64 := (np + f) / (f + 1);
          let gq : u64 := (nq + f) / (f + 1);
          j_symbols(sx, src, buf, np, f, (j & 127) + 1, P);
          j_symbols(sx, src + j_bytes(np, P), buf + j_bytes(gp, P), nq, f, (j & 127) + 1, q);
          j_tag(t, ks[1312 + 64 * j :+ 64], th, nm, sx[buf :+ j_bytes(gp, P) + 3 * gq], hd[2], j, gp, gq);
        }
        bcopy(sx[y :+ 32], t);
        y := y + 32;
      }
    }
  }
  return y;
}
/-- rho from the late seed. -/
proc j_rho (rho : mut pub u8[32]) (sd : pub u64[12]) {
  bzero(rho);
  for i in 0..12 {
    let c : u64 := sd[11 - i];
    for k in 0..32 {
      let x : u64 := rho[k] * P + c;
      rho[k] := x & 255;
      c := x >> 8;
    }
  }
}
proc j_pkof (pk : mut pub u8[1312]) (rho : pub u8[32]) (t : pub u8[3072]) {
  local u : pub u32[1024];
  for n in 0..1024 { u[n] := (j_ld3(t[3 * n :+ 3]) + 4095) >> 13; }
  bcopy(pk[0 :+ 32], rho);
  pack(pk[32 :+ 1280], u, 10);
}
/-- Row l of the weights of Tie: the bytes, and the weights modulo p times the scale. -/
proc j_tie (b : mut pub u8[2048]) (rid : pub u8[64]) (sd : pub u8[54]) (l : pub u64) {
  local h : pub u8[4];
  h[0] := 70;
  h[3] := l;
  xof cshake b (h[0 :+ 3], rid, sd, h[3 :+ 1]);
}
proc j_weights (w : mut pub u64[2048]) (b : pub u8[2048]) (p : pub u64) {
  for n in 0..2048 { w[n] := j_up(j_sub(b[n] & 15, 8, p), p); }
}
/-- d centred plus d_q, modulo q. -/
proc j_shift (d : mut pub u64[2048]) (px : pub u8[]) {
  for n in 0..2048 { d[n] := j_add(j_cen(load64(px[32 + 8 * n :+ 8])), load32(px[16808 + 4 * n :+ 4]), q); }
}
/-- The share of Abar sq, from the outputs. -/
proc j_tz (v : mut sec u64[1024]) (sx : sec u8[]) (rho : pub u8[32]) {
  local A : pub u32[4096];
  local u : sec u64[2048];
  local y : sec u32[2048];
  local w : sec u32[1024];
  expandA(A, rho);
  j_ld4(u, sx[52728 :+ 8192]);
  j_narrow(y, u);
  abar(w, A, y);
  j_widen(v, w);
}
/-- t grows by Abar d for the Sum d of round 24. -/
proc j_movet (t : mut pub u64[1024]) (px : pub u8[]) (rho : pub u8[32]) {
  local A : pub u32[4096];
  local d : pub u64[2048];
  local y : pub u32[2048];
  local w : pub u32[1024];
  expandA(A, rho);
  j_shift(d, px);
  j_narrow(y, d);
  abar(w, A, y);
  j_widen(d[0 :+ 1024], w);
  j_vadd(t, d[0 :+ 1024], q);
}
/-- The two bits and the 49 values of Tie modulo P, and the 49 values modulo q. -/
proc j_tee (vp : mut sec u64[51]) (vq : mut sec u64[49]) (sx : sec u8[]) (rid : pub u8[64]) (sd : pub u8[54]) {
  local s : sec u64[2048];
  local u : sec u64[2097];
  local m : sec u64[49];
  local b : pub u8[2048];
  local w : pub u64[2048];
  j_ld(s, sx[8192 :+ 16384]);
  j_ld4(u, sx[52728 :+ 8388]);
  j_ld(m, sx[52336 :+ 392]);
  j_ld(vp[0 :+ 2], sx[52224 :+ 16]);
  for l in 0..49 {
    j_tie(b, rid, sd, l);
    j_weights(w, b, P);
    vp[2 + l] := j_add(j_dot(w, s, 0, 1, P), m[l], P);
    j_weights(w, b, q);
    vq[l] := j_add(j_dot(w, u, 0, 1, q), u[2048 + l], q);
  }
}
/-- The two bits, and Tie on the opened values zp and zq. -/
proc j_keytie (zp : pub u64[51]) (zq : pub u64[49]) (px : pub u8[]) (rid : pub u8[64]) (sd : pub u8[54]) : u64 {
  local d : pub u64[2048];
  local b : pub u8[2048];
  local w : pub u64[2048];
  let ok : u64 := (zp[0] == 1) & (zp[1] == 1);
  j_shift(d, px);
  for l in 0..49 {
    j_tie(b, rid, sd, l);
    j_weights(w, b, q);
    let x : u64 := j_cen(j_sub(zp[2 + l], load64(px[16416 + 8 * l :+ 8]), P));
    let y : u64 := j_add(j_add(zq[l], load32(px[25000 + 4 * l :+ 4]), q), j_dot(w, d, 0, 1, q), q);
    ok := ok & (x == y);
  }
  return ok;
}
/-- The secret part of the stored share at o: the share and the pair keys toward the n places from position a on. -/
proc j_file (sx : mut sec u8[]) (px : pub u8[]) (hd : pub u8[608]) (ks : sec u8[67872]) (a n o : pub u64) {
  local v : sec u64[2176];
  local d : pub u64[2176];
  j_ld(v, sx[8192 :+ 17408]);
  if hd[1] == 3 { j_ld(d, px[32 :+ 17408]); j_vadd(v, d, P); }
  j_pack(sx[o :+ 9792], v, P);
  if hd[1] == 3 { j_ld4(v[0 :+ 1024], sx[25600 :+ 4096]); j_ld4(d[0 :+ 1024], px[17568 :+ 4096]); }
  else { j_ld4(v[0 :+ 1024], sx[52728 :+ 4096]); j_shift(d[0 :+ _], px); }
  j_vadd(v[0 :+ 1024], d[0 :+ 1024], q);
  j_pack(sx[o + 9792 :+ 3072], v[0 :+ 1024], q);
  bzero(sx[o + 12864 :+ 8192]);
  for k in 0..n {
    let j : u64 := hd[16 + a + k];
    if j != hd[2] { bcopy(sx[o + 12864 + 64 * (j & 127) :+ 64], ks[1312 + 64 * j :+ 64]); }
  }
}
/-- Round 24: the text at o. -/
proc j_conv (sx : mut sec u8[]) (hd : pub u8[608]) (ks : sec u8[67872]) (o : pub u64) {
  local h : pub u8[5];
  local wk : sec u8[64];
  local e : sec u64[2560];
  local a : sec u64[2560];
  h[0] := 90;
  h[3] := hd[2];
  xof cshake wk (h[0 :+ 3], ks[1192 :+ 64], hd[544 :+ 64], h[3 :+ 2]);
  for i in 0..10 { j_wide(e[256 * i :+ _], wk, i); }
  j_ld(a[0 :+ 2048], sx[8192 :+ 16384]);
  j_ld(a[2048 :+ 49], sx[52336 :+ 392]);
  j_vscale(a, j_wt(hd, 2 * hd[3] + 1, P), P);
  for n in 0..2560 { a[n] := j_sub(a[n], j_sgn(e[n], P), P); }
  for b in 0..5 { j_pad(a[512 * b :+ _], hd, ks, 37, hd[7], P, b); }
  j_pack(sx[o :+ 9437], a[0 :+ 2097], P);
  j_zero(a);
  j_ld4(a[0 :+ 2097], sx[52728 :+ 8388]);
  j_vscale(a, j_wt(hd, 2 * hd[3] + 1, q), q);
  for n in 0..2560 { a[n] := j_sub(j_sgn(e[n], q), a[n], q); }
  for b in 0..5 { j_pad(a[512 * b :+ _], hd, ks, 37, hd[7], q, b); }
  j_pack(sx[o + 9437 :+ 6291], a[0 :+ 2097], q);
}
/-- The places of the kits, of the uniform values of phase number p, and of the own symbols of a batch. -/
proc j_kitat (hd : pub u8[608]) : u64 { return 24576 + 29760 * hd[5]; }
proc j_extat (hd : pub u8[608]) (p : pub u64) : u64 { return 182016 + 29760 * hd[5] + p * (80 + 480 * hd[7]); }
proc j_hold (hd : pub u8[608]) : u64 {
  let r : u64 := 0;
  if hd[1] & 1 == 0 { r := load64(hd[280 :+ 8]) - 81920; }
  return r;
}
proc j_ldq (y : mut u32[]) (s : u8[]) { for i in 0..len(y) { y[i] := load32(s[4 * i :+ 4]); } }
/-- The shares of Abar yh for the K nonces, at o. -/
proc j_formw (sx : mut sec u8[]) (rho : pub u8[32]) (K o : pub u64) {
  local A : pub u32[4096];
  local y : sec u32[2048];
  local w : sec u32[1024];
  local u : sec u64[1024];
  expandA(A, rho);
  for k in 0..K {
    j_ldq(y, sx[24576 + 21568 * K + 8192 * k :+ 8192]);
    abar(w, A, y);
    j_widen(u, w);
    j_pack(sx[o + 3072 * k :+ 3072], u, q);
  }
}
/-- As j_long, on the values modulo q that stand s bytes into each entry. -/
proc j_longq (r : mut pub u64[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (g s : pub u64) {
  local a : pub u64[4096];
  local c : pub u64[4096];
  local x : pub u64[64];
  let m : u64 := (len(r) + g) / (g + 1);
  j_points(x[0 :+ g + 1], hd, 0);
  j_coefs(c[0 :+ (g + 1) * (g + 1)], x[0 :+ g + 1], q);
  for b in 0..(m + 63) >> 6 {
    let n : u64 := sel(m - 64 * b < 64, m - 64 * b, 64);
    j_rows(a[0 :+ (g + 1) * n], x, inp, ix, hd, 8, 0, g + 1, 64 * b, n, 0, s, s, 0, q);
    for t in 0..n {
      for u in 0..g + 1 {
        let z : u64 := (g + 1) * (64 * b + t) + u;
        if z < len(r) { r[z] := j_dot1(c[(g + 1) * u :+ g + 1], a, t, n, q); }
      }
    }
  }
}
/-- The eight polynomials of x as lanes. -/
proc j_lanes (a : mut u64[5184]) (x : u64[2048]) { for j in 0..256 { for i in 0..8 { a[8 * j + i] := x[256 * i + j]; } } }
/-- For each nonce, u takes the place of the slots of u', and x is erased. -/
proc j_keyin (sx : mut sec u8[]) (st : pub u64[2048]) (K : pub u64) {
  local t : pub u64[1296];
  local b : pub u64[5184];
  local c : pub u64[5184];
  local x : sec u64[2048];
  local v : sec u64[5184];
  local y : sec u64[5184];
  local u : sec u64[648];
  local r : sec u64[256];
  j_slottab(t);
  j_lanes(b, st);
  j_slots(c, b, t, 8);
  for k in 0..648 { for i in 0..8 { b[8 * k + i] := j_up(c[8 * ((648 - k) % 648) + i], P); } }
  for a in 0..K {
    let o : u64 := 24576 + 21568 * a;
    j_ld(x, sx[o :+ 16384]);
    j_lanes(v, x);
    j_slots(y, v, t, 8);
    j_ld(u, sx[o + 16384 :+ 5184]);
    for k in 0..648 { u[k] := j_add(u[k], j_dot1(b[8 * k :+ 8], y, 8 * k, 1, P), P); }
    j_unslots(r, u, t);
    bzero(sx[o :+ 21568]);
    j_st(sx[o + 16384 :+ 2048], r);
  }
  bzero(sx[8192 :+ 16384]);
}
end Threshold.JCode
