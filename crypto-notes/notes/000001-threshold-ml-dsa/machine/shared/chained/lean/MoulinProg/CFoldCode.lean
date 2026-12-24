import MoulinProg.LExtCode
import MoulinProg.LFftCode
import MoulinProg.LPolyCode
/-! The folds of the check on a row of products. A row is described by q: 0 the form of the head (1 squares, 2 roots), 1 its length,
2, 3, 4 the places of sources, roots and inverse roots, 5, 6 those of the logged factors, 7 the number of products, 8 the number of
relations before the row, 9 the length of the tail, 10 not used (M1 = 972), 11 M2, 12 the number of segments, 13, 14 the products and relations so
far, and from 16, 48, 80 on the first product, the relations before, and the products of each relation of a segment. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The limbs of the matrix of the product with b. -/
proc j_gmat (g : mut u32[128]) (b : u64[8]) {
  for a in 0..8 {
    for c in 0..8 {
      let z : u32 := sel(c < a, 17, 1);
      let v : u64 := b[(8 + c - a) & 7];
      g[8 * a + c] := fit32(v & 4194303) * z;
      g[64 + 8 * a + c] := fit32(v >> 22) * z;
    }
  }
}
/-- x := x b / 2^44. -/
proc j_gmul (x : mut u64[8]) (g : u32[128]) {
  local t0 : u64[8];
  local t1 : u64[8];
  local t2 : u64[8];
  for a in 0..8 {
    let x0 : u32 := x[a] & 4194303;
    let x1 : u32 := x[a] >> 22;
    for c in 0..8 {
      t0[c] := t0[c] + x0 * g[8 * a + c];
      t1[c] := t1[c] + x0 * g[64 + 8 * a + c] + x1 * g[8 * a + c];
      t2[c] := t2[c] + x1 * g[64 + 8 * a + c];
    }
  }
  for c in 0..8 { x[c] := j_redc(t0[c], t1[c], t2[c]); }
}
/-- The same for a public b, on words: place 16 c + 2 a + i holds entry (a, c) of the matrix times 2^(22 + 17 i - 44). -/
proc j_wmat (g : mut pub u64[128]) (b : pub u64[8]) {
  for c in 0..8 {
    for a in 0..8 {
      let v : u64 := b[(8 + c - a) & 7] * sel(c < a, 17, 1);
      g[16 * c + 2 * a] := j_montp(v, 4194304);
      g[16 * c + 2 * a + 1] := j_montp(v, 12135302471);
    }
  }
}
/-- The sum of l[k] g[k], divided by 2^22. -/
proc j_wdot (l : u32[16]) (g : pub u64[16]) : u64 {
  let t : u64 := l[0] * g[0] + l[1] * g[1] + l[2] * g[2] + l[3] * g[3] + l[4] * g[4] + l[5] * g[5] + l[6] * g[6] + l[7] * g[7];
  t := t + l[8] * g[8] + l[9] * g[9] + l[10] * g[10] + l[11] * g[11] + l[12] * g[12] + l[13] * g[13] + l[14] * g[14] + l[15] * g[15];
  return j_csub(j_step(t), P);
}
/-- x := x b / 2^44, on limbs of 17 bits. -/
proc j_wmul (x : mut u64[8]) (g : pub u64[128]) {
  local l : u32[16];
  for a in 0..8 { l[2 * a] := x[a] & 131071; l[2 * a + 1] := x[a] >> 17; }
  for c in 0..8 { x[c] := j_wdot(l, g[16 * c :+ 16]); }
}
/-- Appends n relations of k products each. -/
proc j_cseg (q : mut pub u64[128]) (n k : pub u64) {
  if k != 0 && n != 0 {
    let s : u64 := q[12];
    q[16 + s] := q[13];
    q[48 + s] := q[14];
    q[80 + s] := k;
    q[12] := s + 1;
    q[13] := q[13] + n * k;
  }
  q[14] := q[14] + n;
}
/-- The number of the relation of product t. -/
proc j_iota (q : pub u64[128]) (t : pub u64) : u64 {
  let s : u64 := 0;
  for u in 1..q[12] { if q[16 + u] <= t { s := u; } }
  let r : u64 := t - q[16 + s];
  if q[80 + s] != 1 { r := r / q[80 + s]; }
  return q[48 + s] + r + 1;
}
/-- The factors of product t, or zeros. -/
proc j_pair (v : mut u64[2]) (sx : u8[]) (q : pub u64[128]) (t : pub u64) {
  if t < q[1] {
    if q[0] == 1 {
      v[0] := load64(sx[q[2] + 8 * t :+ 8]);
      v[1] := v[0];
    } else {
      let r : u64 := load64(sx[q[3] + 8 * (t >> 1) :+ 8]);
      if t & 1 == 0 {
        let a : u64 := load64(sx[q[2] + 8 * (t >> 1) :+ 8]);
        v[0] := j_sub(a, r, P);
        v[1] := j_add(a, r, P);
      } else {
        v[0] := load64(sx[q[4] + 8 * (t >> 1) :+ 8]);
        v[1] := r;
      }
    }
  } else if t < q[7] {
    v[0] := load64(sx[q[5] + 8 * (t - q[1]) :+ 8]);
    v[1] := load64(sx[q[6] + 8 * (t - q[1]) :+ 8]);
  } else {
    v[0] := 0;
    v[1] := 0;
  }
}
/-- The weight w moves from relation i to that of product t, whose number is the result. g is the matrix of the scaled coin. -/
proc j_wnext (w : mut pub u64[8]) (g : pub u64[128]) (gam : pub u64[8]) (q : pub u64[128]) (t i : pub u64) : u64 {
  local e : pub u64[8];
  let n : u64 := j_iota(q, t);
  if n == i + 1 { j_wmul(w, g); }
  else if n != i { j_epow(e, gam, n - i, P); j_eby(w, e, P); }
  return n;
}
/-- For each piece j that holds a product: the number ix[j] of the relation of its first product, and its scaled weight. -/
proc j_starts (w : mut pub u64[7776]) (ix : mut pub u64[972]) (gam : pub u64[8]) (q : pub u64[128]) {
  local u : pub u64[8];
  local e : pub u64[8];
  let i : u64 := 0;
  let d : u64 := 0;
  j_epow(u, gam, q[8], P);
  j_epow(e, gam, 0, P);
  for j in 0..972 {
    if q[11] * j < q[7] {
      let n : u64 := j_iota(q, q[11] * j);
      if n - i != d { d := n - i; j_epow(e, gam, d, P); }
      j_eby(u, e, P);
      i := n;
    }
    ix[j] := i;
    j_copy(w[8 * j :+ 8], u);
  }
}
/-- The factors of eight columns from p on. -/
proc j_gather (x y : mut u64[7776]) (sx : u8[]) (q : pub u64[128]) (p : pub u64) {
  local v : u64[2];
  for j in 0..972 {
    for c in 0..8 {
      j_pair(v, sx, q, q[11] * j + p + c);
      x[8 * j + c] := v[0];
      y[8 * j + c] := v[1];
    }
  }
}
/-- Row j of h grows by row j of x times lane c of row j of y, divided by 2^44. -/
proc j_acc (h : mut u64[]) (x y : u64[7776]) (c : pub u64) {
  for j in 0..len(h) >> 3 {
    let b : u64 := y[8 * j + c];
    for k in 8 * j..8 * j + 8 { h[k] := h[k] + j_montp(x[k], b); }
  }
}
/-- The same with whole rows of y. -/
proc j_acce (h : mut u64[]) (x y : u64[7776]) {
  local g : u32[128];
  local e : u64[8];
  for j in 0..len(h) >> 3 {
    j_gmat(g, y[8 * j :+ 8]);
    j_copy(e, x[8 * j :+ 8]);
    j_gmul(e, g);
    for k in 0..8 { h[8 * j + k] := h[8 * j + k] + e[k]; }
  }
}
/-- The weighted left factors of column p. The result is 1 if the column meets the tail. -/
proc j_left (x : mut sec u64[7776]) (w : mut pub u64[7776]) (ix : mut pub u64[972]) (xb : sec u64[7776]) (tl : sec u64[2080])
    (g : pub u64[128]) (gam : pub u64[8]) (q : pub u64[128]) (p : pub u64) : u64 {
  let wide : u64 := 0;
  for j in 0..972 {
    let t : u64 := q[11] * j + p;
    if t < q[7] {
      ix[j] := j_wnext(w[8 * j :+ 8], g, gam, q, t, ix[j]);
      let a : u64 := xb[8 * j + (p & 7)];
      for k in 8 * j..8 * j + 8 { x[k] := j_montw(a, w[k]); }
    } else if t < q[7] + q[9] {
      j_copy(x[8 * j :+ 8], tl[16 * (t - q[7]) :+ 8]);
      wide := 1;
    } else { j_zero(x[8 * j :+ 8]); }
  }
  return wide;
}
/-- The right factors of the tail in column p. -/
proc j_right (y : mut sec u64[7776]) (tl : sec u64[2080]) (q : pub u64[128]) (p : pub u64) {
  for j in 0..972 {
    let t : u64 := q[11] * j + p;
    if q[7] <= t && t < q[7] + q[9] { j_copy(y[8 * j :+ 8], tl[16 * (t - q[7]) + 8 :+ 8]); } else { j_zero(y[8 * j :+ 8]); }
  }
}
/-- Column p enters h: rows below M1 at the even points, the others at the odd points. -/
proc j_column (h : mut sec u64[40960]) (w : mut pub u64[7776]) (ix : mut pub u64[972]) (x y yt yu : mut sec u64[7776])
    (xb ye yo : sec u64[7776]) (tl : sec u64[2080]) (rt : pub u64[1944]) (tw : pub u64[972]) (g : pub u64[128]) (gam : pub u64[8])
    (q : pub u64[128]) (p : pub u64) {
  let wide : u64 := j_left(x, w, ix, xb, tl, g, gam, q, p);
  j_acc(h[0 :+ 7776], x, ye, p & 7);
  if wide == 1 {
    j_right(yt, tl, q, p);
    j_acce(h[0 :+ 7776], x, yt);
    j_odd(yu, yt, rt, tw, 8);
  }
  j_oddl(y, x, rt, tw, 8);
  j_acc(h[7776 :+ 7776], y, yo, p & 7);
  if wide == 1 { j_norm(y); j_acce(h[7776 :+ 7776], y, yu); }
}
/-- Row j of h is the inner product at point j of the first fold. -/
proc j_fold1 (h : mut sec u64[40960]) (sx : sec u8[]) (tl : sec u64[2080]) (gam : pub u64[8]) (q : pub u64[128]) {
  local w : pub u64[7776];
  local ix : pub u64[972];
  local rt : pub u64[1944];
  local tw : pub u64[972];
  local g : pub u64[128];
  local gm : pub u64[8];
  local xb : sec u64[7776];
  local ye : sec u64[7776];
  local yo : sec u64[7776];
  local x : sec u64[7776];
  local y : sec u64[7776];
  local yt : sec u64[7776];
  local yu : sec u64[7776];
  j_oddtab(rt, tw);
  j_epow(gm, gam, 1, P);
  j_wmat(g, gm);
  j_starts(w, ix, gam, q);
  j_zero(h);
  for b in 0..(q[11] + 7) >> 3 {
    j_gather(xb, ye, sx, q, 8 * b);
    j_copy(x, ye);
    j_odd(yo, x, rt, tw, 8);
    for c in 0..8 { if 8 * b + c < q[11] { j_column(h, w, ix, x, y, yt, yu, xb, ye, yo, tl, rt, tw, g, gam, q, 8 * b + c); } }
  }
  for k in 0..15552 { h[k] := j_up(j_redp(h[k]), P); }
}
/-- The points of the first fold. -/
proc j_pts (x : mut pub u64[5120]) {
  let r : u64 := 1;
  for j in 0..972 {
    x[j] := r;
    x[972 + j] := j_montp(r, 6212270541);
    r := j_montp(r, 12876713396);
  }
}
/-- As j_dens, for the points 0, 1, ...: the products are k! (n - 1 - k)! with a sign. -/
proc j_deni (d t : mut pub u64[]) {
  let r : u64 := 1;
  for k in 0..len(t) { t[k] := r; r := j_mul(r, k + 1, P); }
  for k in 0..len(d) {
    let v : u64 := j_mul(t[k], t[len(d) - 1 - k], P);
    if (len(d) - 1 - k) & 1 == 1 { v := j_sub(0, v, P); }
    d[k] := v;
  }
  j_binv(d, t, P);
}
/-- The scaled weights at y of the points x = 0, 1, ..., len(l) / 8 of them. -/
proc j_lagi (l : mut pub u64[]) (x : pub u64[5120]) (y : pub u64[8]) {
  local d : pub u64[5120];
  local t : pub u64[5120];
  let n : u64 := len(l) >> 3;
  j_deni(d[0 :+ n], t[0 :+ n]);
  j_numse(l, d[0 :+ n], x[0 :+ n], y);
}
/-- The same for the points x of the first fold: the roots of order 972 (full = 0), or all of order 1944 but the last (full = 1). -/
proc j_lagr (l : mut pub u64[]) (x : pub u64[5120]) (y : pub u64[8]) (full : pub u64) {
  local d : pub u64[1944];
  let n : u64 := len(l) >> 3;
  let c : u64 := sel(full == 1, 11670040294, 7048549939);
  for k in 0..n {
    let v : u64 := x[k];
    if full == 1 { v := j_mul(v, j_sub(v, x[n], P), P); }
    d[k] := j_montp(v, c);
  }
  j_numse(l, d[0 :+ n], x[0 :+ n], y);
}
/-- Piece j enters the values at the coin with the scaled weight l; u is its first weight times l. -/
proc j_piece (xs ys : mut sec u64[20480]) (u : mut pub u64[8]) (sx : sec u8[]) (tl : sec u64[2080]) (l : pub u64[8]) (g : pub u64[128])
    (gam : pub u64[8]) (q : pub u64[128]) (j i0 : pub u64) {
  local v : sec u64[2];
  local e : sec u64[8];
  let i : u64 := i0;
  for p in 0..q[11] {
    let t : u64 := q[11] * j + p;
    if t < q[7] {
      i := j_wnext(u, g, gam, q, t, i);
      j_pair(v, sx, q, t);
      for k in 0..8 {
        xs[8 * p + k] := xs[8 * p + k] + j_montw(v[0], u[k]);
        ys[8 * p + k] := ys[8 * p + k] + j_montw(v[1], l[k]);
      }
    } else if t < q[7] + q[9] {
      j_emont(e, tl[16 * (t - q[7]) :+ 8], l, P);
      for k in 0..8 { xs[8 * p + k] := xs[8 * p + k] + e[k]; }
      j_emont(e, tl[16 * (t - q[7]) + 8 :+ 8], l, P);
      for k in 0..8 { ys[8 * p + k] := ys[8 * p + k] + e[k]; }
    }
  }
}
/-- 1 if the M2 places from t on hold products whose relations follow one another. -/
proc j_flat (q : pub u64[128]) (t : pub u64) : u64 {
  let s : u64 := 0;
  for u in 0..q[12] { if q[16 + u] <= t { s := u; } }
  let e : u64 := q[13];
  if s + 1 < q[12] { e := q[17 + s]; }
  return (t < q[7]) & (q[80 + s] == 1) & (t + q[11] <= e);
}
/-- Place 2 k + i holds b[k] times 2^(22 + 17 i - 44). -/
proc j_tab3 (g : mut pub u64[16]) (b : pub u64[8]) {
  for k in 0..8 {
    g[2 * k] := j_montp(b[k], 4194304);
    g[2 * k + 1] := j_montp(b[k], 12135302471);
  }
}
/-- x grows by v b / 2^44, in words below 2P. -/
proc j_add3 (x : mut u64[8]) (v : u64) (g : pub u64[16]) {
  let v0 : u32 := v & 131071;
  let v1 : u32 := v >> 17;
  unroll k in 0..8 { x[k] := x[k] + j_step(v0 * g[2 * k] + v1 * g[2 * k + 1]); }
}
/-- As j_piece for such a piece, with the first weight in all places. -/
proc j_even (xr ys : mut sec u64[20480]) (sx : sec u8[]) (u l : pub u64[8]) (q : pub u64[128]) (j : pub u64) {
  local a : pub u64[16];
  local b : pub u64[16];
  local v : sec u64[2];
  j_tab3(a, u);
  j_tab3(b, l);
  for p in 0..q[11] {
    j_pair(v, sx, q, q[11] * j + p);
    j_add3(xr[8 * p :+ 8], v[0], a);
    j_add3(ys[8 * p :+ 8], v[1], b);
  }
}
/-- Row p of xs grows by row p of xr times gam^p. -/
proc j_mixr (xs : mut sec u64[20480]) (xr : sec u64[20480]) (g : pub u64[128]) (gam : pub u64[8]) (m : pub u64) {
  local e : pub u64[8];
  local z : sec u64[8];
  j_epow(e, gam, 0, P);
  for p in 0..m {
    j_emont(z, xr[8 * p :+ 8], e, P);
    j_vadd(xs[8 * p :+ 8], z, P);
    j_wmul(e, g);
  }
}
/-- The two vectors after the first fold, written to the rows from ox and oy on; l holds the scaled weights of the pieces. -/
proc j_eval1 (sx : mut sec u8[]) (tl : sec u64[2080]) (l : pub u64[7776]) (gam : pub u64[8]) (q : pub u64[128]) (ox oy : pub u64) {
  local w : pub u64[7776];
  local ix : pub u64[972];
  local g : pub u64[128];
  local u : pub u64[8];
  local xs : sec u64[20480];
  local ys : sec u64[20480];
  local xr : sec u64[20480];
  j_epow(u, gam, 1, P);
  j_wmat(g, u);
  j_starts(w, ix, gam, q);
  for j in 0..972 {
    j_emont(u, w[8 * j :+ 8], l[8 * j :+ 8], P);
    if j_flat(q, q[11] * j) == 1 { j_even(xr, ys, sx, u, l[8 * j :+ 8], q, j); }
    else { j_piece(xs, ys, u, sx, tl, l[8 * j :+ 8], g, gam, q, j, ix[j]); }
  }
  for k in 0..8 * q[11] { xs[k] := j_redp(xs[k]); ys[k] := j_redp(ys[k]); xr[k] := j_redp(xr[k]); }
  j_mixr(xs, xr, g, gam, q[11]);
  j_st(sx[ox :+ 64 * q[11]], xs[0 :+ 8 * q[11]]);
  j_st(sx[oy :+ 64 * q[11]], ys[0 :+ 8 * q[11]]);
}
/-- r is the sum of the rows from o on, with the scaled weights l. -/
proc j_edot (r : mut sec u64[8]) (sx : sec u8[]) (l : pub u64[]) (o : pub u64) {
  local e : sec u64[8];
  j_zero(r);
  for j in 0..len(l) >> 3 {
    j_ld(e, sx[o + 64 * j :+ 64]);
    j_eby(e, l[8 * j :+ 8], P);
    j_vadd(r, e, P);
  }
}
/-- The sum over j <= m of row j of a divided by y - j; iv holds the scaled inverses. -/
proc j_far (r : mut sec u64[16]) (a0 a1 : sec u32[40960]) (iv : pub u64[5120]) (m y : pub u64) {
  local t0 : sec u64[16];
  local t1 : sec u64[16];
  local t2 : sec u64[16];
  j_zero(r);
  for b in 0..(m + 64) >> 6 {
    j_zero(t0);
    j_zero(t1);
    j_zero(t2);
    for j in 64 * b..sel(m + 1 < 64 * b + 64, m + 1, 64 * b + 64) {
      let w0 : u32 := iv[y - j] & 4194303;
      let w1 : u32 := iv[y - j] >> 22;
      let o : u64 := 16 * j;
      for k in 0..16 {
        let x0 : u32 := a0[o + k];
        let x1 : u32 := a1[o + k];
        t0[k] := t0[k] + x0 * w0;
        t1[k] := t1[k] + x0 * w1 + x1 * w0;
        t2[k] := t2[k] + x1 * w1;
      }
    }
    for k in 0..16 { r[k] := j_add(r[k], j_redc(t0[k], t1[k], t2[k]), P); }
  }
}
/-- Row i of h is the product at point 0 (i = 0) or i + 1 of the polynomials through the m + 1 rows from ox and from oy on. -/
proc j_fold2 (h : mut sec u64[40960]) (sx : sec u8[]) (ox oy m : pub u64) {
  local a0 : sec u32[40960];
  local a1 : sec u32[40960];
  local iv : pub u64[5120];
  local x : pub u64[5120];
  local d : pub u64[2560];
  local r : sec u64[16];
  for k in 0..2 * m + 1 { x[k] := k; }
  j_deni(d[0 :+ m + 1], iv[0 :+ m + 1]);
  j_copy(iv, x);
  j_binv(iv[1 :+ 2 * m], x[0 :+ 2 * m], P);
  for j in 0..m + 1 {
    j_ld(r[0 :+ 8], sx[ox + 64 * j :+ 64]);
    j_ld(r[8 :+ 8], sx[oy + 64 * j :+ 64]);
    if j != 1 { j_emul(h[8 * (j - (j != 0)) :+ 8], r[0 :+ 8], r[8 :+ 8], P); }
    j_vscale(r, d[j], P);
    for k in 0..16 { a0[16 * j + k] := r[k] & 4194303; a1[16 * j + k] := r[k] >> 22; }
  }
  let n : u64 := j_up(1, P);
  for k in 0..m + 1 { n := j_mul(n, 1 + k, P); }
  for e in 0..m {
    j_far(r, a0, a1, iv, m, m + 1 + e);
    j_vscale(r, n, P);
    j_emul(h[8 * (m + e) :+ 8], r[0 :+ 8], r[8 :+ 8], P);
    n := j_montp(j_mul(n, e + m + 2, P), iv[e + 1]);
  }
}
end Threshold.JCode
