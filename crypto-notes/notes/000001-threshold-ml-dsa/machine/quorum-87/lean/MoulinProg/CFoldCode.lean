import MoulinProg.LExtCode
import MoulinProg.LFftCode
import MoulinProg.LPolyCode
/-! The folds of the check on a row of products, by columns. A row is described by q: 0 the form of the head (1 squares, 2 roots), 1 its length,
2, 3, 4 the places of sources, roots and inverse roots, 5, 6 those of the logged factors, 7 the number of products, 8 the number of
relations before the row, 9 the length of the tail, 11 the number of columns (the last one holds the tail, if any), 12 the number of segments,
13, 14 the products and relations so far, and from 16, 48 on the relations of a segment and the products of each. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- Places 2 k and 2 k + 1 hold w[k] and 2^17 w[k]. -/
proc j_two (g : mut pub u64[24]) (w : pub u64[12]) {
  for k in 0..12 { g[2 * k] := w[k]; g[2 * k + 1] := j_montp(w[k], 7234573954); }
}
/-- r grows by v times the element of g; each word grows by less than 2^52. -/
proc j_grow (r : mut u64[12]) (v : u64) (g : pub u64[24]) {
  let v0 : u32 := v & 131071;
  let v1 : u32 := v >> 17;
  unroll k in 0..12 { r[k] := r[k] + v0 * g[2 * k] + v1 * g[2 * k + 1]; }
}
/-- t / 2^44 modulo P. -/
proc j_down (t : u64) : u64 { return j_redc(t & 4194303, t >> 22, 0); }
/-- Appends n relations of k products each. -/
proc j_cseg (q : mut pub u64[128]) (n k : pub u64) {
  let s : u64 := q[12];
  q[16 + s] := n;
  q[48 + s] := k;
  q[12] := s + 1;
  q[13] := q[13] + n * k;
  q[14] := q[14] + n;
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
/-- Column e: its first product, the step to the next one, their number, and the relations of the row before it. -/
proc j_cfind (o : mut pub u64[4]) (q : pub u64[128]) (e : pub u64) {
  let r : u64 := e;
  let p : u64 := 0;
  let b : u64 := 0;
  let d : u64 := q[11] <= e + (q[9] != 0);
  j_zero(o);
  for s in 0..q[12] {
    if d == 0 {
      let n : u64 := q[16 + s];
      let k : u64 := q[48 + s];
      let w : u64 := (n + 971) / 972 * k;
      if r < w {
        let a : u64 := 972 * (r / k);
        o[0] := p + k * a + r % k;
        o[1] := k;
        o[2] := sel(n - a < 972, n - a, 972);
        o[3] := b + a;
        d := 1;
      } else { r := r - w; p := p + n * k; b := b + n; }
    }
  }
}
/-- The same, and the scaled weight w follows o[3]; big is the scaled gam^972. -/
proc j_col (o : mut pub u64[4]) (w : mut pub u64[12]) (big gam : pub u64[12]) (q : pub u64[128]) (e : pub u64) {
  let i : u64 := o[3];
  j_cfind(o, q, e);
  if o[3] == i + 972 { j_eby(w, big, P); } else if o[3] != i { j_epow(w, gam, q[8] + o[3] + 1, P); }
}
/-- Lane c of x and y is the column o. -/
proc j_lane (x y : mut u64[7776]) (sx : u8[]) (q : pub u64[128]) (o : pub u64[4]) (c : pub u64) {
  local v : u64[2];
  for j in 0..972 {
    j_pair(v, sx, q, sel(j < o[2], o[0] + o[1] * j, q[7]));
    x[8 * j + c] := v[0];
    y[8 * j + c] := v[1];
  }
}
/-- r grows by the products of the lanes of x and y, with the scaled weights g; the same for all rows. -/
proc j_row8 (r : mut u64[12]) (x y : u64[8]) (g : pub u64[192]) { for c in 0..8 { j_grow(r, j_montp(x[c], y[c]), g[24 * c :+ 24]); } }
proc j_crows (h : mut u64[11664]) (x y : u64[7776]) (g : pub u64[192]) {
  for j in 0..972 { j_row8(h[12 * j :+ 12], x[8 * j :+ 8], y[8 * j :+ 8], g); }
}
proc j_erows (h : mut u64[11664]) (x y : u64[11664]) { for j in 0..972 { j_emul(h[12 * j :+ 12], x[12 * j :+ 12], y[12 * j :+ 12], P); } }
/-- The products of the tail, whose pair r stands in piece r: rows below M1 at the even points, the others at the odd points. -/
proc j_ctail (h : mut sec u64[23328]) (tl : sec u64[6240]) (rt : pub u64[1944]) (tw : pub u64[972]) (n : pub u64) {
  local x : sec u64[11664];
  local y : sec u64[11664];
  local u : sec u64[11664];
  local v : sec u64[11664];
  for r in 0..n { j_copy(x[12 * r :+ 12], tl[24 * r :+ 12]); j_copy(y[12 * r :+ 12], tl[24 * r + 12 :+ 12]); }
  j_erows(h[0 :+ 11664], x, y);
  j_odd(u, x, rt, tw, 12);
  j_odd(v, y, rt, tw, 12);
  j_erows(h[11664 :+ 11664], u, v);
}
/-- Eight columns from 8 b on enter h. -/
proc j_eight (h : mut sec u64[23328]) (o : mut pub u64[4]) (w : mut pub u64[12]) (x y u v : mut sec u64[7776]) (sx : sec u8[])
    (rt : pub u64[1944]) (tw : pub u64[972]) (big gam : pub u64[12]) (q : pub u64[128]) (b : pub u64) {
  local g : pub u64[192];
  for c in 0..8 { j_col(o, w, big, gam, q, 8 * b + c); j_two(g[24 * c :+ 24], w); j_lane(x, y, sx, q, o, c); }
  j_crows(h[0 :+ 11664], x, y, g);
  j_oddl(u, x, rt, tw, 8);
  j_odd(v, y, rt, tw, 8);
  j_crows(h[11664 :+ 11664], u, v, g);
}
/-- Row j of h is the inner product at point j of the first fold. Words are reduced after each 2,048 columns, below 2^63 + P. -/
proc j_fold1 (h : mut sec u64[159744]) (sx : sec u8[]) (tl : sec u64[6240]) (gam : pub u64[12]) (q : pub u64[128]) {
  local rt : pub u64[1944];
  local tw : pub u64[972];
  local w : pub u64[12];
  local big : pub u64[12];
  local o : pub u64[4];
  local x : sec u64[7776];
  local y : sec u64[7776];
  local u : sec u64[7776];
  local v : sec u64[7776];
  j_oddtab(rt, tw);
  j_epow(big, gam, 972, P);
  j_epow(w, gam, q[8] + 1, P);
  j_ctail(h[0 :+ 23328], tl, rt, tw, q[9]);
  for b in 0..(q[11] + 7) >> 3 {
    j_eight(h[0 :+ 23328], o, w, x, y, u, v, sx, rt, tw, big, gam, q, b);
    if b & 255 == 255 { j_norm(h[0 :+ 23328]); }
  }
  j_norm(h[0 :+ 23328]);
}
/-- The points of the first fold. -/
proc j_pts (x : mut pub u64[13312]) {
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
/-- The scaled weights at y of the points x = 0, 1, ..., len(l) / 12 of them. -/
proc j_lagi (l : mut pub u64[]) (x : pub u64[13312]) (y : pub u64[12]) {
  local d : pub u64[13312];
  local t : pub u64[13312];
  let n : u64 := len(l) / 12;
  j_deni(d[0 :+ n], t[0 :+ n]);
  j_numse(l, d[0 :+ n], x[0 :+ n], y);
}
/-- The same for the points x of the first fold: the roots of order 972 (full = 0), or all of order 1944 but the last (full = 1). -/
proc j_lagr (l : mut pub u64[]) (x : pub u64[13312]) (y : pub u64[12]) (full : pub u64) {
  local d : pub u64[1944];
  let n : u64 := len(l) / 12;
  let c : u64 := sel(full == 1, 11670040294, 7048549939);
  for k in 0..n {
    let v : u64 := x[k];
    if full == 1 { v := j_mul(v, j_sub(v, x[n], P), P); }
    d[k] := j_montp(v, c);
  }
  j_numse(l, d[0 :+ n], x[0 :+ n], y);
}
/-- The factors of column o, summed with the scaled weights of t; at most 972 terms below 2^52. -/
proc j_cdot (a b : mut sec u64[12]) (sx : sec u8[]) (t : pub u64[23328]) (q : pub u64[128]) (o : pub u64[4]) {
  local v : sec u64[2];
  j_zero(a);
  j_zero(b);
  for j in 0..o[2] {
    j_pair(v, sx, q, o[0] + o[1] * j);
    j_grow(a, v[0], t[24 * j :+ 24]);
    j_grow(b, v[1], t[24 * j :+ 24]);
  }
  for k in 0..12 { a[k] := j_down(a[k]); b[k] := j_down(b[k]); }
}
/-- a grows by the left (s = 0) or right (s = 12) factors of the n pairs of the tail, with the scaled weights l. -/
proc j_tdot (a : mut sec u64[12]) (tl : sec u64[6240]) (l : pub u64[11664]) (n s : pub u64) {
  local e : sec u64[12];
  for r in 0..n { j_emont(e, tl[24 * r + s :+ 12], l[12 * r :+ 12], P); j_vadd(a, e, P); }
}
/-- The two vectors after the first fold, written to the rows from ox and oy on; l holds the scaled weights of the pieces. -/
proc j_eval1 (sx : mut sec u8[]) (tl : sec u64[6240]) (l : pub u64[11664]) (gam : pub u64[12]) (q : pub u64[128]) (ox oy : pub u64) {
  local t : pub u64[23328];
  local w : pub u64[12];
  local big : pub u64[12];
  local o : pub u64[4];
  local xs : sec u64[79872];
  local ys : sec u64[79872];
  j_epow(big, gam, 972, P);
  j_epow(w, gam, q[8] + 1, P);
  for j in 0..972 { j_two(t[24 * j :+ 24], l[12 * j :+ 12]); }
  for p in 0..q[11] {
    j_col(o, w, big, gam, q, p);
    j_cdot(xs[12 * p :+ 12], ys[12 * p :+ 12], sx, t, q, o);
    j_eby(xs[12 * p :+ 12], w, P);
    if p + 1 == q[11] { j_tdot(xs[12 * p :+ 12], tl, l, q[9], 0); j_tdot(ys[12 * p :+ 12], tl, l, q[9], 12); }
  }
  j_st(sx[ox :+ 96 * q[11]], xs[0 :+ 12 * q[11]]);
  j_st(sx[oy :+ 96 * q[11]], ys[0 :+ 12 * q[11]]);
}
/-- r is the sum of the rows from o on, with the scaled weights l. -/
proc j_edot (r : mut sec u64[12]) (sx : sec u8[]) (l : pub u64[]) (o : pub u64) {
  local e : sec u64[12];
  j_zero(r);
  for j in 0..len(l) / 12 {
    j_ld(e, sx[o + 96 * j :+ 96]);
    j_eby(e, l[12 * j :+ 12], P);
    j_vadd(r, e, P);
  }
}
/-- t grows by a0 w0 + a1 w1. -/
proc j_grow2 (t : mut u64[24]) (a0 a1 : u32[24]) (w0 w1 : pub u64) { unroll k in 0..24 { t[k] := t[k] + a0[k] * w0 + a1[k] * w1; } }
/-- The sum over j <= m of row j of a (limbs of 17 bits) divided by y - j; iv holds the scaled inverses, iw the same times 2^17. -/
proc j_far (r : mut sec u64[24]) (a0 a1 : sec u32[159744]) (iv iw : pub u64[13312]) (m y : pub u64) {
  local t : sec u64[24];
  j_zero(r);
  for b in 0..(m + 2048) >> 11 {
    j_zero(t);
    for j in 2048 * b..sel(m + 1 < 2048 * b + 2048, m + 1, 2048 * b + 2048) {
      j_grow2(t, a0[24 * j :+ 24], a1[24 * j :+ 24], iv[y - j], iw[y - j]);
    }
    for k in 0..24 { r[k] := j_add(r[k], j_down(t[k]), P); }
  }
}
/-- Row i of h is the product at point 0 (i = 0) or i + 1 of the polynomials through the m + 1 rows from ox and from oy on. The rows after
number c are zero. -/
proc j_fold2 (h : mut sec u64[159744]) (sx : sec u8[]) (ox oy m c : pub u64) {
  local a0 : sec u32[159744];
  local a1 : sec u32[159744];
  local iv : pub u64[13312];
  local x : pub u64[13312];
  local d : pub u64[6656];
  local r : sec u64[24];
  for k in 0..2 * m + 1 { x[k] := k; }
  j_deni(d[0 :+ m + 1], iv[0 :+ m + 1]);
  j_copy(iv, x);
  j_binv(iv[1 :+ 2 * m], x[0 :+ 2 * m], P);
  for k in 0..2 * m + 1 { x[k] := j_montp(iv[k], 7234573954); }
  for j in 0..m + 1 {
    j_ld(r[0 :+ 12], sx[ox + 96 * j :+ 96]);
    j_ld(r[12 :+ 12], sx[oy + 96 * j :+ 96]);
    if j != 1 { j_emul(h[12 * (j - (j != 0)) :+ 12], r[0 :+ 12], r[12 :+ 12], P); }
    j_vscale(r, d[j], P);
    for k in 0..24 { a0[24 * j + k] := r[k] & 131071; a1[24 * j + k] := r[k] >> 17; }
  }
  let n : u64 := j_up(1, P);
  for k in 0..m + 1 { n := j_mul(n, 1 + k, P); }
  for e in 0..m {
    j_far(r, a0, a1, iv, x, c, m + 1 + e);
    j_vscale(r, n, P);
    j_emul(h[12 * (m + e) :+ 12], r[0 :+ 12], r[12 :+ 12], P);
    n := j_montp(j_mul(n, e + m + 2, P), iv[e + 1]);
  }
}
end Threshold.JCode
