import MoulinProg.LPolyCode
/-! Unique decoding of rows of values. All data are public. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- A column of the rows a that lies on no polynomial of degree g over the points x, or n. -/
proc r_miss (a x : pub u64[]) (g n p : pub u64) : u64 {
  local d : pub u64[128];
  local w : pub u64[128];
  let r : u64 := n;
  if g + 1 < len(x) { j_dens(d[0 :+ g + 1], w[0 :+ g + 1], x[0 :+ g + 1], p); }
  for k in g + 1..len(x) {
    if r == n {
      j_nums(w[0 :+ g + 1], d[0 :+ g + 1], x[0 :+ g + 1], x[k], p);
      for t in 0..n { if j_dot1(w[0 :+ g + 1], a, t, n, p) != a[n * k + t] { r := t; } }
    }
  }
  return r;
}
/-- b becomes a[k] b - b[k] a, and a[i] is multiplied by x[i] - x[k]; x holds the points times the scale. -/
proc r_step (a b : mut pub u64[]) (x : pub u64[]) (k p : pub u64) {
  let u : u64 := j_up(a[k], p);
  let v : u64 := j_up(b[k], p);
  let y : u64 := x[k];
  for i in 0..len(a) {
    b[i] := j_sub(j_mont(b[i], u, p), j_mont(a[i], v, p), p);
    a[i] := j_mont(a[i], j_sub(x[i], y, p), p);
  }
}
/-- Welch and Berlekamp on column t: w is 0 exactly at the rows off the polynomial of degree d that is near. Each of two pairs (N, W) is
kept as N - y W and W at the points. -/
proc r_wb (w : mut pub u64[]) (a x : pub u64[]) (t n d p : pub u64) {
  local u : pub u64[256];
  local v : pub u64[256];
  local y : pub u64[256];
  let m : u64 := len(x);
  let e : u64 := 0;
  let f : u64 := d;
  for i in 0..m { u[i] := 1; v[i] := j_sub(0, a[n * i + t], p); y[i] := j_up(x[i], p); }
  for i in m..2 * m { v[i] := 1; y[i] := y[i - m]; }
  for k in 0..m {
    if u[k] == 0 || (v[k] != 0 && f < e) { r_step(v[0 :+ 2 * m], u[0 :+ 2 * m], y[0 :+ 2 * m], k, p); f := f + 1; }
    else { r_step(u[0 :+ 2 * m], v[0 :+ 2 * m], y[0 :+ 2 * m], k, p); e := e + 1; }
  }
  if f < e { j_copy(w, v[m :+ m]); } else { j_copy(w, u[m :+ m]); }
}
/-- The rows and points at which w is not 0 move to the front. The result is their number. -/
proc r_keep (a x : mut pub u64[]) (w : pub u64[]) (n : pub u64) : u64 {
  let c : u64 := 0;
  for k in 0..len(w) {
    if w[k] != 0 {
      x[c] := x[k];
      for t in 0..n { a[n * c + t] := a[n * k + t]; }
      c := c + 1;
    }
  }
  return c;
}
/-- The rows of n values at the points x that lie on the family of degree d move to the front. The result is their number, or 0 if they
are fewer than need or not more than (len(x) + d) / 2. -/
proc r_sift (a x : mut pub u64[]) (d need n p : pub u64) : u64 {
  local w : pub u64[128];
  let m : u64 := len(x);
  let r : u64 := 0;
  for i in 0..len(x) {
    if r == 0 && len(x) + d < 2 * m && need <= m {
      let t : u64 := r_miss(a[0 :+ m * n], x[0 :+ m], d, n, p);
      if t == n { r := m; }
      else {
        r_wb(w[0 :+ m], a[0 :+ m * n], x[0 :+ m], t, n, d, p);
        let c : u64 := r_keep(a[0 :+ m * n], x[0 :+ m], w[0 :+ m], n);
        m := sel(c == m, 0, c);
      }
    }
  }
  return r;
}
/-- The len(r) values at y of the family through the first d + 1 rows. -/
proc r_at (r : mut pub u64[]) (a x : pub u64[]) (d y p : pub u64) {
  local w : pub u64[128];
  j_lag(w[0 :+ d + 1], x[0 :+ d + 1], y, p);
  j_comb(r, w[0 :+ d + 1], a[0 :+ (d + 1) * len(r)], p);
}
/-- The same at all points y: row k of r holds the n values at y[k]. -/
proc r_all (r : mut pub u64[]) (a x y : pub u64[]) (d n p : pub u64) {
  local e : pub u64[128];
  local w : pub u64[128];
  j_dens(e[0 :+ d + 1], w[0 :+ d + 1], x[0 :+ d + 1], p);
  for k in 0..len(y) {
    j_nums(w[0 :+ d + 1], e[0 :+ d + 1], x[0 :+ d + 1], y[k], p);
    j_comb(r[n * k :+ n], w[0 :+ d + 1], a[0 :+ (d + 1) * n], p);
  }
}
/-- 1 if y stands in x. -/
proc r_in (x : pub u64[]) (y : pub u64) : u64 {
  let r : u64 := 0;
  for k in 0..len(x) { if x[k] == y { r := 1; } }
  return r;
}
end Threshold.JCode
