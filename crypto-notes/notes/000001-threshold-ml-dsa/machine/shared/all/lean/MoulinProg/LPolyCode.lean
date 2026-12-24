import MoulinProg.LBytesCode
/-! Points, Lagrange weights, Fit, coefficients and symbols. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The points of the places from number o on. -/
proc j_points (x : mut pub u64[]) (hd : pub u8[608]) (o : pub u64) { for k in 0..len(x) { x[k] := (hd[16 + o + k] & 127) + 1; } }
/-- d[k] is the inverse of the product of x[k] - x[j] over j other than k, times the scale; t is room. -/
proc j_dens (d t : mut pub u64[]) (x : pub u64[]) (p : pub u64) {
  for k in 0..len(x) { t[k] := j_up(x[k], p); d[k] := 1; }
  for j in 0..len(x) {
    let y : u64 := t[j];
    for k in 0..j { d[k] := j_mont(d[k], j_sub(t[k], y, p), p); }
    for k in j + 1..len(x) { d[k] := j_mont(d[k], j_sub(t[k], y, p), p); }
  }
  j_binv(d, t, p);
}
/-- w[k] is the weight of x[k] at y, times the scale. -/
proc j_nums (w : mut pub u64[]) (d x : pub u64[]) (y p : pub u64) {
  let r : u64 := j_up(1, p);
  for k in 0..len(x) { w[k] := j_mont(d[k], r, p); r := j_mul(r, j_sub(y, x[k], p), p); }
  r := j_up(1, p);
  for j in 0..len(x) {
    let k : u64 := len(x) - 1 - j;
    w[k] := j_mont(w[k], r, p);
    r := j_mul(r, j_sub(y, x[k], p), p);
  }
}
/-- The same for at most 256 points, in one call. -/
proc j_lag (w : mut pub u64[]) (x : pub u64[]) (y p : pub u64) {
  local d : pub u64[256];
  local t : pub u64[256];
  j_dens(d[0 :+ len(x)], t[0 :+ len(x)], x, p);
  j_nums(w, d[0 :+ len(x)], x, y, p);
}
/-- The weight at 0, times the scale, of the own place among the first n places, or 0. -/
proc j_wt (hd : pub u8[608]) (n p : pub u64) : u64 {
  local x : pub u64[256];
  local w : pub u64[256];
  let r : u64 := 0;
  if hd[10] < n {
    j_points(x[0 :+ n], hd, 0);
    j_lag(w[0 :+ n], x[0 :+ n], 0, p);
    r := w[hd[10]];
  }
  return r;
}
/-- 1 if each of the n columns of the rows a lies on a polynomial of degree at most g over the points x. -/
proc j_fit (a : u64[]) (x : pub u64[]) (g n p : pub u64) : u64 {
  local d : pub u64[128];
  local w : pub u64[128];
  let e : u64 := 0;
  j_dens(d[0 :+ g + 1], w[0 :+ g + 1], x[0 :+ g + 1], p);
  for k in g + 1..len(x) {
    j_nums(w[0 :+ g + 1], d[0 :+ g + 1], x[0 :+ g + 1], x[k], p);
    for t in 0..n { e := e | (j_dot1(w[0 :+ g + 1], a, t, n, p) ^ a[n * k + t]); }
  }
  return e == 0;
}
/-- Row k holds the values lo to lo + n - 1 of the entry of place number o + k, k < m, which starts ix[base + place] + skip, with skip
s1 for k < c and s2 else. If own is 1, the row of the own place is taken from v from lo on. -/
proc j_rows (a : mut u64[]) (v : u64[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (base o m lo n c s1 s2 own p : pub u64) {
  for k in 0..m {
    let j : u64 := hd[16 + o + k];
    if own == 1 && j == hd[2] { j_copy(a[n * k :+ n], v[lo :+ n]); }
    else { j_unpack(a[n * k :+ n], inp[ix[base + j] + sel(k < c, s1, s2) + j_bytes(lo, p) :+ j_bytes(n, p)], p); }
  }
}
/-- Fit at degree g on the values lo to lo + len(r) - 1 of these entries, and in r the values at y. lo is even. -/
proc j_fits (r : mut u64[]) (v : u64[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (base o m lo c s1 s2 own g y p : pub u64) : u64 {
  local a : u64[8192];
  local x : pub u64[128];
  local w : pub u64[128];
  let ok : u64 := 1;
  j_points(x[0 :+ m], hd, o);
  j_lag(w[0 :+ g + 1], x[0 :+ g + 1], y, p);
  for b in 0..(len(r) + 63) >> 6 {
    let n : u64 := sel(len(r) - 64 * b < 64, len(r) - 64 * b, 64);
    j_rows(a[0 :+ m * n], v, inp, ix, hd, base, o, m, lo + 64 * b, n, c, s1, s2, own, p);
    ok := ok & j_fit(a[0 :+ m * n], x[0 :+ m], g, n, p);
    j_comb(r[64 * b :+ n], w[0 :+ g + 1], a[0 :+ m * n], p);
  }
  return ok;
}
/-- c[n r + k] is coefficient r of the Lagrange polynomial of x[k], times the scale; n = len(x) <= 64. -/
proc j_coefs (c : mut pub u64[]) (x : pub u64[]) (p : pub u64) {
  local d : pub u64[64];
  local t : pub u64[65];
  let n : u64 := len(x);
  j_dens(d[0 :+ n], t[0 :+ n], x, p);
  j_zero(t);
  t[0] := 1;
  for j in 0..n {
    for u in 0..j + 1 { t[j + 1 - u] := j_sub(t[j - u], j_mul(x[j], t[j + 1 - u], p), p); }
    t[0] := j_sub(0, j_mul(x[j], t[0], p), p);
  }
  for k in 0..n {
    let s : u64 := 0;
    for u in 0..n {
      s := j_add(t[n - u], j_mul(x[k], s, p), p);
      c[n * (n - 1 - u) + k] := j_mul(s, d[k], p);
    }
  }
}
/-- The values of a long opening: the coefficients of the polynomials of degree g through the symbols that open the entries. -/
proc j_long (r : mut pub u64[]) (inp : pub u8[]) (ix : pub u64[1288]) (hd : pub u8[608]) (o g p : pub u64) {
  local a : pub u64[4096];
  local c : pub u64[4096];
  local x : pub u64[64];
  let m : u64 := (len(r) + g) / (g + 1);
  j_points(x[0 :+ g + 1], hd, o);
  j_coefs(c[0 :+ (g + 1) * (g + 1)], x[0 :+ g + 1], p);
  for b in 0..(m + 63) >> 6 {
    let n : u64 := sel(m - 64 * b < 64, m - 64 * b, 64);
    j_rows(a[0 :+ (g + 1) * n], x, inp, ix, hd, 8, o, g + 1, 64 * b, n, 0, 0, 0, 0, p);
    for t in 0..n {
      for u in 0..g + 1 {
        let z : u64 := (g + 1) * (64 * b + t) + u;
        if z < len(r) { r[z] := j_dot1(c[(g + 1) * u :+ g + 1], a, t, n, p); }
      }
    }
  }
}
/-- The symbols of v at the point y. -/
proc j_sym (r : mut u64[]) (v : u64[]) (g y p : pub u64) {
  local w : pub u64[64];
  j_powers(w, y, p);
  for t in 0..len(r) {
    let o : u64 := (g + 1) * t;
    r[t] := j_dot1(w[0 :+ sel(len(v) - o < g + 1, len(v) - o, g + 1)], v, o, 1, p);
  }
}
end Threshold.JCode
