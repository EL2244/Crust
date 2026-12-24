import MoulinProg.LFieldCode
/-! Transforms modulo P on rows of c lanes: entry (j, t) stands at c j + t. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- Entries 2k and 2k + 1 are w^k times 2^22 and 2^43. -/
proc j_roots (t : mut pub u64[]) (w : pub u64) {
  let b : u64 := j_up(w, P);
  let r : u64 := 1;
  for k in 0..len(t) >> 1 {
    t[2 * k] := j_montp(r, 3424937442);
    t[2 * k + 1] := j_montp(r, 4373834064);
    r := j_montp(r, b);
  }
}
/-- v < 2^42 times the root with the entries w0 and w1; the result is below 3P. -/
proc j_tw (v : u64) (w0 w1 : pub u64) : u64 {
  let v0 : u32 := v & 2097151;
  let v1 : u32 := v >> 21;
  return j_step(v0 * w0 + v1 * w1);
}
/-- A layer of radix 2: transforms of h points become transforms of 2h points. n = 2 h m. -/
proc j_lay2 (y : mut u64[]) (x : u64[]) (t : pub u64[]) (h m c : pub u64) {
  let d : u64 := c * (h * m);
  for k in 0..h {
    let w0 : u64 := t[2 * (m * k)];
    let w1 : u64 := t[2 * (m * k) + 1];
    for j in 0..m {
      let i : u64 := c * (h * j + k);
      let o : u64 := c * (2 * h * j + k);
      let e : u64 := o + c * h;
      for z in 0..c {
        let r : u64 := j_tw(x[i + d + z], w0, w1);
        let u : u64 := x[i + z];
        y[o + z] := u + r;
        y[e + z] := u + 48874591947 - r;
      }
    }
  }
}
/-- A layer of radix 3. n = 3 h m. -/
proc j_lay3 (y : mut u64[]) (x : u64[]) (t : pub u64[]) (h m c : pub u64) {
  let d : u64 := c * (h * m);
  let s0 : u64 := t[2 * (h * m)];
  let s1 : u64 := t[2 * (h * m) + 1];
  for k in 0..h {
    let w0 : u64 := t[2 * (m * k)];
    let w1 : u64 := t[2 * (m * k) + 1];
    let v0 : u64 := t[4 * (m * k)];
    let v1 : u64 := t[4 * (m * k) + 1];
    for j in 0..m {
      let i : u64 := c * (h * j + k);
      let o : u64 := c * (3 * h * j + k);
      let e : u64 := o + c * h;
      let g : u64 := e + c * h;
      for z in 0..c {
        let u : u64 := x[i + z];
        let a : u64 := j_tw(x[i + d + z], w0, w1);
        let b : u64 := j_tw(x[i + 2 * d + z], v0, v1);
        let r : u64 := j_tw(a + 48874591947 - b, s0, s1);
        y[o + z] := u + a + b;
        y[e + z] := u + 48874591947 - b + r;
        y[g + z] := u + 97749183894 - a - r;
      }
    }
  }
}
/-- The transform of n rows of a, n = 972 or 648, with the roots t of w: row k of y is the sum of w^(jk) times row j. Values come out
below 2^42, not reduced. a is used as room. -/
proc j_dft (y a : mut u64[]) (t : pub u64[]) (n c : pub u64) {
  let h : u64 := 8;
  j_lay2(y, a, t, 1, n >> 1, c);
  j_lay2(a, y, t, 2, n >> 2, c);
  if n == 648 { j_lay2(y, a, t, 4, 81, c); } else { j_lay3(y, a, t, 4, 81, c); h := 12; }
  j_lay3(a, y, t, h, 27, c);
  j_lay3(y, a, t, 3 * h, 9, c);
  j_lay3(a, y, t, 9 * h, 3, c);
  j_lay3(y, a, t, 27 * h, 1, c);
}
proc j_norm (a : mut u64[]) { for i in 0..len(a) { a[i] := j_redp(a[i]); } }
/-- Row k of a is row -k of y times u[k], divided by 2^44 and reduced. -/
proc j_turn (a : mut u64[]) (y : u64[]) (u : pub u64[]) (c : pub u64) {
  for k in 0..len(u) {
    let w : u64 := u[k];
    let o : u64 := c * sel(k == 0, 0, len(u) - k);
    for z in 0..c { a[c * k + z] := j_montw(y[o + z], w); }
  }
}
/-- The tables for j_odd: t has the roots of eps^2, and u[k] is eps^k / 972 times 2^44. -/
proc j_oddtab (t : mut pub u64[1944]) (u : mut pub u64[972]) {
  j_roots(t, 7225472427);
  j_powers(u, 16190263251, P);
  j_vscale(u, 4757332971, P);
}
/-- From the values a at eps^(2j) to the values y at eps^(2j + 1), not reduced, for polynomials of degree below 972. a is used as room. -/
proc j_oddl (y a : mut u64[]) (t : pub u64[1944]) (u : pub u64[972]) (c : pub u64) {
  j_dft(y, a, t, 972, c);
  j_turn(a, y, u, c);
  j_dft(y, a, t, 972, c);
}
/-- The same, reduced. -/
proc j_odd (y a : mut u64[]) (t : pub u64[1944]) (u : pub u64[972]) (c : pub u64) { j_oddl(y, a, t, u, c); j_norm(y); }
/-- The roots of om. -/
proc j_slottab (t : mut pub u64[1296]) { j_roots(t, 14924693152); }
/-- Row k of y holds the values at om^k of the c polynomials whose coefficients are the first 256 rows of a. -/
proc j_slots (y a : mut u64[]) (t : pub u64[1296]) (c : pub u64) {
  j_zero(a[256 * c :+ 392 * c]);
  j_dft(y, a, t, 648, c);
  j_norm(y);
}
/-- The same for one polynomial x, which stays. -/
proc j_slot1 (y : mut u64[648]) (x : u64[256]) (t : pub u64[1296]) {
  local a : u64[648];
  j_copy(a[0 :+ 256], x);
  j_slots(y, a, t, 1);
}
/-- r[m] = L(m) - L(m + 392), where L has the values a. -/
proc j_unslots (r : mut u64[256]) (a : mut u64[648]) (t : pub u64[1296]) {
  local y : u64[648];
  j_dft(y, a, t, 648, 1);
  j_norm(y);
  for m in 0..256 { r[m] := j_montp(j_sub(y[sel(m == 0, 0, 648 - m)], y[256 - m], P), 15281764781); }
}
/-- Sylvester's matrix of order 256 on rows of c lanes. -/
proc j_had (a : mut u64[]) (c : pub u64) {
  for s in 0..8 {
    let h : u64 := c << s;
    for b in 0..128 >> s {
      for j in 0..h {
        let u : u64 := a[2 * h * b + j];
        let v : u64 := a[2 * h * b + j + h];
        a[2 * h * b + j] := j_add(u, v, P);
        a[2 * h * b + j + h] := j_sub(u, v, P);
      }
    }
  }
}
/-! Bit y of entry x is set if entry (x, y) of the core is -1: 28 rows of part 1, then the row of part 2. -/
def j_coreT : Table := ⟨"j_coreT", .u32, #[
  2, 178956971, 51376328, 161831534, 205505312, 110455226, 16714892, 173385446, 66859568, 156670874,
  267438272, 89812586, 264446732, 90814886, 252480572, 94824086, 204615932, 110860886, 13157372, 175008086,
  52629488, 163161434, 210517952, 115774826, 36765452, 194663846, 147061808, 241784474, 0]⟩

/-- Sylvester's matrix of order 2^g on each of n groups of 2^g rows of c lanes. -/
proc j_hadg (a : mut u64[]) (g n c : pub u64) {
  for s in 0..g {
    let h : u64 := c << s;
    for b in 0..(n << g) >> (s + 1) {
      for j in 0..h {
        let u : u64 := a[2 * h * b + j];
        let v : u64 := a[2 * h * b + j + h];
        a[2 * h * b + j] := j_add(u, v, P);
        a[2 * h * b + j + h] := j_sub(u, v, P);
      }
    }
  }
}
/-- The n rows of the core from row o of the table on, on rows of c lanes. -/
proc j_core (r : mut u64[]) (a : u64[]) (o n c : pub u64) {
  j_zero(r);
  for x in 0..n {
    for y in 0..n {
      if (j_coreT[o + x] >> y) & 1 == 1 { for t in 0..c { r[c * x + t] := r[c * x + t] + P - a[c * y + t]; } }
      else { for t in 0..c { r[c * x + t] := r[c * x + t] + a[c * y + t]; } }
    }
  }
  j_norm(r);
}
/-- The mixing of the 224 units of part 1 (part = 0) or the 256 units of part 2, on rows of c lanes. a is used as room. -/
proc j_mixu (r a : mut u64[]) (part c : pub u64) {
  if part == 0 { j_hadg(a, 3, 28, c); j_core(r, a, 0, 28, 8 * c); }
  else { j_hadg(a, 8, 1, c); j_core(r, a, 28, 1, 256 * c); }
}
end Threshold.JCode
