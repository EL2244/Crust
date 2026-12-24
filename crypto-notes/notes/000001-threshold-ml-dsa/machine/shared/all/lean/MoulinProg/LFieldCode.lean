import Prog.Code.Arith
/-! Arithmetic modulo p, where p is P or q. Values are words of 64 bits below p. A product comes out divided by the scale, 2^44 for P
and 1 for q. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

def P : Nat := 16291530649
/-- (t + m P) / 2^22 with m = -t / P mod 2^22. -/
proc j_step (t : u64) : u64 {
  let u : u32 := t & 4194303;
  let v : u64 := u * 1876823;
  let m : u32 := v & 4194303;
  return (t + m * P) >> 22;
}
/-- x mod p, for x < 2p. -/
proc j_csub (x : u64) (p : pub u64) : u64 {
  let c : u64 := x -% p;
  return c +% (p & (0 -% (c >> 63)));
}
/-- (t0 + 2^22 t1 + 2^44 t2) / 2^44 modulo P. -/
proc j_redc (t0 t1 t2 : u64) : u64 {
  let a : u64 := j_step(t0) + t1;
  return j_csub(j_step(a) + t2, P);
}
/-- x mod q. -/
proc j_redq (x : u64) : u64 {
  let a : u64 := (x >> 32) * 4193792 + (x & 4294967295);
  let b : u64 := (a >> 32) * 4193792 + (a & 4294967295);
  return redq(b);
}
proc j_red (t0 t1 t2 : u64) (p : pub u64) : u64 {
  let r : u64 := 0;
  if p == q { r := j_redq(t0 + (t1 << 22) + (t2 << 44)); } else { r := j_redc(t0, t1, t2); }
  return r;
}
/-- a b / 2^44 modulo P, for a < 2^42 and b < P. -/
proc j_montp (a b : u64) : u64 {
  let a0 : u32 := a & 4194303;
  let a1 : u32 := a >> 22;
  let b0 : u32 := b & 4194303;
  let b1 : u32 := b >> 22;
  return j_redc(a0 * b0, a0 * b1 + a1 * b0, a1 * b1);
}
/-- The same for a public b. -/
proc j_montw (a : u64) (b : pub u64) : u64 {
  let a0 : u32 := a & 4194303;
  let a1 : u32 := a >> 22;
  let c : u64 := j_step(a0 * b) + a1 * b;
  return j_csub(j_step(c), P);
}
proc j_mont (a b : u64) (p : pub u64) : u64 {
  let r : u64 := 0;
  if p == q { r := mulq(a, b); } else { r := j_montp(a, b); }
  return r;
}
proc j_add (a b : u64) (p : pub u64) : u64 { return j_csub(a + b, p); }
proc j_sub (a b : u64) (p : pub u64) : u64 { return j_csub(a + p - b, p); }
/-- -a, by a choice that compilers keep. -/
proc j_neg (a : u64) (p : pub u64) : u64 { return sel(a == 0, 0, p - a); }
/-- a times the scale. -/
proc j_up (a : u64) (p : pub u64) : u64 {
  let r : u64 := a;
  if p != q { r := j_montp(a, 8747668128); }
  return r;
}
proc j_mul (a b : u64) (p : pub u64) : u64 { return j_up(j_mont(a, b, p), p); }
/-- x mod P. -/
proc j_redp (x : u64) : u64 {
  let x1 : u32 := (x >> 32) & 65535;
  let x2 : u32 := x >> 48;
  return j_csub(j_step(((x & 4294967295) << 22) + x1 * 5911288936 + x2 * 5924407125), P);
}
proc j_pow (a : u64) (e p : pub u64) : u64 {
  let b : u64 := j_up(a, p);
  let r : u64 := j_up(1, p);
  for i in 0..64 {
    r := j_mont(r, r, p);
    if (e >> (63 - i)) & 1 == 1 { r := j_mont(r, b, p); }
  }
  return j_mont(r, 1, p);
}
proc j_inv (a : u64) (p : pub u64) : u64 { return j_pow(a, p - 2, p); }
/-- The centred value of x < P, modulo q. -/
proc j_cen (x : u64) : u64 { return j_sub(j_redq(x), (8145765324 -% x) >> 63, q); }

proc j_zero (a : mut u64[]) { for i in 0..len(a) { a[i] := 0; } }
proc j_copy (a : mut u64[]) (b : u64[]) { for i in 0..len(a) { a[i] := b[i]; } }
proc j_widen (a : mut u64[]) (b : u32[]) { for i in 0..len(a) { a[i] := b[i]; } }
proc j_narrow (a : mut u32[]) (b : u64[]) { for i in 0..len(a) { a[i] := b[i]; } }
proc j_vadd (a : mut u64[]) (b : u64[]) (p : pub u64) { for i in 0..len(a) { a[i] := j_add(a[i], b[i], p); } }
proc j_vsub (a : mut u64[]) (b : u64[]) (p : pub u64) { for i in 0..len(a) { a[i] := j_sub(a[i], b[i], p); } }
proc j_vup (a : mut u64[]) (p : pub u64) { for i in 0..len(a) { a[i] := j_up(a[i], p); } }
proc j_vscale (a : mut u64[]) (c : u64) (p : pub u64) { for i in 0..len(a) { a[i] := j_mont(a[i], c, p); } }
proc j_axpy (a : mut u64[]) (b : u64[]) (c : u64) (p : pub u64) { for i in 0..len(a) { a[i] := j_add(a[i], j_mont(b[i], c, p), p); } }
proc j_vmont (a : mut u64[]) (b : u64[]) (p : pub u64) { for i in 0..len(a) { a[i] := j_mont(a[i], b[i], p); } }
/-- 1 if the arrays are equal. -/
proc j_same (a b : u64[]) : u64 {
  let d : u64 := 0;
  for i in 0..len(a) { d := d | (a[i] ^ b[i]); }
  return d == 0;
}
/-- The sum of w[k] a[o + s k] over k < len(w) <= 128, divided by the scale. -/
proc j_dot1 (w a : u64[]) (o s p : pub u64) : u64 {
  let t0 : u64 := 0;
  let t1 : u64 := 0;
  let t2 : u64 := 0;
  for k in 0..len(w) {
    let x : u64 := a[o + s * k];
    let x0 : u32 := x & 4194303;
    let x1 : u32 := x >> 22;
    let y : u64 := w[k];
    let w0 : u32 := y & 4194303;
    let w1 : u32 := y >> 22;
    t0 := t0 + x0 * w0;
    t1 := t1 + x0 * w1 + x1 * w0;
    t2 := t2 + x1 * w1;
  }
  return j_red(t0, t1, t2, p);
}
/-- The same for any length. -/
proc j_dot (w a : u64[]) (o s p : pub u64) : u64 {
  let r : u64 := 0;
  for b in 0..len(w) >> 7 { r := j_add(r, j_dot1(w[128 * b :+ 128], a, o + 128 * s * b, s, p), p); }
  let e : u64 := len(w) >> 7 << 7;
  return j_add(r, j_dot1(w[e :+ len(w) - e], a, o + s * e, s, p), p);
}
/-- r[t] is the sum of w[k] a[n k + t] over the rows k < len(w), with n = len(r). -/
proc j_comb (r : mut u64[]) (w a : u64[]) (p : pub u64) { for t in 0..len(r) { r[t] := j_dot(w, a, t, len(r), p); } }
/-- w[k] is x^k times the scale. -/
proc j_powers (w : mut u64[]) (x : u64) (p : pub u64) {
  let b : u64 := j_up(x, p);
  let r : u64 := j_up(1, p);
  for k in 0..len(w) { w[k] := r; r := j_mont(r, b, p); }
}
/-- The inverses, times the scale, of values that are not zero; t is room of the same length. -/
proc j_binv (a t : mut u64[]) (p : pub u64) {
  let r : u64 := j_up(1, p);
  for k in 0..len(a) { t[k] := r; r := j_mont(r, a[k], p); }
  r := j_up(j_inv(r, p), p);
  for j in 0..len(a) {
    let k : u64 := len(a) - 1 - j;
    let x : u64 := a[k];
    a[k] := j_mont(r, t[k], p);
    r := j_mont(r, x, p);
  }
}
end Threshold.JCode
