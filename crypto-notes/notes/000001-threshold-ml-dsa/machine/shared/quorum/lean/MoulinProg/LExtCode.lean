import MoulinProg.LBytesCode
/-! Extensions of degree d = len <= 32 with Z^d = 17 (P) or 5 (q). An element is its d coefficients. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The limbs of 22 bits of a, times c <= 17. -/
proc j_split (lo hi : mut u32[]) (a : u64[]) (c : pub u32) {
  for i in 0..len(a) {
    let u0 : u32 := a[i] & 4194303;
    let u1 : u32 := a[i] >> 22;
    lo[i] := u0 * c;
    hi[i] := u1 * c;
  }
}
/-- The sum of w[k] x[k], both in limbs, divided by the scale. -/
proc j_dotl (w0 w1 x0 x1 : u32[]) (p : pub u64) : u64 {
  let t0 : u64 := 0;
  let t1 : u64 := 0;
  let t2 : u64 := 0;
  for k in 0..len(w0) {
    t0 := t0 + x0[k] * w0[k];
    t1 := t1 + x0[k] * w1[k] + x1[k] * w0[k];
    t2 := t2 + x1[k] * w1[k];
  }
  return j_red(t0, t1, t2, p);
}
/-- a b, divided by the scale. x holds a backwards, and y holds Z^d b and then b. -/
proc j_emont (r : mut u64[]) (a b : u64[]) (p : pub u64) {
  local x0 : u32[32];
  local x1 : u32[32];
  local y0 : u32[64];
  local y1 : u32[64];
  let d : u64 := len(r);
  for i in 0..d { x0[i] := a[d - 1 - i] & 4194303; x1[i] := a[d - 1 - i] >> 22; }
  j_split(y0[0 :+ d], y1[0 :+ d], b, sel(p == q, 5, 17));
  j_split(y0[d :+ d], y1[d :+ d], b, 1);
  for k in 0..d { r[k] := j_dotl(y0[k + 1 :+ d], y1[k + 1 :+ d], x0[0 :+ d], x1[0 :+ d], p); }
}
/-- a := a b / scale. -/
proc j_eby (a : mut u64[]) (b : u64[]) (p : pub u64) {
  local t : u64[32];
  j_copy(t[0 :+ len(a)], a);
  j_emont(a, t[0 :+ len(a)], b, p);
}
/-- r := a b. -/
proc j_emul (r : mut u64[]) (a b : u64[]) (p : pub u64) { j_emont(r, a, b, p); j_vup(r, p); }
/-- r is a^e times the scale. -/
proc j_epow (r : mut u64[]) (a : u64[]) (e p : pub u64) {
  local b : u64[32];
  local t : u64[32];
  let d : u64 := len(r);
  j_copy(b[0 :+ d], a);
  j_vup(b[0 :+ d], p);
  j_zero(r);
  r[0] := j_up(1, p);
  for i in 0..32 {
    if e >> (31 - i) != 0 {
      j_copy(t[0 :+ d], r);
      j_eby(r, t[0 :+ d], p);
      if (e >> (31 - i)) & 1 == 1 { j_eby(r, b[0 :+ d], p); }
    }
  }
}
/-- Adds the sum of g^(e + t + 1) w_t over the words w_t of w, which have s bytes (8 or 4). -/
proc j_combw (r : mut u64[]) (g : pub u64[]) (w : u8[]) (e s p : pub u64) {
  local w0 : pub u32[2048];
  local w1 : pub u32[2048];
  local v0 : u32[64];
  local v1 : u32[64];
  local cur : pub u64[32];
  local big : pub u64[32];
  local v : u64[64];
  local x : u64[32];
  let d : u64 := len(r);
  let n : u64 := len(w) / s;
  j_epow(cur[0 :+ d], g, 1, p);
  j_epow(big[0 :+ d], g, 1, p);
  for t in 0..64 {
    for k in 0..d { w0[64 * k + t] := cur[k] & 4194303; w1[64 * k + t] := cur[k] >> 22; }
    j_eby(cur[0 :+ d], big[0 :+ d], p);
  }
  j_epow(cur[0 :+ d], g, e, p);
  j_epow(big[0 :+ d], g, 64, p);
  for b in 0..(n + 63) >> 6 {
    let m : u64 := sel(n - 64 * b < 64, n - 64 * b, 64);
    if s == 8 { j_ld(v[0 :+ m], w[512 * b :+ 8 * m]); } else { j_ld4(v[0 :+ m], w[256 * b :+ 4 * m]); }
    j_split(v0[0 :+ m], v1[0 :+ m], v[0 :+ m], 1);
    for k in 0..d { x[k] := j_dotl(w0[64 * k :+ m], w1[64 * k :+ m], v0[0 :+ m], v1[0 :+ m], p); }
    j_eby(x[0 :+ d], cur[0 :+ d], p);
    j_vadd(r, x[0 :+ d], p);
    j_eby(cur[0 :+ d], big[0 :+ d], p);
  }
}
/-- w[12 k ..] is the weight of x[k] at y in the extension of degree 12 modulo P, times the scale; d comes from j_dens. -/
proc j_numse (w : mut pub u64[]) (d x : pub u64[]) (y : pub u64[12]) {
  local r : pub u64[12];
  local u : pub u64[12];
  r[0] := j_up(1, P);
  for k in 0..len(x) {
    j_copy(w[12 * k :+ 12], r);
    j_vscale(w[12 * k :+ 12], d[k], P);
    j_copy(u, y);
    u[0] := j_sub(y[0], x[k], P);
    j_vup(u, P);
    j_eby(r, u, P);
  }
  j_zero(r);
  r[0] := j_up(1, P);
  for j in 0..len(x) {
    let k : u64 := len(x) - 1 - j;
    j_eby(w[12 * k :+ 12], r, P);
    j_copy(u, y);
    u[0] := j_sub(y[0], x[k], P);
    j_vup(u, P);
    j_eby(r, u, P);
  }
}
end Threshold.JCode
