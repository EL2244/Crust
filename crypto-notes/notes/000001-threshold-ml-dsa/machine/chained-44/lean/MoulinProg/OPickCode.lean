import Prog.Code.Parts
import Prog.Code.Tests
/-! The selection of two challenges among 32 candidates, and Assemble. All values are public. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The scores of all offsets, for w = w~ + 512. -/
proc j_scores (sc : mut pub u32[8192]) (e : pub u16[6144]) (w : pub u16[1024]) {
  local v : pub u16[1024];
  for k1 in 0..16 {
    for r in 0..4 {
      for j in 0..256 { v[256 * r + j] := w[256 * r + j] +% e[3584 + 768 * r - k1 + j]; }
    }
    for k0 in 0..512 { sc[512 * k1 + k0] := half(v[0 :+ _], e[512 - k0 :+ _]) + half(v[512 :+ _], e[2048 - k0 :+ _]); }
  }
}
/-- The first index of the least entry. -/
proc j_least (sc : pub u32[8192]) : u64 {
  let best : u64 := 4294967296;
  let k : u64 := 0;
  for i in 0..8192 {
    if sc[i] < best { best := sc[i]; k := i; }
  }
  return k;
}
/-- w1 at the offset k. -/
proc j_high (w1 : mut pub u32[1024]) (e : pub u16[6144]) (w : pub u16[1024]) (k : pub u64) {
  for r in 0..4 {
    for j in 0..256 {
      let x : u32 := w[256 * r + j] + e[512 + 768 * r - (k & 511) + j] + e[3584 + 768 * r - (k >> 9) + j];
      let y : u32 := x >> 10;
      w1[256 * r + j] := y - 44 * ((y * 1490) >> 16);
    }
  }
}
/-- 256 o plus the coefficients 0 to 127 of c c*, for c as bytes modulo 256 whose products are at most o in size. -/
proc j_auto (cc : mut pub u16[128]) (d : pub u8[256]) (o : pub u16) {
  local x : pub u16[512];
  for i in 0..256 {
    x[i] := (256 - d[i]) & 255;
    x[256 + i] := d[i];
  }
  for j in 0..128 {
    let s : u16 := 0;
    for i in 0..256 { s := s + ((x[256 + i] * x[256 + i - j] + o) & 255); }
    cc[j] := s;
  }
}
/-- The sum of the squares of cc[j] - m over 1 <= j < 128. -/
proc j_sumsq (cc : pub u16[128]) (m : pub u64) : u64 {
  let s : u64 := 0;
  for j in 1..128 {
    if cc[j] < m { s := s + (m - cc[j]) * (m - cc[j]); } else { s := s + (cc[j] - m) * (cc[j] - m); }
  }
  return s;
}
/-- 1 if c has 39 coefficients that are not zero and passes the filter. -/
proc j_filter (c : pub u8[256]) : u64 {
  local cc : pub u16[128];
  j_auto(cc, c, 1);
  return (cc[0] == 295) & (j_sumsq(cc, 256) <= 930);
}
/-- 1 if the challenges a and b pass the test on pairs. -/
proc j_twin (a b : pub u8[256]) : u64 {
  local d : pub u8[256];
  local cc : pub u16[128];
  let ok : u64 := 0;
  for i in 0..256 { d[i] := a[i] +% b[i]; }
  j_auto(cc, d, 4);
  if 58086 * cc[0] <= 65224139 {
    let r : u64 := 65224139 - 58086 * cc[0];
    ok := 1205076784 * j_sumsq(cc, 1024) <= r * r;
  }
  return ok;
}
/-- The packed w1 of the 32 best offsets. -/
proc j_cands (p : mut pub u8[24576]) (e : pub u16[6144]) (w : pub u16[1024]) {
  local sc : pub u32[8192];
  local w1 : pub u32[1024];
  j_scores(sc, e, w);
  for t in 0..32 {
    let k : u64 := j_least(sc);
    sc[k] := 4294967295;
    j_high(w1, e, w, k);
    pack(p[768 * t :+ 768], w1, 6);
  }
}
/-- 1 if no two of the 32 strings are equal. -/
proc j_distinct (p : pub u8[24576]) : u64 {
  let ok : u64 := 1;
  for t in 0..32 { for u in 0..t { if same(p[768 * u :+ 768], p[768 * t :+ 768]) == 1 { ok := 0; } } }
  return ok;
}
/-- The first of the n challenges in seen that forms a pair with x, or n. -/
proc j_mate (seen : pub u8[8192]) (x : pub u8[256]) (n : pub u64) : u64 {
  let r : u64 := n;
  for u in 0..n { if r == n { if j_twin(seen[256 * u :+ _], x) == 1 { r := u; } } }
  return r;
}
/-- 1 if there is a pair, which goes to d. -/
proc j_pick (d : mut pub u8[512]) (e : pub u16[6144]) (w : pub u16[1024]) (mu : pub u8[64]) : u64 {
  local p : pub u8[24576];
  local seen : pub u8[8192];
  local ct : pub u8[48];
  local c : pub u32[256];
  local x : pub u8[256];
  j_cands(p, e, w);
  let ok : u64 := j_distinct(p);
  let got : u64 := 0;
  let n : u64 := 0;
  for t in 0..32 {
    if ok == 1 && got == 0 {
      xof shake256 ct (mu, p[768 * t :+ 768]);
      ball(c, ct);
      Code.narrow(x, c);
      if j_filter(x) == 1 {
        let u : u64 := j_mate(seen, x, n);
        if u < n { bcopy(d[0 :+ 256], seen[256 * u :+ 256]); bcopy(d[256 :+ 256], x); got := 1; }
        bcopy(seen[256 * n :+ 256], x);
        n := n + 1;
      }
    }
  }
  return got;
}
/-- Assemble. inp holds pk, the offset k (2 bytes), w~ (2 bytes each) and z (3 bytes each), the value at 0 of the shares plus y^pub. -/
proc j_asm (pub : mut pub u8[]) (sec : mut sec u8[]) (inp msg : pub u8[]) (priv coins : sec u8[]) {
  local tr : pub u8[64];
  local mu : pub u8[64];
  local A : pub u32[4096];
  local e : pub u16[6144];
  local w : pub u16[1024];
  local u : pub u32[1024];
  local p : pub u8[768];
  local ct : pub u8[48];
  local c : pub u32[256];
  local z : pub u32[1024];
  local sig : pub u8[2420];
  if len(inp) != 6434 { reply(inp[0 :+ 0]); stop; }
  let k : u64 := (inp[1312] + 256 * inp[1313]) & 8191;
  for n in 0..1024 { w[n] := (inp[1314 + 2 * n] + 256 * inp[1315 + 2 * n]) % 45056 + 512; }
  for n in 0..1024 { z[n] := (inp[3362 + 3 * n] + 256 * inp[3363 + 3 * n] + 65536 * inp[3364 + 3 * n]) % 8380417; }
  xof shake256 tr (inp[0 :+ 1312]);
  xof shake256 mu (tr, msg);
  expandA(A, inp[0 :+ _]);
  offsets(e, A);
  j_high(u, e, w, k);
  pack(p, u, 6);
  xof shake256 ct (mu, p);
  ballt(c, ct);
  let ok : u64 := assemble(sig, z, A, inp[0 :+ _], ct, c, u, k);
  reply(sig[0 :+ 2420 * ok]);
}
end Threshold.JCode
