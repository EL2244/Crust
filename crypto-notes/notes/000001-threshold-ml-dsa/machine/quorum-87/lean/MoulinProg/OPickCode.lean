import Prog.Code.Parts
import Prog.Code.Tests
/-! The selection of two challenges among 32 candidates, and Assemble. All values are public. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

/-- The scores of all offsets, for w = w~ + 512. -/
proc j_scores (sc : mut pub u32[8192]) (e : pub u16[12288]) (w : pub u16[2048]) {
  local v : pub u16[2048];
  for k1 in 0..16 {
    for r in 0..8 {
      for j in 0..256 { v[256 * r + j] := w[256 * r + j] + e[6656 + 768 * r - k1 + j]; }
    }
    for k0 in 0..512 { sc[512 * k1 + k0] := half(v[0 :+ _], e[512 - k0 :+ _]) + half(v[1024 :+ _], e[3584 - k0 :+ _]); }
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
proc j_high (w1 : mut pub u32[2048]) (e : pub u16[12288]) (w : pub u16[2048]) (k : pub u64) {
  for r in 0..8 {
    for j in 0..256 {
      w1[256 * r + j] := ((w[256 * r + j] + e[512 + 768 * r - (k & 511) + j] + e[6656 + 768 * r - (k >> 9) + j]) >> 10) & 15;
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
/-- 1 if c has 60 coefficients that are not zero and passes the filter. -/
proc j_filter (c : pub u8[256]) : u64 {
  local cc : pub u16[128];
  j_auto(cc, c, 1);
  return (cc[0] == 316) & (j_sumsq(cc, 256) <= 2200);
}
/-- 1 if the challenges a and b pass the test on pairs. -/
proc j_twin (a b : pub u8[256]) : u64 {
  local d : pub u8[256];
  local cc : pub u16[128];
  let ok : u64 := 0;
  for i in 0..256 { d[i] := a[i] +% b[i]; }
  j_auto(cc, d, 4);
  if 58701 * cc[0] <= 68624494 {
    let r : u64 := 68624494 - 58701 * cc[0];
    ok := 877771980 * j_sumsq(cc, 1024) <= r * r;
  }
  return ok;
}
/-- The packed w1 of the 32 best offsets. -/
proc j_cands (p : mut pub u8[32768]) (e : pub u16[12288]) (w : pub u16[2048]) {
  local sc : pub u32[8192];
  local w1 : pub u32[2048];
  j_scores(sc, e, w);
  for t in 0..32 {
    let k : u64 := j_least(sc);
    sc[k] := 4294967295;
    j_high(w1, e, w, k);
    pack(p[1024 * t :+ 1024], w1, 4);
  }
}
/-- 1 if no two of the 32 strings are equal. -/
proc j_distinct (p : pub u8[32768]) : u64 {
  let ok : u64 := 1;
  for t in 0..32 { for u in 0..t { if same(p[1024 * u :+ 1024], p[1024 * t :+ 1024]) == 1 { ok := 0; } } }
  return ok;
}
/-- The first of the n challenges in seen that forms a pair with x, or n. -/
proc j_mate (seen : pub u8[8192]) (x : pub u8[256]) (n : pub u64) : u64 {
  let r : u64 := n;
  for u in 0..n { if r == n { if j_twin(seen[256 * u :+ _], x) == 1 { r := u; } } }
  return r;
}
/-- 1 if there is a pair, which goes to d. -/
proc j_pick (d : mut pub u8[512]) (e : pub u16[12288]) (w : pub u16[2048]) (mu : pub u8[64]) : u64 {
  local p : pub u8[32768];
  local seen : pub u8[8192];
  local ct : pub u8[64];
  local c : pub u32[256];
  local x : pub u8[256];
  j_cands(p, e, w);
  let ok : u64 := j_distinct(p);
  let got : u64 := 0;
  let n : u64 := 0;
  for t in 0..32 {
    if ok == 1 && got == 0 {
      xof shake256 ct (mu, p[1024 * t :+ 1024]);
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
  local A : pub u32[14336];
  local e : pub u16[12288];
  local w : pub u16[2048];
  local u : pub u32[2048];
  local p : pub u8[1024];
  local ct : pub u8[64];
  local c : pub u32[256];
  local z : pub u32[1792];
  local sig : pub u8[4627];
  if len(inp) != 12066 || len(msg) == 0 { reply(inp[0 :+ 0]); stop; }
  let k : u64 := (inp[2592] + 256 * inp[2593]) & 8191;
  for n in 0..2048 { w[n] := ((inp[2594 + 2 * n] + 256 * inp[2595 + 2 * n]) & 16383) + 512; }
  for n in 0..1792 { z[n] := (inp[6690 + 3 * n] + 256 * inp[6691 + 3 * n] + 65536 * inp[6692 + 3 * n]) % 8380417; }
  xof shake256 tr (inp[0 :+ 2592]);
  xof shake256 mu (tr, msg);
  expandA(A, inp[0 :+ _]);
  offsets(e, A);
  j_high(u, e, w, k);
  pack(p, u, 4);
  xof shake256 ct (mu, p);
  ballt(c, ct);
  let ok : u64 := assemble(sig, z, A, inp[0 :+ _], ct, c, u, k);
  reply(sig[0 :+ 4627 * ok]);
}
end Threshold.JCode
