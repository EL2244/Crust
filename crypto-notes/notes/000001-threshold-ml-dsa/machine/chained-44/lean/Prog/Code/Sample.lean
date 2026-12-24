import Prog.Code.Arith
/-! ExpandA, and SampleInBall in constant time. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

/-- Algorithm 30 on 1,008 bytes. -/
proc rejntt (a : mut pub u32[256]) (s : pub u8[1008]) {
  let n : u64 := 0;
  for t in 0..336 {
    let z : u32 := s[3 * t] + 256 * s[3 * t + 1] + 65536 * (s[3 * t + 2] & 127);
    if z < q && n < 256 {
      a[n] := z;
      n := n + 1;
    }
  }
  for j in n..256 { a[j] := 0; }
}
/-- Algorithm 32: the transform of entry (r, c) from place 256 (4 r + c) on. -/
proc expandA (A : mut pub u32[4096]) (rho : pub u8[32]) {
  local s : pub u8[1008];
  local ix : pub u8[2];
  for r in 0..4 {
    for c in 0..4 {
      ix[0] := c;
      ix[1] := r;
      xof shake128 s[0 :+ 1008] (rho, ix);
      rejntt(A[256 * (4 * r + c) :+ _], s);
    }
  }
}
/-- The bytes that Algorithm 29 accepts, in order; 256 where the stream ran out. -/
proc places (pos : mut u16[64]) (s : u8[256]) {
  for k in 0..64 { pos[k] := 256; }
  let n : u16 := 0;
  for t in 8..256 {
    let j : u16 := s[t];
    let take : u16 := n < 39 && j <= n + 217;
    let ix : u16 := n + 64 * (1 - take);
    let d : u16 := 256 - j;
    for k in 0..64 { pos[k] := pos[k] - (d & ones(k, ix, 7)); }
    n := n + take;
  }
}
/-- Algorithm 29 on 256 bytes, for the first 32 bytes of ct; the coefficients modulo q. -/
proc ball (c : mut u32[256]) (ct : u8[48]) {
  local s : u8[256];
  local pos : u16[64];
  local d : u16[256];
  xof shake256 s[0 :+ 256] (ct[0 :+ 32]);
  places(pos, s);
  let signs : u64 := load64(s[0 :+ _]);
  for i in 0..39 {
    let j : u16 := pos[i];
    let v : u16 := 1 + ((signs >> i) & 1);
    let old : u16 := 0;
    for k in 0..256 { old := old + (d[k] & ones(k, j, 9)); }
    d[217 + i] := old;
    for k in 0..256 { d[k] := d[k] ^ ((d[k] ^ v) & ones(k, j, 9)); }
  }
  for k in 0..256 { c[k] := (d[k] & 1) + 8380416 * (d[k] >> 1); }
}
end Threshold.Code
