import MoulinTracked.Proof.Data18.Constants
import MoulinTracked.Proof.Data18.P64Shells

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

theorem p64_low : p64.OK (lowK (1158983 / 500000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := p64_term
  dv := by decide +kernel
  a3 := by decide +kernel
  lo := by decide +kernel
  sr := by decide +kernel
  s0 := by decide +kernel
  sig := by decide +kernel
  eps := by decide +kernel
  grow := by decide +kernel
  first := by decide +kernel
  second := by decide +kernel
  xs := by decide +kernel

theorem p64_high : p64.OK (highK (29992307 / 10000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := p64_term
  dv := by decide +kernel
  a3 := by decide +kernel
  lo := by decide +kernel
  sr := by decide +kernel
  s0 := by decide +kernel
  sig := by decide +kernel
  eps := by decide +kernel
  grow := by decide +kernel
  first := by decide +kernel
  second := by decide +kernel
  xs := by decide +kernel

theorem p64_control : ¬ p64.s0L (highK (29992307 / 10000000000)) ≤ p64.s0m * (99 / 100) ∧ ¬ p64.epsL (highK (29992307 / 10000000000)) ≤ p64.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile18
