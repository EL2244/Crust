import MoulinTracked.Proof.Data18.Constants
import MoulinTracked.Proof.Data18.P60Shells

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

theorem p60_low : p60.OK (lowK (1158983 / 500000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := p60_term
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

theorem p60_high : p60.OK (highK (29992307 / 10000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := p60_term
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

theorem p60_control : ¬ p60.s0L (highK (29992307 / 10000000000)) ≤ p60.s0m * (99 / 100) ∧ ¬ p60.epsL (highK (29992307 / 10000000000)) ≤ p60.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile18
