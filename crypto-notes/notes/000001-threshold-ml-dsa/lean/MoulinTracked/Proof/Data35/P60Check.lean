import MoulinTracked.Proof.Data35.Constants
import MoulinTracked.Proof.Data35.P60Shells

namespace MoulinTracked.Proof.Profile35

set_option maxRecDepth 100000

theorem p60_low : p60.OK (lowK (960001 / 400000000)) where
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

theorem p60_high : p60.OK (highK (8550243 / 2500000000)) where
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

theorem p60_control : ¬ p60.s0L (highK (8550243 / 2500000000)) ≤ p60.s0m * (99 / 100) ∧ ¬ p60.epsL (highK (8550243 / 2500000000)) ≤ p60.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile35
