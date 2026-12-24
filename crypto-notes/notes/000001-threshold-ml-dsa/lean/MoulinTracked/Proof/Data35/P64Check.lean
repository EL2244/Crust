import MoulinTracked.Proof.Data35.Constants
import MoulinTracked.Proof.Data35.P64Shells

namespace MoulinTracked.Proof.Profile35

set_option maxRecDepth 100000

theorem p64_low : p64.OK (lowK (960001 / 400000000)) where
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

theorem p64_high : p64.OK (highK (8550243 / 2500000000)) where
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

theorem p64_control : ¬ p64.s0L (highK (8550243 / 2500000000)) ≤ p64.s0m * (99 / 100) ∧ ¬ p64.epsL (highK (8550243 / 2500000000)) ≤ p64.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile35
