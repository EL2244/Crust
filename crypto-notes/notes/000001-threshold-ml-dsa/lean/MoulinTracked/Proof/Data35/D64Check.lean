import MoulinTracked.Proof.Data35.Constants
import MoulinTracked.Proof.Data35.D64Shells

namespace MoulinTracked.Proof.Profile35

set_option maxRecDepth 100000

theorem d64_low : d64.OK (lowK (1471882359 / 10000000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := d64_term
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

theorem d64_high : d64.OK (highK (1471882359 / 10000000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := d64_term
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

theorem d64_control : ¬ d64.s0L (highK (1471882359 / 10000000000000)) ≤ d64.s0m * (99 / 100) ∧ ¬ d64.epsL (highK (1471882359 / 10000000000000)) ≤ d64.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile35
