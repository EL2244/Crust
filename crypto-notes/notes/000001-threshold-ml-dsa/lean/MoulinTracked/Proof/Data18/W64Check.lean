import MoulinTracked.Proof.Data18.Constants
import MoulinTracked.Proof.Data18.W64Shells

namespace MoulinTracked.Proof.Profile18

set_option maxRecDepth 100000

theorem w64_low : w64.OK (lowK (933000831 / 5000000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := w64_term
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

theorem w64_high : w64.OK (wideK (933000831 / 5000000000000)) where
  consts := by decide +kernel
  signs := by decide +kernel
  eta := by decide +kernel
  blk := by decide +kernel
  mc := by decide +kernel
  clip := by decide +kernel
  pos := by decide +kernel
  mono := by decide +kernel
  term := w64_term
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

theorem w64_control : ¬ w64.s0L (wideK (933000831 / 5000000000000)) ≤ w64.s0m * (99 / 100) ∧ ¬ w64.epsL (wideK (933000831 / 5000000000000)) ≤ w64.eps * (99 / 100) := by
  decide +kernel

end MoulinTracked.Proof.Profile18
