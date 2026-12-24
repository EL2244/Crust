import NistP.Small.Aeneas.F521.Mul
import NistP.Small.Aeneas.F521.Words
/-! # p521.rs -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp F521
set_option exponentiation.threshold 600

theorem rises521 : format521.Rises := fun a b l v h r => format521.rep_mono (by
  show Class.le _ _ = true
  simp only [Class.le, class521]
  split_ifs <;> simp [List.replicate] <;> omega) r

/-- STATUS: the arithmetic of P521 ends without overflow on the weights named, and means the field's. -/
theorem arith521 : Arith p521.P521.Insts.FastpWordsElement9 format521 where
  rises := rises521
  zero := ⟨by unfold Class.Fits; decide +kernel, by simp [wsum, class521, List.replicate, List.range, List.range.loop]⟩
  mul := F521.mul_spec
  sqr := sqr_spec
  add := F521.add_spec
  sub := F521.sub_spec
  set := set_spec
  get := get_spec
  negate := negate_spec
  canonical a u h := spec_mono (canonical_below a u h) fun _ r => r.1

end NistP.Small.Aeneas
