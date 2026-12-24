import NistP.Small.Aeneas.Extra.Contract
import NistP.Small.Extra.Bases
import NistP.Small.Extra.Claim
/-! # verify_multiples, verify_even and check_claim (statements) -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} (K : Kit C) {L : Usize}

def halvesOf (l : Slice (curve.Point L)) : List (Bytes × Bytes) := l.val.map fun x => (half x 0, half x 1)

/-- All three calls end for all inputs.  Which path gives the answer is not stated. -/
structure Verifies (e : curve.public.Extra L) : Prop where
  /-- The answer is right for the multiples of a key, and for points of which one is not on the curve. -/
  verify_multiples : ∀ w m h rs, curve.public.Extra.verify_multiples e w m h rs ⦃ y =>
    (m.length ∈ [2, 3, 6] → (∀ x ∈ halvesOf m, ∃ P, Names C x.1 x.2 P) → ∃ P, Multiples C ((C.bits + 5) / 6) (halvesOf m) P) →
      (y.1 = .Ok () ↔ m.length ∈ [2, 3, 6] ∧ ∃ P, Multiples C ((C.bits + 5) / 6) (halvesOf m) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1)) ⦄
  verify_even : ∀ w point h rs, curve.public.Extra.verify_even e w point h rs ⦃ y =>
    y.1 = .Ok () ↔ ∃ P, Names C (half point 0) (half point 1) P ∧ Valid C P (bl h.val) (half rs 0) (half rs 1) ⦄
  check_claim : ∀ w c, curve.public.Extra.check_claim e w c ⦃ y => y.1 = .Ok () ↔ Claim C (half c.key 0) (half c.key 1) (half c.r 0) (half c.r 1) (bl c.s.val) (bl c.h.val) ⦄

end NistP.Small.Aeneas
