import Graupel.Statement.RejectionFit
/-! # Graupel: a witness and four controls for the fit of the rejection test

The family of tests has actions with a shift other than zero. The tolerances fail if the shift is left out or negated,
and they fail if the hidden state holds the signs that the masks read. These controls use the first of the abstract
theorem's conditions, at a hidden state with at most one residue other than zero. The premise of the joining step is false at
some constants. -/
noncomputable section
namespace Graupel.Rejection.Fit
open Classical Common Graupel.Rejection.Abstract

/-- Some key passes the test and has, at each `Γ` of the dealer, a covered challenge with `c s ≠ 0`. The proof takes a key
with one coefficient other than zero, whose shift lies far below the cap. -/
def ShiftOccurs : Prop := ∃ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∃ c,
  Covered s Γ c ∧ challengeTimes c s ≠ 0
/-- Control: the same chances with no shift are not fair, once a covered challenge has `c s ≠ 0`. It is shown at the zero
nonce, so it reads the norm of the shift alone. -/
def ShiftIsRead : Prop := ∀ s Γ c, KeyTest s → Covered s Γ c → challengeTimes c s ≠ 0 →
  ¬ Fair (Y := layout) blockSource { tests s Γ with v := fun _ _ _ => 0, supp := fun _ _ _ _ => rfl }
/-- Control: the same chances with the shift `-c s` are not fair either. The norm is unchanged, so the tolerances read the
inner product of the nonce with the shift, and its sign. -/
def DirectionIsRead : Prop := ∀ s Γ c, KeyTest s → Covered s Γ c → challengeTimes c s ≠ 0 →
  ¬ Fair (Y := layout) blockSource { tests s Γ with
    v := fun k c => -(tests s Γ).v k c, supp := fun k c i h => neg_eq_zero.2 ((tests s Γ).supp k c i h) }
/-- The hidden state with the block's own signs at all places. -/
def revealed (ω : Draw) : Hidden Coordinate := (fun i => decide (signs (plain ω.1) i.1 i.2 = 1), (hidden ω).2)
/-- The tests with their chances taken given that state. -/
def revealedTests (s : Pair) (Γ : Gamma) : Tests layout {c // Covered s Γ c} (Fin P4) (Hidden Coordinate) :=
  let seen ξ k c o := (chance (given (unif Draw) (revealed · = ξ)) fun ω => verdict s Γ k c (plain ω.1) = o).toReal
  { tests s Γ with pa := fun k c v ξ => seen ξ k c (v, true), pr := fun k c v ξ => seen ξ k c (v, false) }
/-- Control: that state fixes the mask, and with it the accept bit at each value, so those tests are not fair. -/
def FreshSignsNeeded : Prop := ∀ s Γ c, Covered s Γ c → ¬ Fair blockSource (revealedTests s Γ)
/-- Control: the premise of `Joins` fails if the factor for an attempt is less than 1. This holds for any tests, by a game
with no block and no step, so it does not show that the premise reads them. -/
def PremiseCanFail : Prop := ∀ s Γ a b t, 0 ≤ b → AbstractBound s Γ a b t → 1 ≤ b
def Controls : Prop := ShiftOccurs ∧ ShiftIsRead ∧ DirectionIsRead ∧ FreshSignsNeeded ∧ PremiseCanFail
end Graupel.Rejection.Fit
