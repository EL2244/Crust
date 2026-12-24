import Enrol.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Two runs over the field with 7 elements

Three old parties sit at the points 1, 2 and 3 with threshold 2, and party 0 is corrupt. Three
candidates sit at the points 1, 2 and 3 with threshold 2. Committee 0 has candidates 0 and 1
(base: candidate 1), committee 1 has candidates 0 and 2 (base: candidate 2), and candidates 1 and 2
are corrupt. Old party 1 deals to committee 0 and old party 2 to committee 1. The honest candidate
0 sits in both at the point 1, where the two vanishing polynomials take the values 4 and 3. The
premises of both claims on two committees hold here: with pads on one polynomial per candidate the
view fixes the secret, and with independent pads it does not.
-/

namespace Enrol.Witness

open Enrol Polynomial

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The point `k + 1`. -/
def pt3 (k : Fin 3) : ZMod 7 := ((k.val + 1 : ℕ) : ZMod 7)

theorem pt3_injective : Function.Injective pt3 := by decide

/-- Three old parties at the points 1, 2 and 3, with threshold 2. -/
def old3 : Old (ZMod 7) (Fin 3) where
  x := pt3
  x_inj := pt3_injective
  x_ne := by decide
  T := 2
  one_le := by norm_num

/-- Committee 0: candidates 0 and 1, with base {1}. -/
def com0 : Committee (ZMod 7) (Fin 3) where
  members := {0, 1}
  y := pt3
  y_inj := pt3_injective.injOn
  y_ne := by decide
  T' := 2
  B := {1}
  B_sub := by decide
  B_card := rfl

/-- Committee 1: candidates 0 and 2, with base {2}. -/
def com1 : Committee (ZMod 7) (Fin 3) where
  members := {0, 2}
  y := pt3
  y_inj := pt3_injective.injOn
  y_ne := by decide
  T' := 2
  B := {2}
  B_sub := by decide
  B_card := rfl

/-- The two committees. -/
def coms : Fin 2 → Committee (ZMod 7) (Fin 3) := ![com0, com1]

/-- The two honest dealers. -/
def dealers2 : Fin 2 → Fin 3 := ![1, 2]

theorem vanishers_differ :
    (corruptVanisher (coms 0) {1, 2}).eval ((coms 0).y 0)
      ≠ (corruptVanisher (coms 1) {1, 2}).eval ((coms 1).y 0) := by
  have h0 : ({1, 2} ∩ (coms 0).members : Finset (Fin 3)) = {1} := by decide
  have h1 : ({1, 2} ∩ (coms 1).members : Finset (Fin 3)) = {2} := by decide
  have e0 : (coms 0).y 1 = 2 := by decide
  have e1 : (coms 1).y 2 = 3 := by decide
  have e2 : (coms 0).y 0 = 1 := by decide
  have e3 : (coms 1).y 0 = 1 := by decide
  have i2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have i3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [corruptVanisher, eval_vanisher, h0, h1, Finset.prod_singleton, e0, e1, e2, e3, i2, i3]
  decide

/-- With pads on one polynomial per candidate, the view of the two runs fixes the secret. -/
theorem polyPadsFixHere :
    Fixes (fun s (ω : (Fin (old3.T - 1) → ZMod 7) × (Fin 3 → Fin old3.T → ZMod 7)) =>
      twoViews old3 coms dealers2 {0} {1, 2} s ω.1 (onPoly old3 ω.2)) :=
  Main.polyPadsFix _ _ _ old3 coms dealers2 {0} {1, 2} 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) vanishers_differ

/-- The control: with independent pads the same two runs do not fix the secret. -/
theorem pairPadsDoNotFixHere :
    ¬ Fixes (fun s (ω : Coins old3 (Fin 3)) => twoViews old3 coms dealers2 {0} {1, 2} s ω.1 ω.2) := by
  intro h
  have hv := Main.pairPadsHide _ _ _ old3 coms dealers2 {0} {1, 2} (by decide) (by decide)
    (by decide) (by decide) 1 0 0
  have := h _ _ _ _ hv
  simp at this

/-- With independent pads the view of the two runs has one law for all secrets. -/
theorem pairPadsSameLawHere :
    SameLaw (fun s (ω : Coins old3 (Fin 3)) => twoViews old3 coms dealers2 {0} {1, 2} s ω.1 ω.2) :=
  Main.pairPadsSameLaw _ _ _ old3 coms dealers2 {0} {1, 2} (by decide) (by decide) (by decide)
    (by decide)

end Enrol.Witness
