import Enrol.Main
import Enrol.Witness.Committees

/-!
# One run over the field with 7 elements

One old party at the point 1 holds the secret at threshold 1, and deals to three candidates at the
points 1, 2 and 3 with threshold 2 and base {0}. With one open pair the dealer is not lost and the
view hides the secret; a rule that counted `T' - 1` known receivers as enough would call it lost,
so that looser rule fails. With two open pairs the dealer is lost and the view fixes the secret.
-/

namespace Enrol.Witness

open Enrol

/-- One old party at the point 1, with threshold 1. -/
def old1 : Old (ZMod 7) (Fin 1) where
  x := fun _ => 1
  x_inj := fun a b _ => Subsingleton.elim a b
  x_ne := by decide
  T := 1
  one_le := le_rfl

/-- All three candidates, with base {0}. -/
def comAll : Committee (ZMod 7) (Fin 3) where
  members := Finset.univ
  y := pt3
  y_inj := pt3_injective.injOn
  y_ne := by decide
  T' := 2
  B := {0}
  B_sub := by decide
  B_card := rfl

/-- One open pair: candidate 1's pad to the dealer is known. -/
def oneOpen : Reads (Fin 1) (Fin 3) := ⟨∅, ∅, fun _ => {1}⟩

/-- Two open pairs: candidates 1 and 2. -/
def twoOpen : Reads (Fin 1) (Fin 3) := ⟨∅, ∅, fun _ => {1, 2}⟩

theorem oneOpenNotLost : (lost comAll {0} oneOpen).card < old1.T := by decide

/-- With one open pair the view of the run does not fix the secret. -/
theorem oneOpenHides :
    ¬ Fixes (fun s (ω : Coins old1 (Fin 3)) => view old1 comAll {0} oneOpen s ω.1 ω.2) := by
  rw [Main.lostExact]
  exact not_le.mpr oneOpenNotLost

/-- The control: counting `T' - 1` known receivers as enough would call the dealer lost. -/
theorem looserRuleWrong :
    comAll.T' - 1 ≤ (known comAll oneOpen 0).card ∧
      ¬ Fixes (fun s (ω : Coins old1 (Fin 3)) => view old1 comAll {0} oneOpen s ω.1 ω.2) :=
  ⟨by decide, oneOpenHides⟩

/-- With one open pair the view of the run has one law for all secrets. -/
theorem oneOpenSameLaw :
    SameLaw (fun s (ω : Coins old1 (Fin 3)) => view old1 comAll {0} oneOpen s ω.1 ω.2) :=
  Main.lostHides _ _ _ old1 comAll {0} oneOpen oneOpenNotLost

/-- With two open pairs the view of the run fixes the secret. -/
theorem twoOpenFixes :
    Fixes (fun s (ω : Coins old1 (Fin 3)) => view old1 comAll {0} twoOpen s ω.1 ω.2) := by
  rw [Main.lostExact]
  decide

end Enrol.Witness
