import Freshet.Proof.Views.HideNotarize
import Freshet.Proof.Views.HideFinalize
import Freshet.Proof.Views.HidePlain
/-! # Two locks: the coupling of the two runs -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- **The coupling of a move.** -/
theorem moveC (hV : St.Valid) (a : Rho × Mat) (x : Move St) (u : LA St) (w : LN St) (hM : RelM u w) (hB : ¬ BadN w) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ RelM r.2 r'.2) ∨ BadN r'.2) 1 0 (hLA St a x u) (hLN St a x w) := by
  cases x with
  | oracle z => exact moveC_oracle hV a z u w hM hB
  | notarize i v M => exact moveC_notarize hV a i v M u w hM hB
  | finalize i v M φ listed chks => exact moveC_finalize hV a i v M φ listed chks u w hM hB
  | hash y => exact moveC_plain hV a _ (by simp) (by simp) (by simp) u w hM hB
  | key κ r o => exact moveC_plain hV a _ (by simp) (by simp) (by simp) u w hM hB
  | table κ g => exact moveC_plain hV a _ (by simp) (by simp) (by simp) u w hM hB
  | entry i κ ex ents => exact moveC_plain hV a _ (by simp) (by simp) (by simp) u w hM hB
  | deal v ψ => exact moveC_plain hV a _ (by simp) (by simp) (by simp) u w hM hB

/-- **The game's flag is up only where the named run is bad.** -/
theorem la_le_ln' (hV : St.Valid) (𝒜 : Adversary St) (a : Rho × Mat) :
    mean (lawWith (hLA St a) (𝒜 a) (laStart St)) (fun r => ind r.2.2.2) ≤
      mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => ind (BadN r.2)) := by
  have c := coupled_run_bad RelM BadN (fun x u w hm hb => moveC hV a x u w hm hb)
    (fun x w hb r hr => badN_stays a x w hb r hr) (𝒜 a) (Or.inl (relM_start hV))
  have := c (fun r => ind r.2.2.2) (fun r => ind (BadN r.2)) (fun r => ind_le_one _) fun r r' h => by
    rcases h with ⟨-, -, hfl, -⟩ | hb
    · simp [hfl]
    · simp only [hb, ind_pos]; exact ind_le_one _
  simpa using this
end Freshet.Views
