import Common.OracleGames.Witness.Reprogram
import Common.OracleGames.Proof.ReprogramWhole
import Common.OracleGames.Proof.Relabel
import Common.Prog
import Common.Oracle
/-! # Witnesses and controls for the forms of Reprogram and for Relabelled -/
noncomputable section
namespace Common
open Classical
open scoped ENNReal

/-- A player that calls the oracle at false and returns the value. -/
def Reprogram.reader : Reprogram.Player Bool Unit Bool Bool := .ask (.ask false) .ret
/-- probe has masses 1. So CountedMean fails for it with n = 0, and MassesLe with m = 0 or ε = 1/8. reader is inside
{false} and not inside the empty set, where Whole fails for it. -/
def Reprogram.FormControls : Prop := masses probe (fun _ => none) = 1 ∧ ¬ ENNReal.ofReal (gap probe) ≤ (0 : ℕ) * 1 ∧
  Inside {false} reader ∧ ¬ Inside ∅ reader ∧ law false reader (fun _ => none) ≠
    (unif ((∅ : Finset Bool) → Bool)).bind fun f => lawOn false reader (extend ∅ false f)
/-- Relabelled fails for a map of values that does not keep the law. -/
def NeedsLaws : Prop := lazy (V := fun _ : Unit => Bool) (fun _ => unif Bool) (Prod.fst <$> (call () : Prog Unit (fun _ => Bool) Bool).serve
    (fun z _ => (fun _ => (false, ())) <$> call z) ()) (fun _ => none) ≠
  lazy (fun _ => unif Bool) (call () : Prog Unit (fun _ => Bool) Bool) fun _ => none

theorem unif_ne : (PMF.pure false : PMF Bool) ≠ unif Bool := fun h => by
  have := congrArg (· true) h
  simp at this
  exact absurd this.symm (by simp)
theorem Reprogram.formControls : Reprogram.FormControls := by
  refine ⟨?_, ?_, ⟨by simp, fun _ => trivial⟩, fun h => by simpa using h.1, fun h => unif_ne ?_⟩
  · have one : (⨆ x, (PMF.pure (false, ())).map Prod.fst x : ℝ≥0∞) = 1 :=
      le_antisymm (iSup_le fun x => PMF.coe_le_one _ _) (le_iSup_of_le false (by simp [PMF.pure_map]))
    simp only [probe, masses, one]
    simp [ENNReal.mul_inv_cancel]
  · rw [witness.2.2]; simp
  · have e : law false reader (fun _ => none) = unif Bool := PMF.bind_pure _
    rw [← e, h]
    exact (PMF.bind_const _ _).symm
theorem needsLaws : NeedsLaws := fun h => unif_ne <| by
  have e : lazy (fun _ => unif Bool) (call () : Prog Unit (fun _ => Bool) Bool) (fun _ => none) = unif Bool := PMF.bind_pure _
  rw [← e, ← h]
  exact (PMF.bind_const _ _).symm
end Common
