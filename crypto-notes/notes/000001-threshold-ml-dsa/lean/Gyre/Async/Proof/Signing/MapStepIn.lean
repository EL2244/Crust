import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Whole.Chain Classical
variable {L : Type} [Field L] [Algebra Fq L]

def inK (L : Type) [Field L] [Algebra Fq L] : Subalgebra Fq (V L) := (IsScalarTower.toAlgHom Fq L (V L)).range
theorem diag_inK (a : L) : algebraMap L (V L) a ∈ inK L := ⟨a, rfl⟩
theorem inverse_diag (a : L) : Ring.inverse (algebraMap L (V L) a) = algebraMap L (V L) a⁻¹ := by
  by_cases h : a = 0
  · simp [h]
  · have e : algebraMap L (V L) a * algebraMap L (V L) a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
    exact Ring.inverse_unit (Units.mkOfMulEqOne _ _ e)
theorem chain_in (x : Bool → List (V L) → V L) (v : List (V L)) : (chain x).rnd v ∈ inK L ∧ (chain x).zeta v ∈ inK L ∧
    Ring.inverse (1 - (chain x).zeta v) ∈ inK L ∧ IsUnit (1 - (chain x).zeta v) := by
  have key : ∀ l : List L, (1 : L) ≠ (l.find? (· ≠ 1)).getD 0 := fun l => by
    rcases h : l.find? (· ≠ 1) with _ | z
    · exact fun e => one_ne_zero (e.trans (congrArg (·.getD 0) h))
    · have h1 : decide (z ≠ 1) = true := List.find?_some (p := fun x : L => decide (x ≠ 1)) h
      exact fun e => of_decide_eq_true h1 (e.trans (congrArg (·.getD 0) h)).symm
  have e : 1 - (chain x).zeta v = algebraMap L (V L) (1 - ((List.ofFn (x true v)).find? (· ≠ 1)).getD 0) := by
    rw [map_sub, map_one]; rfl
  refine ⟨diag_inK _, diag_inK _, by rw [e, inverse_diag]; exact diag_inK _, ?_⟩
  rw [e]
  exact (IsUnit.mk0 _ (sub_ne_zero.2 (key _))).map _

end Gyre.Async.Base
