import Common.Hops.Proof.Eval
import Graupel.Proof.BindSlot
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.HideSpec
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.SignLabelLab
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Graupel.Reshare.Range
noncomputable section
namespace Graupel.Proof.Actual.Wit
open Classical Finset Function Real
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_mono)
open Graupel.Proof.Sign (printed)
open Graupel.Proof.Up (Keys)
open Graupel (Within)
open Graupel (RQ)
set_option maxRecDepth 100000
variable {α : Type}

theorem never {p : PMF α} {E : α → Prop} (h : ∀ a, ¬ E a) : Reshare.Range.chance p E ≤ .ofReal 0 :=
  (chance_mono _ (E' := fun _ => False) fun a _ => h a).trans (by simp [Reshare.Range.chance])
theorem always {p : PMF α} {E : α → Prop} (h : ∀ a, E a) {e : ℝ} (he : e < 1) : ¬ Reshare.Range.chance p E ≤ .ofReal e := fun le => by
  rw [Reshare.Range.chance, show {x | E x} = Set.univ from Set.eq_univ_of_forall h,
    (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _), ENNReal.one_le_ofReal] at le
  linarith
theorem Within.at {n : ℕ} {x : Fin n → ZQ} {r : Fin n → ℝ} {cap : ℝ} (h : Within x r cap) (c : 0 ≤ cap) (i) :
    ∃ e, |e| ≤ cap ∧ EqModOne (x i) (r i + e) := let ⟨e, he, a⟩ := h
  ⟨e i, abs_le_of_sq_le_sq ((single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans he) c, a i⟩

end Graupel.Proof.Actual.Wit
