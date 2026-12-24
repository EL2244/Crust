import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Proof.Dispute.Laws
/-! # The steps read public values alone -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (x : Mem)

/-- The view with other points, values and handed vectors. -/
abbrev other : View R := { v with x := { x with publics := v.x.publics } }
omit [CommRing R] in
theorem leaves_other (n a) : leaves v.P { x with publics := v.x.publics } n a = leaves v.P v.x n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [leaves, ih]; rfl
theorem folded_other (p l) : folded C (other v x) p l = folded C v p l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [folded, folded, ih]; rfl
theorem side_other : side C (other v x) = side C v := by
  funext l s; simp only [side, reach, folded_other]; rfl
theorem expand_other : expand C (other v x) = expand C v := by
  funext w i; simp only [expand, unfolded, leaves_other]; rfl
theorem sumOf_other : sumOf C (other v x) = sumOf C v := by
  funext k a b; simp only [sumOf, side_other, expand_other]; rfl
theorem cut_other : cut C (other v x) = cut C v := by
  funext W k a b y; simp only [cut, sumOf_other]
theorem descend_other : descend C (other v x) = descend C v := by
  funext W a y; simp only [descend, cut_other]
theorem chain_other (f c l) : chain C (other v x) f c l = chain C v f c l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [chain, chain, ih]; rfl
theorem start_other : start C (other v x) = start C v := by
  funext W e y; simp only [start, descend_other]; rfl
theorem levels_other : onLevelsOf C (other v x) = onLevelsOf C v := by
  funext W l p y; simp only [onLevelsOf, Keeps, chain_other, cut_other, descend_other]; rfl
theorem parts_other : onParts C (other v x) = onParts C v := by
  funext W b y; simp only [onParts, sumOf_other, descend_other]; rfl
theorem row_other : onRow C (other v x) = onRow C v := by
  funext W t b y; simp only [onRow, descend_other]; rfl
theorem pads_other : onPadsOf C (other v x) = onPadsOf C v := rfl
theorem ties_other : onTiesOf C (other v x) = onTiesOf C v := by
  funext W l g y; simp only [onTiesOf, cut_other]; rfl
theorem _root_.Refine.SeedEngineFirm.Proof.publicSteps_holds : PublicSteps := fun C v x e => by
  rw [show ({ v with x := x } : View _) = other v x by rw [other, ← e]]
  refine ⟨rfl, ?_⟩
  funext W log board setup U answers
  simp only [take, start_other, levels_other, parts_other, row_other, pads_other, ties_other]
  rfl

end Refine.SeedEngineFirm.Dispute
