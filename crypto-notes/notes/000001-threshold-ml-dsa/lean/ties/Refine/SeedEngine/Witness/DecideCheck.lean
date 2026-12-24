import Refine.SeedEngine.Witness.Decide
import Refine.SeedEngine.Statement.Checks
/-! # The rules on lines and levels can be decided -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
open Check

instance later : ∀ n l, Decidable (Later n l)
  | n, [] => inferInstanceAs (Decidable (n ≤ 1))
  | n, b :: l => have := later (upto n b) l; inferInstanceAs (Decidable (1 < n ∧ b = min 8 n ∧ Later (upto n b) l))
variable {R : Type} (C : Checks R) (P : Plan) (f : Folds)
/-- The weights of a line, with a test that computes. -/
theorem takes_eq : takes C P = fun i => (line P i).dot.elim
    (if (line P i).ring = C.small then upto (line P i).count.val C.pack else (line P i).count.val) fun d =>
    (if d.cols.val < d.rows.val ∧ d.rows.val ≤ C.pack then d.cols.val else d.rows.val) * d.outer.val := by
  funext i; unfold takes asRead Swaps; congr
  funext d; split <;> rfl
theorem linesIn_eq (r : Ring) : linesIn P r = (List.range P.lines.val.length).filter fun i => (line P i).ring = r := by unfold linesIn; congr!
instance (c : Bool) (x : List ℕ) (a b : ℕ) (p r : List ℕ → Prop) [DecidablePred p] [DecidablePred r] {i : Decidable (c = true)} :
    Decidable (∃ l, @ite _ (c = true) i (x = a :: b :: l ∧ p l) (x = a :: l ∧ r l)) :=
  decidable_of_iff (if c then x = a :: b :: x.tail.tail ∧ p x.tail.tail else x = a :: x.tail ∧ r x.tail) (by
    cases c
    · simp only [Bool.false_eq_true, if_false]; exact ⟨fun h => ⟨_, h⟩, fun ⟨_, e, h⟩ => e ▸ ⟨rfl, h⟩⟩
    · simp only [if_true]; exact ⟨fun h => ⟨_, h⟩, fun ⟨_, e, h⟩ => e ▸ ⟨rfl, h⟩⟩)
instance : Decidable (Counts C P f) := by
  have h : Counts C P f ↔ Counts C P f := .rfl
  conv at h => rhs; unfold Counts groups singles smallProducts; rw [takes_eq, @ite_inst _ (C.small = .Large), @ite_inst _ (C.small = .Large) _ _ _ 0]; dsimp only
  exact decidable_of_iff' _ h
instance (L : Line) : Decidable (RowOk C P L) := by
  unfold RowOk
  cases L.slot <;> dsimp only <;> infer_instance
instance (i : ℕ) : Decidable (LineOk C P i) := by
  unfold LineOk
  dsimp only
  infer_instance
instance (p : ℕ) (k : Kind) (c : ℕ) (U : U32) : Decidable (Handed C P p k c U) := by unfold Handed; infer_instance
instance (x : List ℕ) (r : Ring) : Decidable (x = linesIn P r) := decidable_of_iff' _ (by rw [linesIn_eq])
instance (x : List ℕ) (r : Ring) : Decidable (x.Sublist (linesIn P r)) := decidable_of_iff' _ (by rw [linesIn_eq])
instance (p : ℕ) (k : Kind) (c : ℕ) (b : Bool) (U V : U32) {i : Decidable (b = true)} : Decidable (Handed C P p k c (@ite _ (b = true) i U V)) :=
  decidable_of_iff (Handed C P p k c (if b then U else V)) (by congr!)
instance : Decidable (FoldsOk C P f) := @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩
  (by cases f.last <;> dsimp only <;> infer_instance)
/-- The rules of the ring over 2^n are left undecided: the plans below have no such ring. -/
instance : Decidable (CheckOk P) := by
  unfold CheckOk
  refine @instDecidableAnd _ _ _ (@List.decidableBAll _ _ (fun f => ?_) _)
  cases f.ring <;> dsimp only <;> first | infer_instance | exact Classical.dec _

end Refine.SeedEngine.Batch.Witness
