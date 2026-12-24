import Freshet.Dealing.Statement.Showing
import Freshet.Dealing.Proof.CountsTools
/-! # The showing of leaves: the reduction's calls

The reduction passes a move of the first game on as one call of the same kind, and makes one request, for the spares, at
a showing. It answers salts, the hash of leaves and the leaves of a dealer with no call. -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function _root_.Freshet.Dealing.Count
variable {G : Setting} {α : Type} {o : Dealing.Move G → Bool}

theorem moves_saltAt (p : Place G) : Moves o (saltAt p) 0 := .fn fun n => by
  unfold saltAt; split
  · exact .pure ..
  · exact .sample_bind fun _ => .pure ..
theorem moves_leafAt (z : Place G × Salt × Share G) : Moves o (leafAt z) 0 := .fn fun n => by
  unfold leafAt; split
  · exact .pure ..
  · exact .sample_bind fun _ => .pure ..
theorem moves_givenAt (p : Place G) : Moves o (givenAt p) 0 := .fn fun n => by
  unfold givenAt; split
  · exact .pure ..
  · exact .sample_bind fun _ => .pure ..
theorem moves_showOne (p : Place G) (x : Pair) : Moves o (showOne p x) 0 :=
  (Moves.get 0).bind0 fun _ => (moves_saltAt p).bind0 fun _ => (moves_givenAt p).bind0 fun _ =>
    (Moves.modify _ 0).bind0 fun _ => .pure ..
theorem moves_move (x : Dealing.Move G) : Moves o (move x) (o x).toNat := .fn fun _ => (Prog.Calls.call x).map
theorem moves_each {m : ℕ} {f : Fin m → Lower G α} (h : ∀ i, Moves o (f i) 0) : Moves o (each m f) 0 := by
  induction m with
  | zero => exact .pure ..
  | succ m ih => exact (h 0).bind0 fun _ => (ih fun i => h i.succ).bind0 fun _ => .pure ..
/-- A move costs one call of the first game if it is a move of that game or a showing, and none otherwise. -/
theorem moves_plays (x : Move G) : Moves o (plays x)
    (match x with | .base y => (o y).toNat | .show κ l => (o (.ask κ l .spares)).toNat | _ => 0) := by
  cases x with
  | base y => exact moves_move y
  | salt p => exact .ite (moves_saltAt p).map (.pure ..)
  | leaf p r x => exact moves_leafAt _
  | leaves κ i =>
    refine (Moves.get 0).bind0 fun n => ?_
    split
    · exact (moves_each fun l => moves_each fun b =>
        .dite (fun _ => (moves_saltAt _).bind0 fun _ => moves_leafAt _) fun _ => moves_givenAt _).map
    · exact .pure ..
  | «show» κ l =>
    refine (moves_move _).bindL fun v => ?_
    split
    · refine (moves_each fun i => moves_each fun b => ?_).map
      split
      · exact (moves_showOne ..).map
      · exact .pure ..
    · exact .pure ..
/-- The reduction calls oracles at most as often as the adversary. -/
theorem calls_hash (𝒜 : Adversary G) {q : ℕ} (h : ∀ i, (𝒜 i).Calls Move.isHash q) (i) :
    (toBase 𝒜 i).Calls Dealing.Move.isHash q := by
  have := Prog.Calls.serve (k := 1) (o' := Dealing.Move.isHash) (h := fun x n => (plays x).run n)
    (fun x n => ((moves_plays x).out n).mono (by cases x <;> simp [Move.isHash, Dealing.Move.isHash])) (h i)
    ⟨fun _ _ => none, fun _ => none, fun _ => none, fun _ => none⟩
  rw [one_mul] at this
  exact this.map
/-- The reduction makes at most as many other moves as the adversary. -/
theorem calls_other (𝒜 : Adversary G) {q : ℕ} (h : ∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) q) (i) :
    (toBase 𝒜 i).Calls (fun x => !Dealing.Move.isHash x) q := by
  have := Prog.Calls.serve (k := 1) (o' := fun x => !Dealing.Move.isHash x) (h := fun x n => (plays x).run n)
    (fun x n => ((moves_plays x).out n).mono (by cases x <;> simp [Move.isHash, Dealing.Move.isHash])) (h i)
    ⟨fun _ _ => none, fun _ => none, fun _ => none, fun _ => none⟩
  rw [one_mul] at this
  exact this.map
end Freshet.Dealing.Showing
