import Mathlib.Tactic.SplitIfs
import Refine.Aggregate.Proof.Rounds.Sponge
namespace Refine.Aggregate.Math.Keccak

theorem lane_ext {A B : State} (h : ∀ l < 25, lane A l = lane B l) : A = B :=
  Vector.ext fun l hl => by simpa [lane, hl] using h l hl
theorem lane_eq (A : State) (l : ℕ) (h : l < 25) : lane A l = A[l] := by simp [lane, h]
theorem lane_setIfInBounds (A : State) (i l : ℕ) (v : Lane) :
    lane (A.setIfInBounds i v) l = if i = l ∧ l < 25 then v else lane A l := by
  unfold lane
  rw [Vector.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h; by_cases h' : i < 25 <;> simp [h']
  · simp [h]
theorem set_eq (A : State) (i : ℕ) (v : Lane) (h : i < 25) : A.set i v h = A.setIfInBounds i v :=
  Vector.ext fun l hl => by simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
theorem lane_set (A : State) (i l : ℕ) (v : Lane) (h : i < 25) : lane (A.set i v h) l = if i = l then v else lane A l := by
  rw [set_eq, lane_setIfInBounds]
  by_cases e : i = l
  · subst e; simp [h]
  · simp [e]
theorem lane_ofFn (f : Fin 25 → Lane) (l : ℕ) (h : l < 25) : lane (Vector.ofFn f) l = f ⟨l, h⟩ := by simp [lane, h]
theorem lane_cells (f : ℕ → ℕ → Lane) (l : ℕ) (h : l < 25) : lane (cells f) l = f (l % 5) (l / 5) := by simp [lane, cells, h]
end Refine.Aggregate.Math.Keccak
