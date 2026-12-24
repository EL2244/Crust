import Moulin.Proof.Majority.Roster.FlatBookBase
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common
open Moulin.Engine (honest)
open Moulin.Engine (Task Piece)
open Moulin.Engine.Maj.Sides (renum Renames)
theorem lookup_drop {K V : Type} [BEq K] [LawfulBEq K] (l : List (K × V)) (k k' : K) [∀ y : K × V, Decidable (y.1 ≠ k)] :
    (l.filter fun y => y.1 ≠ k).lookup k' = if k' = k then none else l.lookup k' := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    by_cases h : a = k
    · subst h
      rw [List.filter_cons_of_neg (by simp), ih, List.lookup_cons]
      split_ifs with q
      exacts [rfl, by rw [show (k' == a) = false by simpa using q]]
    · rw [List.filter_cons_of_pos (by simpa using h), List.lookup_cons, List.lookup_cons, ih]
      split_ifs with q
      exacts [by rw [show (k' == a) = false by simpa [q] using Ne.symm h], rfl]
end MoulinUnaided.Whole.Marking
