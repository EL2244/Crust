import Refine.Flat203.Proof.Model.Accepts
import Refine.Flat203.Statement.Calls
import Aggregate.Flat.Proof.Frame
/-! # The parts of an object as words, and the tests of the model on them -/
noncomputable section
namespace Refine.Flat203
open Classical Common Finset Aggregate.Iop Refine.Flat
open Aggregate.Reader (wordsOf)
open Aggregate.Flat (digestWords)

theorem words_step (b : Bytes) : (wordsOf b).drop 1 = wordsOf (b.drop 8) ∧ (wordsOf b).take 1 = wordsOf (b.take 8) := by
  cases b with
  | nil => simp [wordsOf, MessageClaim.chunks8]
  | cons a b =>
    refine ⟨by rw [wordsOf, MessageClaim.chunks8]; rfl, ?_⟩
    rw [wordsOf, MessageClaim.chunks8, wordsOf, List.take_succ_cons, MessageClaim.chunks8, ← List.take_succ_cons, List.take_take,
      List.drop_take_self, MessageClaim.chunks8]
    rfl
theorem words_drop : ∀ (k : ℕ) (b : Bytes), wordsOf (b.drop (8 * k)) = (wordsOf b).drop k
  | 0, _ => rfl
  | k + 1, b => by rw [Nat.mul_succ, ← List.drop_drop, ← (words_step _).1, words_drop k, List.drop_drop]
theorem words_length (b : Bytes) : (wordsOf b).length = (b.length + 7) / 8 := Aggregate.Flat.length_words b
theorem words_take : ∀ (k : ℕ) (b : Bytes), wordsOf (b.take (8 * k)) = (wordsOf b).take k
  | 0, _ => by simp [wordsOf, MessageClaim.chunks8]
  | k + 1, b => by
    rw [← List.take_append_drop 1 (wordsOf (b.take _)), (words_step _).1, (words_step _).2, List.take_take, List.drop_take,
      show 8 * (k + 1) - 8 = 8 * k by omega, words_take k, min_eq_left (by omega), ← (words_step b).2, ← (words_step b).1,
      Nat.add_comm k 1, List.take_add]

variable {pks : List Bytes} {text : ℕ → Bytes} {o : Bytes} {a : ℕ}
/-- The digest and the proof as bytes of the object, where a words come before the digest. -/
theorem shown_parts : let y := shownAt pks text o a; let d := digestWords y.1.rounded
    let rest := o.drop (8 * mapWords pks.length)
    y.1.ct = wordsOf ((rest.drop (8 * a)).take (8 * d)) ∧ y.2 = wordsOf (rest.drop (8 * a + 8 * d)) := by
  intro y d rest
  rw [words_take, words_drop a, ← Nat.mul_add, words_drop (a + d), words_drop, ← List.drop_drop]
  exact ⟨rfl, rfl⟩
theorem shown_sized (h : Holdable pks) (hs : signersOf pks.length o ≠ ∅) : (shownAt pks text o a).1.Sized :=
  ⟨h.2.1, nonempty_iff_ne_empty.2 hs, filter_subset _ _, fun pk hp => ⟨(h.2.2 pk hp).1, _, (h.2.2 pk hp).2⟩⟩

end Refine.Flat203
