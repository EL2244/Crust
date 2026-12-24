import Refine.Aggregate.Proof.Check.MathOpen
/-! # Parts of a string of bytes as words -/
namespace Refine.Flat203.Reg
open Aggregate.Iop.MessageClaim
open Aggregate.Reader (wordsOf)
open Common (Bytes)

theorem wordsOf_cons (a : Fin 256) (b : Bytes) :
    wordsOf (a :: b) = (leWord ((a :: b).take 8)).toFin :: wordsOf ((a :: b).drop 8) := by rw [wordsOf, chunks8]; rfl
theorem wordsOf_nil : wordsOf [] = [] := by rw [wordsOf, chunks8]; rfl
theorem wordsOf_drop : ∀ (k : ℕ) (b : Bytes), wordsOf (b.drop (8 * k)) = (wordsOf b).drop k
  | 0, _ => rfl
  | k + 1, [] => by simp [wordsOf_nil]
  | k + 1, a :: b => by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← List.drop_drop, wordsOf_drop k, wordsOf_cons a b]
    rfl
theorem wordsOf_take : ∀ (k : ℕ) (b : Bytes), wordsOf (b.take (8 * k)) = (wordsOf b).take k
  | 0, b => by simp [wordsOf_nil]
  | k + 1, [] => by simp [wordsOf_nil]
  | k + 1, a :: b => by
    have e : (a :: b).take (8 * (k + 1)) = a :: b.take (8 * k + 7) := rfl
    rw [wordsOf_cons, e, wordsOf_cons, ← e, List.take_succ_cons, List.take_take, min_eq_left (by omega), List.drop_take,
      show 8 * (k + 1) - 8 = 8 * k by omega, wordsOf_take k]
theorem wordsOf_length (b : Bytes) : (wordsOf b).length = (b.length + 7) / 8 := Refine.Aggregate.Math.Check.length_wordsOf b

end Refine.Flat203.Reg
