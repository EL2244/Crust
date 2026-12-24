import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.Base
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {α β : Type} [AddCommMonoid β]

def addAt (h : ℕ → β) (k : ℕ) (l : List (α × β)) : List (α × β) := (l.zipIdx k).map fun y => (y.1.1, y.1.2 + h y.2)

theorem addAt_cons (h : ℕ → β) (k : ℕ) (x : α × β) (l : List (α × β)) :
    addAt h k (x :: l) = (x.1, x.2 + h k) :: addAt h (k + 1) l := by simp [addAt, List.zipIdx_cons]
theorem addAt_fst (h : ℕ → β) (k : ℕ) (l : List (α × β)) : (addAt h k l).map Prod.fst = l.map Prod.fst := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rw [addAt_cons, List.map_cons, List.map_cons, ih]
theorem addAt_lookup [BEq α] [LawfulBEq α] (h : ℕ → β) (k : ℕ) (l : List (α × β)) (a : α) :
    (addAt h k l).lookup a = (l.lookup a).map (· + h (k + (l.map Prod.fst).idxOf a)) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih =>
    rw [addAt_cons]
    by_cases e : a = x.1
    · subst e; simp [List.lookup]
    · have : (a == x.1) = false := beq_false_of_ne e
      simp only [List.lookup, this, ih, List.map_cons, List.idxOf_cons]
      have h2 : (x.1 == a) = false := beq_false_of_ne (Ne.symm e)
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext y; congr 2; omega

theorem addAt_append (h : ℕ → β) (k : ℕ) (l : List (α × β)) (x : α × β) :
    addAt h k (l ++ [x]) = addAt h k l ++ [(x.1, x.2 + h (k + l.length))] := by
  induction l generalizing k with
  | nil => simp [addAt]
  | cons y l ih => rw [List.cons_append, addAt_cons, addAt_cons, ih, List.length_cons]; simp [Nat.add_assoc, Nat.add_comm 1]

theorem addAt_take_countP' (q : α × β → Bool) (hq : ∀ x y : α × β, x.1 = y.1 → q x = q y) (h : ℕ → β) (k n : ℕ)
    (l : List (α × β)) : ((addAt h k l).take n).countP q = (l.take n).countP q := by
  induction l generalizing n k with
  | nil => simp [addAt]
  | cons x l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [addAt_cons, List.take_succ_cons, List.take_succ_cons, List.countP_cons, List.countP_cons, ih,
        hq (x.1, x.2 + h k) x rfl]
end MoulinMajority
