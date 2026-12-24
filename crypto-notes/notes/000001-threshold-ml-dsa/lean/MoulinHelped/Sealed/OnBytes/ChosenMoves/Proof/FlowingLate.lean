import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.FlowingEarly
/-! # The private cells get their last names, and changed streams are the true table plus a difference -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

inductive Second (G : Setup)
  | side (z : At G) | streams (rk : Dig) (n : Labels G) | wide (y : Dig) | first (h : Option (Handle G)) (rid : Dig) (p : Pr G)
  | sure (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G))
  | off (h : Option (Handle G)) (rid : Dig) (a b : Party G) (R : Finset (Party G)) | own (i : Party G) (u : Source) (th : Dig)
  | lane (h : Option (Handle G)) (v : Dig) (p : Pr G) | slip (h : Option (Handle G)) (v : Dig) (p : Pr G)
def Sided (b : Book G) : At G → Prop
  | .inl (.inr (.run h rid p n)) => n = rising h ∅ p → b.names.lookup (rid, p) ≠ some h
  | .inl (.inl (.key ..)) | .inl (.inr (.flow ..)) | .inl (.inr (.off ..)) | .inl (.inr (.source ..))
  | .inl (.inl (.pad ..)) | .inl (.inr (.pad ..)) | .inl (.inr (.slip ..)) => False
  | z => boxed z = false
theorem lookup_more {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a a' : A) (y : B) : (l ++ [(a, y)]).lookup a' = (l.lookup a').or (if a' = a then some y else none) := by
  rw [List.lookup_append]; congr 1; by_cases c : a' = a
  exacts [by simp [List.lookup_cons, c], by simp [List.lookup_cons, c, beq_false_of_ne c]]
theorem lookup_cases {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a a' : A) (y : B) :
    (l ++ [(a, y)]).lookup a' = l.lookup a' ∨ l.lookup a' = none ∧ a' = a ∧ (l ++ [(a, y)]).lookup a' = some y := by
  rw [lookup_more]; cases l.lookup a' <;> by_cases c : a' = a <;> simp [c]
theorem lookup_some {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (a : A) (y : B) : (l ++ [(a, y)]).lookup a ≠ none := by
  rw [lookup_more]; cases l.lookup a <;> simp
theorem pair_cases {a b a' b' : Party G} (e : pairOf a b = pairOf a' b') : a = a' ∧ b = b' ∨ a = b' ∧ b = a' := by
  unfold pairOf at e
  obtain ⟨x, y⟩ := Prod.mk.inj e
  rcases le_total a b with u | u <;> rcases le_total a' b' with w | w <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, u, w] at x y <;> simp [x, y]
/-- The pair and the numbers give the direction. -/
theorem ends_eq {h : Option (Handle G)} {R R' : Finset (Party G)} {a b a' b' : Party G} (e : pairOf a b = pairOf a' b') (n : nums h R a b = nums h R' a' b') :
    a = a' ∧ b = b' := by
  refine (pair_cases e).elim id fun ⟨x, y⟩ => ?_
  subst x y
  by_cases c : a = b
  exacts [⟨c, c.symm⟩, (nums_swap c n).elim]
theorem proper_pair {h : Option (Handle G)} {R : Finset (Party G)} {a b : Party G} : Proper h R (pairOf a b).1 (pairOf a b).2 ↔ Proper h R a b := by
  have e : pairOf (pairOf a b).1 (pairOf a b).2 = pairOf a b := by unfold pairOf; simp
  obtain ⟨x, y⟩ | ⟨x, y⟩ := pair_cases e <;> rw [x, y]
  exact ⟨Proper.symm, Proper.symm⟩
/-- The labels of a pad and those of a run key with its stream fix each other. -/
theorem marks_iff {h : Option (Handle G)} {R R' : Finset (Party G)} {a b : Party G} :
    marks h R a b = marks h R' a b ↔ rising h R (pairOf a b) = rising h R' (pairOf a b) ∧ nums h R a b = nums h R' a b := by
  have e : pairOf (pairOf a b).1 (pairOf a b).2 = pairOf a b := by unfold pairOf; simp
  have w (S : Finset (Party G)) : (if S = ∅ then 0 else 2 ^ 16 : ℕ) = 0 ∨ (if S = ∅ then 0 else 2 ^ 16 : ℕ) = 65536 := by split_ifs <;> simp
  have d (S : Finset (Party G)) (j) : number S j = G.point j ∨ number S j = G.point j + 128 := by unfold number; split_ifs <;> simp
  have s (S : Finset (Party G)) : Proper h S b a ↔ Proper h S a b := ⟨Proper.symm, Proper.symm⟩
  have w₁ := w R; have w₂ := w R'; have d₁ := d R a; have d₂ := d R b; have d₃ := d R' a; have d₄ := d R' b
  unfold rising marks nums
  dsimp only
  generalize (if R = ∅ then 0 else 2 ^ 16 : ℕ) = u at *; generalize (if R' = ∅ then 0 else 2 ^ 16 : ℕ) = u' at *
  obtain ⟨x, y⟩ | ⟨x, y⟩ := pair_cases e <;> rw [x, y] <;> simp only [s] <;> by_cases p : Proper h R a b <;> by_cases q : Proper h R' a b <;>
    simp only [p, q, true_and, false_and, if_true, if_false, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, and_self] <;>
    split_ifs <;> simp only [Prod.mk.injEq, Sum.inl.injEq] <;> omega
theorem shift_law {A : Type} [AddCommGroup A] [Fintype A] (f : A) : (unif A).map (f + ·) = unif A := by
  ext y
  refine (PMF.map_apply ..).trans ((tsum_eq_single (y - f) fun x u => if_neg fun e => u ?_).trans ((if_pos (add_sub_cancel f y).symm).trans ?_))
  · rw [e, add_sub_cancel_left]
  · simp only [unif, PMF.uniformOfFintype_apply]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
