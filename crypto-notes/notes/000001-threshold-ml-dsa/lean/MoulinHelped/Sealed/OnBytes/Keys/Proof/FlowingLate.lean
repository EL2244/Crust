import MoulinHelped.Sealed.OnBytes.Keys.Proof.FlowingEarly
/-! # The private cells get their last names, and changed streams are the true table plus a difference -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Flow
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
  | side (z : At G) | streams (rk : Dig) (a b : Party G) | wide (y : Dig) | first (h : Option (Handle G)) (rid : Dig) (p : Pr G)
  | sure (h : Option (Handle G)) (rid : Dig) (a b : Party G) | off (h : Option (Handle G)) (rid : Dig) (a b : Party G) | own (i : Party G) (u : Source) (th : Dig)
  | lane (h : Option (Handle G)) (v : Dig) (p : Pr G) | slip (h : Option (Handle G)) (v : Dig) (p : Pr G)
def Sided (b : Book G) : At G → Prop
  | .inl (.inr (.run h rid p)) => b.names.lookup (rid, p) ≠ some h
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
theorem shift_law {A : Type} [AddCommGroup A] [Fintype A] (f : A) : (unif A).map (f + ·) = unif A := by
  ext y
  refine (PMF.map_apply ..).trans ((tsum_eq_single (y - f) fun x u => if_neg fun e => u ?_).trans ((if_pos (add_sub_cancel f y).symm).trans ?_))
  · rw [e, add_sub_cancel_left]
  · simp only [unif, PMF.uniformOfFintype_apply]
end MoulinHelped.Sealed.OnBytes.Keys.Flow
