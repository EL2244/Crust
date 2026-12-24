import Graupel.Proof.Strong.UpCount
import Graupel.Turns.Keys.Proof.Tokens.Mus
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
/-! # After key generation, the strong forms with tokens: the calls of the goal beyond -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (leaves_then)
open Graupel.Marked.Up (calls_mapM')
variable {Q σ N : Type} {R : Q → Type} {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)

def isStep : Event (Whole.scheme F Z) → Bool | .step .. => true | _ => false
/-- The number of steps in the log. -/
def steps (w : Log (Whole.scheme F Z)) : ℕ := w.events.countP (isStep F Z)
theorem calls_twice {c : Q → Bool} {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 1) (pk m) :
    Law.Calls c (digest hash pk m) 2 :=
  calls_add (n := 1) (m := 1) (h _) fun _ => calls_add (n := 1) (m := 0) (h _) fun _ => calls_pure _
section
variable {c : Crew.Oracle → Bool} {j : ℕ} (few : ∀ rid a i u, (c (.inl (.wCommit rid a i u))).toNat ≤ j)
include few
theorem calls_picked (l w h msg) : Law.Calls c (picked F Z l w h msg) (2 + 56 * (128 * j + 32) * steps F Z w) := by
  let c' : Call E → Bool | .oracle z => c (.inl z) | _ => false
  have one (B μ A rid x u a) : Law.Calls c' (pointOf (E := E) B μ A rid x u a) (128 * j + 32) := by
    refine calls_add (Law.calls_map.2 (calls_each fun i => calls_ite (Law.calls_map.2 (calls_call _ (few ..))) (calls_pure _)))
      fun y => ?_
    cases y
    · exact calls_pure _
    · exact calls_add (n := 16 * 1) (m := 16 * 1 + 0) (calls_each fun _ => calls_one _) fun _ =>
        calls_add (calls_each fun _ => Law.calls_map.2 (calls_one _)) fun _ => calls_pure _
  refine Law.calls_mono (calls_via (c := c') (k := 1) (calls_add (calls_twice (fun _ => calls_one _) ..) fun μ =>
    Law.calls_map.2 (calls_mapM' (P := isStep F Z) (k := 56 * (128 * j + 32)) (fun e => ?_) _)) ?_) (one_mul _).le
  swap; · rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _]
  split
  swap; · exact calls_pure _
  next i run u _ _ =>
  rw [show (isStep F Z _).toNat = 1 from rfl, mul_one]
  rcases openedAt F Z w i run with _ | ⟨S, m, rid, view, A⟩
  · exact calls_pure _
  show Law.Calls c' ((bodiesOf F Z w i rid).elim _ _) _
  cases bodiesOf F Z w i rid
  · exact calls_pure _
  · exact Law.calls_map.2 (calls_each fun a => calls_ite (one ..) (calls_pure _))
/-- The goal, where c marks calls of oracles and a commitment to w counts at most j. -/
theorem calls_beyond (l f g) : Law.Calls c (beyond F Z l f g)
    (4 + 56 * (128 * j + 32) * steps F Z g.log + 2 * g.log.events.length) :=
  calls_le (calls_twice (fun _ => calls_one _) ..) (fun _ => calls_add (calls_picked F Z few ..) fun _ =>
    calls_add (m := 0) (calls_le (m := 0) (Whole.Mu.calls_list (fun _ => Law.calls_map.2 (calls_twice (fun _ => calls_one _) ..)) _)
      (fun _ => calls_pure _) (Nat.mul_le_mul_left 2 (List.length_filterMap_le _ g.log.events))) fun _ => calls_pure _) (by omega)
end
/-- A move adds at most one event. -/
theorem hosted_grows (ora act) (note : Noting _ N) (x s) :
    Leaves (fun y => steps F Z y.2.2.2.1.2.1.log ≤ steps F Z s.2.2.1.2.1.log + 1 ∧
      y.2.2.2.1.2.1.log.events.length ≤ s.2.2.1.2.1.log.events.length + 1)
      ((WithTokens.dealt F Z C).hosted o (Whole.hosting F Z (R := R) (σ := σ) ora act) note (fun _ u => u) x s) := by
  obtain ⟨t, b, ⟨κ, g, u⟩, l⟩ := s
  rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
  any_goals first | exact ⟨Nat.le_succ _, Nat.le_succ _⟩ | exact fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩
  refine leaves_then (leaves_then (P := fun y => steps F Z y.2.1.log ≤ steps F Z g.log + 1 ∧
    y.2.1.log.events.length ≤ g.log.events.length + 1) ?_ fun _ => id) fun _ => id
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩
  · rw [Whole.hosting_step]
    split_ifs
    exacts [leaves_map _ fun _ => ⟨(List.countP_cons_of_pos rfl).le, le_rfl⟩, ⟨Nat.le_succ _, Nat.le_succ _⟩]
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · exact x.elim
theorem begun_empty (ora : (z : Whole.Oracle) → Prog Q R z.Ans) (u : σ) :
    Leaves (fun y => steps F Z y.2.2.2.1.2.1.log = 0 ∧ y.2.2.2.1.2.1.log.events.length ≤ 128)
      ((WithTokens.dealt F Z C).begun (N := N) C ora u) :=
  Out.leaves_mono (WithTokens.Barred.leaves_begun ora u) fun _ ⟨_, _, h, e⟩ =>
    ⟨by simp [e, steps, h.1, isStep], by simpa [e, h.1] using Finset.card_le_univ C⟩
end Graupel.Turns.Keys.Strong.Tokens
