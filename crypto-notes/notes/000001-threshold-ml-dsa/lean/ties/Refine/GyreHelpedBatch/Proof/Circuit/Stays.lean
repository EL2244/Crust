import Refine.GyreHelpedBatch.Statement.Outputs
import Refine.GyreHelpedBatch.Proof.Circuit.Tools
/-! # What the making of shows leaves alone -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Aeneas.Std.WP

/-- `P` holds of what the call returns, if it returns. -/
def If {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ r, m = ok r → P r
namespace If
variable {α β γ δ : Type} {m : Result α} {k : α → Result β} {P P' : α → Prop} {Q : β → Prop}
theorem of (c : m ⦃ P ⦄) : If m P := fun r e => by rw [e] at c; exact (spec_ok r).1 c
theorem done {x : α} (h : P x) : If (ok x) P := .of ((spec_ok x).2 h)
theorem bind (h : ∀ a, m = ok a → If (k a) Q) : If (m >>= k) Q := fun r e => by
  induction m using Result.cases with
  | ret a => exact h a rfl r (by simpa using e)
  | div => simp at e
  | vis => simp at e
theorem skip (h : ∀ a, If (k a) Q) : If (m >>= k) Q := bind fun a _ => h a
theorem next (a : If m P) (h : ∀ x, P x → If (k x) Q) : If (m >>= k) Q := bind fun x e => h x (a x e)
theorem skip2 {m : Result (α × γ)} {k : α → γ → Result β} (h : ∀ a b, If (k a b) Q) : If (m >>= Std.uncurry k) Q :=
  skip fun x => h x.1 x.2
theorem next2 {m : Result (α × γ)} {P} {k : α → γ → Result β} (a : If m P) (h : ∀ a b, P (a, b) → If (k a b) Q) :
    If (m >>= Std.uncurry k) Q := a.next fun x c => h x.1 x.2 c
theorem mono (a : If m P) (h : ∀ x, P x → P' x) : If m P' := fun r e => h r (a r e)
/-- A loop keeps `I`, and what it returns meets `post`. -/
theorem loop (body : α → Result (ControlFlow α β)) (I : α → Prop) (post : β → Prop)
    (hs : ∀ s, I s → If (body s) fun r => match r with | .cont s' => I s' | .done y => post y) (s : α) (h0 : I s) :
    If (loop body s) post := fun y e => by
  have : ∀ s, I s ∧ Std.loop body s = ok y → dspec (Std.loop body s) post := by
    refine loop.fixpoint_induct body (fun L => ∀ s, I s ∧ Std.loop body s = ok y → dspec (L s) post)
      (Lean.Order.admissible_pi_apply (fun s x => I s ∧ Std.loop body s = ok y → dspec x post) fun s =>
        Lean.Order.admissible_pi _ fun _ => dspec_admissible _) fun L ih s ⟨hs', e⟩ => ?_
    rw [loop.eq_def] at e
    beta_reduce
    induction c : body s using Result.cases with
    | ret r =>
      rw [c, bind_ok] at e
      have := hs s hs' r c
      rw [bind_ok]
      cases r with
      | cont x => exact ih x ⟨this, e⟩
      | done x => exact .ret this
    | div => simp [c] at e
    | vis => simp [c] at e
  have := this s ⟨h0, e⟩
  rwa [e, dspec_ok] at this
theorem both (a : If m P) (b : If m P') : If m fun x => P x ∧ P' x := fun r e => ⟨a r e, b r e⟩
theorem fails {e} : If (fail e) P := fun _ h => by simp at h
theorem out (a : If m P) {r} (e : m = ok r) : P r := a r e
end If
attribute [irreducible] If
theorem ok_eq {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := (If.done (P := (a = ·)) rfl).out h

variable {a x : circuit.Attempts}
theorem stays_push (h : Stays a x) (v s d) : If (x.push v s d) fun r => Stays a r.1 := by
  unfold circuit.Attempts.push
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_store (h : Stays a x) (d p) : If (x.store d p) (Stays a) := by
  unfold circuit.Attempts.store
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_keep (h : Stays a x) (v s d) : If (x.keep_sum v s d) fun r => Stays a r.1 := by
  unfold circuit.Attempts.keep_sum
  split
  · exact .skip fun _ => .next (stays_store h ..) fun _ h => .done h
  · exact stays_push h ..
theorem sq0 (h : Stays a x) (it f) : If (circuit.Attempts.squares_loop0 it x f) fun r => Stays a r.1 := by
  unfold circuit.Attempts.squares_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem sq1 (h : Stays a x) (it f) : If (circuit.Attempts.squares_loop1 it x f) fun r => Stays a r.1 := by
  unfold circuit.Attempts.squares_loop1
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop1.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem sq2 (h : Stays a x) (it f) : If (circuit.Attempts.squares_loop2 it x f) fun r => Stays a r.1 := by
  unfold circuit.Attempts.squares_loop2
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop2.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem sq3 (h : Stays a x) (it v) : If (circuit.Attempts.squares_loop3 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.squares_loop3
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop3.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem sq4 (h : Stays a x) (it v) : If (circuit.Attempts.squares_loop4 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.squares_loop4
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop4.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem sq5 (h : Stays a x) (it f v) : If (circuit.Attempts.squares_loop5 it x f v) fun r => Stays a r.2.1 := by
  unfold circuit.Attempts.squares_loop5
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.squares_loop5.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem cu0 (h : Stays a x) (it v) : If (circuit.Attempts.cubes_loop0 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.cubes_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.cubes_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem cu1 (h : Stays a x) (it v) : If (circuit.Attempts.cubes_loop1 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.cubes_loop1
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.cubes_loop1.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem cu2 (h : Stays a x) (it k v) : If (circuit.Attempts.cubes_loop2 it x k v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.cubes_loop2
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.cubes_loop2.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ti1 (h : Stays a x) (it v j) : If (circuit.Attempts.impl.times_loop0_loop0 it x v j) fun r => Stays a r.1 := by
  unfold circuit.Attempts.impl.times_loop0_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.impl.times_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ti0 (h : Stays a x) (it v) : If (circuit.Attempts.impl.times_loop0 it x v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.impl.times_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.impl.times_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (ti1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem ra0 (h : Stays a x) (it v) : If (circuit.Attempts.range_loop it x v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.range_loop
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.range_loop.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem va00 (h : Stays a x) (it c v) : If (circuit.Attempts.values_loop0_loop0 it x c v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.values_loop0_loop0
  refine If.loop _ (fun s => Stays a x) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.values_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem va10 (h : Stays a x) (it c v) : If (circuit.Attempts.values_loop1_loop0 it x c v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.values_loop1_loop0
  refine If.loop _ (fun s => Stays a x) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.values_loop1_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem va0 (h : Stays a x) (it v) : If (circuit.Attempts.values_loop0 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.values_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.values_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (va00 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem va1 (h : Stays a x) (it v) : If (circuit.Attempts.values_loop1 it x v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.values_loop1
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.values_loop1.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (va10 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem va2 (h : Stays a x) (it v) : If (circuit.Attempts.values_loop2 it x v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.values_loop2
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.values_loop2.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem od0 (h : Stays a x) (it ay c v) : If (circuit.Attempts.open_d_loop0 it x ay c v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.open_d_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.open_d_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem fo0 (h : Stays a x) (it g v) : If (circuit.Attempts.forms_loop it x g v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.forms_loop
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.forms_loop.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem te0 (h : Stays a x) (it g v) : If (circuit.Attempts.tests_loop it x g v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.tests_loop
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.tests_loop.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem di1 (h : Stays a x) (it j v) : If (circuit.Attempts.digits_loop0_loop0 it x j v) fun r => Stays a r.1 := by
  unfold circuit.Attempts.digits_loop0_loop0
  refine If.loop _ (fun s => Stays a x) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.digits_loop0_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem di0 (h : Stays a x) (it w v) : If (circuit.Attempts.digits_loop0 it x w v) fun r => Stays a r.2 := by
  unfold circuit.Attempts.digits_loop0
  refine If.loop _ (fun s => Stays a s.2.1) _ ?_ _ h
  intro s h
  unfold circuit.Attempts.digits_loop0.body
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (di1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_push (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_keep (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_squares (h : Stays a x) (f) : If (circuit.Attempts.squares x f) fun r => Stays a r.2.1 := by
  unfold circuit.Attempts.squares
  repeat' first
    | exact If.done (by assumption)
    | exact sq5 (by assumption) ..
    | refine If.next2 (sq0 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (sq1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (sq2 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (sq3 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (sq4 (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_cubes (h : Stays a x)  : If (circuit.Attempts.cubes x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.cubes
  repeat' first
    | exact If.done (by assumption)
    | exact cu2 (by assumption) ..
    | refine If.next2 (cu0 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (cu1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_times (h : Stays a x)  : If (circuit.Attempts.impl.times x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.impl.times
  repeat' first
    | exact If.done (by assumption)
    | exact ti0 (by assumption) ..
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_range (h : Stays a x)  : If (circuit.Attempts.range x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.range
  repeat' first
    | exact If.done (by assumption)
    | exact ra0 (by assumption) ..
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_values (h : Stays a x)  : If (circuit.Attempts.values x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.values
  repeat' first
    | exact If.done (by assumption)
    | exact va2 (by assumption) ..
    | refine If.next2 (va0 (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (va1 (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_open_d (h : Stays a x)  : If (circuit.Attempts.open_d x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.open_d
  repeat' first
    | exact If.done (by assumption)
    | refine If.next2 (od0 (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_forms (h : Stays a x) (g) : If (circuit.Attempts.forms x g) fun r => Stays a r.2 := by
  unfold circuit.Attempts.forms
  repeat' first
    | exact If.done (by assumption)
    | exact fo0 (by assumption) ..
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_tests (h : Stays a x) (g) : If (circuit.Attempts.tests x g) fun r => Stays a r.2 := by
  unfold circuit.Attempts.tests
  repeat' first
    | exact If.done (by assumption)
    | exact te0 (by assumption) ..
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_digits (h : Stays a x)  : If (circuit.Attempts.digits x ) fun r => Stays a r.2 := by
  unfold circuit.Attempts.digits
  repeat' first
    | exact If.done (by assumption)
    | exact di0 (by assumption) ..
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
theorem stays_build (h : Stays a x) (f) : If (circuit.Attempts.build x f) fun r => Stays a r.2.1 := by
  unfold circuit.Attempts.build
  repeat' first
    | exact If.done (by assumption)
    | exact stays_squares (by assumption) ..
    | refine If.next2 (stays_cubes (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_times (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_range (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_values (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_open_d (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_forms (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_tests (by assumption) ..) fun _ _ _ => ?_
    | refine If.next2 (stays_digits (by assumption) ..) fun _ _ _ => ?_
    | refine If.skip2 fun _ _ => ?_
    | refine If.skip fun _ => ?_
    | split
end Refine.GyreHelpedBatch.Attempt
