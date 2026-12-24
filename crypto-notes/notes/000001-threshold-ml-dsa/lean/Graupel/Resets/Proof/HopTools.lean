import Graupel.Adaptive.Whole.Proof.HopTools
import Graupel.Resets.Proof.Natural
/-! # Graupel under copies: the routines of the games on single attempts, under a judgement -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}
attribute [local irreducible] Common.each

section
variable {j : Judge R R'} {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
include less
theorem still_due (P : Setting E) {stream : Stem × Digest → Prog Q R (Digest × Rounded)} {stream'}
    (hs : ∀ z, j.Still T 0 (stream z) (stream' z)) (s) (m : Memory E) (kept tid L pieces) :
    j.Still T 0 (m.due P s stream kept tid L pieces) (m.due P s stream' kept tid L pieces) := by
  unfold Memory.due
  split; · exact .pure less _
  split; · exact .pure less _
  exact .ite (.map _ (.each0 less fun _ => .ite (.behind less hs s _ _) (.pure less _))) (.pure less _)
attribute [local irreducible] Gate.State.send in
theorem still_late {cell : Gate.Cell → Prog Q R Opener} {cell'} (h : ∀ z, j.Still T 0 (cell z) (cell' z)) (x s) :
    j.Still T 0 (Shifted.lateHost cell x s) (Shifted.lateHost cell' x s) := by
  cases x <;> simp only [Shifted.lateHost]
  exacts [.map _ (.ask less h s _ _ _ _), .map _ (.send less h s _ _ _ _), .pure less _]
theorem still_answer {value : Gate.Edge → Prog Q R Key} {value'} (hv : ∀ z, j.Still T 0 (value z) (value' z))
    {mask : Shifted.Point → Prog Q R Opener} {mask'} (hm : ∀ z, j.Still T 0 (mask z) (mask' z)) (x) :
    j.Still T 0 (Shifted.answer value mask x) (Shifted.answer value' mask' x) := by
  cases x
  · exact hm _
  · exact (Still.each0 less fun _ => .ite (.map _ (hv _)) (.pure less _)).bind (c' := 0) fun _ =>
      (Still.each0 less fun _ => .ite (.map _ (hv _)) (.pure less _)).bind (c' := 0) fun _ =>
      (Still.each0 less fun _ => .ite (.map _ (hm _)) (.pure less _)).map _
  · exact .pure less _
end
section
variable {α σ : Type} {w : Q → ℕ} {c : ℕ} {v : View}
/-- A count that reads no state. -/
theorem count_moves {p : σ → Prog Q R (α × σ)} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Moves (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, rfl, l⟩
theorem count_goes {p : σ → Prog Q R σ} (h : ∀ s, (countJudge w).Still (· ≤ ·) c (p s) (p s)) :
    Goes (countJudge w) (fun k _ _ _ n => k ≤ n) v c p p := fun _ s _ _ r => count_any (h s) r fun a _ l => ⟨a, l⟩
end

variable {j : Judge (Two R Table'.Ans) (Two R' Table'.Ans)} {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
  (P : Setting E) (κ : Dealt) (place : ∀ z, j.Still T 0 (table (.place z)) (table (.place z)))
  (pad : ∀ z, j.Still T 0 (table (.pad z)) (table (.pad z)))
include place in
theorem still_read (z) : j.Still T 0 (read z) (read z) := place z
include less pad
theorem still_padOf (x i) : j.Still T 0 (padOf P x i) (padOf P x i) := (Still.among less pad _ _ _).map _
include place
theorem still_telling (y) : j.Still T 0 (telling P κ y) (telling P κ y) :=
  (Still.value P.toSetting (still_read place) _ _).bind (c' := 0) fun _ => (still_padOf less P pad _ _).map _
theorem still_veiled (u) : j.Still T 0 (veiled P κ u) (veiled P κ u) :=
  (Still.nonce less P.toSetting (still_read place) _ _).bind (c' := 0) fun _ => (still_padOf less P pad _ _).map _
theorem still_closing {u : ℕ} {up : (z : Top) → Prog _ (Two R Table'.Ans) (z.Ans engine)} {up'} (hu : ∀ z, j.Still T u (up z) (up' z))
    (y v' l') : j.Still T (6 * u) (closing P κ up y v' l') (closing P κ up' y v' l') :=
  Still.mono less (c := 0 + 0 + (5 * u + 2 * 0) + 0 + (u + 4 * 0))
    ((Still.response less P.toSetting (still_read place) hu _ _ _ _).bind fun _ => (still_padOf less P pad _ _).bind fun _ =>
      (Still.lock less P.toSetting (still_read place) hu _ _ _ _).bind fun _ => (still_padOf less P pad _ _).bind fun _ => .pure less _) (by omega)
end Graupel.Resets.Wide
