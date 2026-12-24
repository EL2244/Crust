import Moulin.Proof.Chain.Unroll
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Whole.Coins.Marking
import MoulinUnaided.Whole.Pairwise.Prf
open Moulin.Proof.Unroll MoulinUnaided.Whole
noncomputable section
namespace Moulin.Proof.Late
open Classical Shared.Games Common MoulinUnaided.Box Moulin.Proof.Unroll
open Moulin.Engine
open _root_.Common (Layer Game Nothing)
open Common.Hop (Weigh)
variable {α β γ I Q U : Type} {R : Q → Type}

theorem marks_none {ι L Z : Type} {V : Z → Type} {q : Prog (Empty ⊕ Z) (Two Nothing V) β} {g : β → γ} {p' : Draws.Keyed ι L V γ}
    (h : Draws.Marks (g <$> q) p') {n} (w : Weigh (fun _ => false) 1 q n) {d : Z → Bool} (u : Law.Calls (Sum.elim (fun _ => true) d) q 0) :
    Law.Calls (Sum.elim (fun _ => true) d) p' 0 := by
  induction q generalizing n p' with
  | ret b => cases h; trivial
  | draw p f ih => exact w.elim
  | ask y f ih =>
    rcases y with e | z
    · exact e.elim
    · cases h with
      | ask _ h => exact ⟨u.1, fun r => Law.calls_mono (ih r (h r) (w.2 r) (Law.calls_mono (u.2 r) (Nat.sub_le ..))) (by omega)⟩
theorem small_marked {ι L : Type} {Γ : Game I R α} (m : Draws.Marking ι L Γ) {o c} (p : Γ.Profile o (fun _ => false) c)
    (h : Unroll.Small Γ o (fun _ => false) U) : Unroll.Small m.solver o (fun _ => false) U := by
  refine Small.comp (o' := fun _ => false) (fun x s hx => ?_) (small_none _ _)
  obtain ⟨q, a, w⟩ := p x s hx
  exact marks_none (a ▸ m.marks.2.1 x s) (w 1) (Law.calls_map.1 (a ▸ h x s hx))
end Moulin.Proof.Late
