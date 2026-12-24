import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.TopWideAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Channels.LateFullBase
noncomputable section
namespace MoulinUnaided.Whole.Committees.Ring
open Classical Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Whole.BaseView (Can)
open Common.Hop (raise)
open Common (Nothing)
open Moulin.Proof.Box (X)
variable {α β : Type}

theorem can_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {ν ν'} {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {a}
    (h : Can ν' (raise (right (V₀ := V₀) p)) a) : Can ν (raise p) a := by
  suffices e : raise (right (V₀ := V₀) p) = (raise p).via fun z => call (R := Two V₀ V) (Sum.inr z) from
    Moulin.Proof.Real.Wide.can_via (ν' := ν') (τ := fun z => call (R := Two V₀ V) (Sum.inr z)) (fun _ _ => trivial) (e ▸ h)
  clear h
  induction p with
  | ret b => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y f ih => rcases y with y | y; exacts [y.elim, congrArg (Prog.ask _) (funext ih)]

end MoulinUnaided.Whole.Committees.Ring
