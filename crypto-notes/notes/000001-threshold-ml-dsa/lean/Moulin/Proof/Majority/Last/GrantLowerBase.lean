import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Grant.MiddleWalk
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
open Moulin.Proof.Taken.Grant
noncomputable section
namespace Moulin.Proof.Last.Grant
open Classical Shared.Games Common
open Moulin.Proof.Taken.Grant (Path)
variable {Q Q' N β γ σ : Type} {R : Q → Type}

theorem path_all {S S' : Q → Prop} {p : Coin.Prog Q R β} {P} {H : N → Prop} {P' : N → β → Prop} (h : Taken.Grant.Path S p P)
    (h' : ∀ i, H i → Taken.Grant.Path S' p (P' i)) : Taken.Grant.Path S p fun b => P b ∧ ∀ i, H i → P' i b := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | coin q k ih => exact fun b => ih b (h b) fun i e => h' i e b
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) fun i e => (h' i e).2 r⟩

end Moulin.Proof.Last.Grant
