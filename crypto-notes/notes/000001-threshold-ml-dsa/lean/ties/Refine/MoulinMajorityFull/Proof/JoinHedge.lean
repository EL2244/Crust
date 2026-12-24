import Refine.MoulinMajorityFull.Proof.JoinBase
open Common
namespace Refine.MoulinMajorityFull
open Shared.Games
variable {α : Type} (X : Tables)

theorem next_done_hedge (p : Prog Query Query.Ans α) : ∀ (h : Host) (made : List Answer) (out left : Option (Option Bytes)) {a l' h₁},
    next X p ⟨[], some h, made, out, left, false⟩ = .done a l' → l'.host = some h₁ → h₁.hedge = h.hedge := by
  induction p with
  | ret a => intro h made out left a l' h₁ e u; cases e; cases u; rfl
  | draw p k ih => intro h made out left; exact ih _ h made out left
  | ask q k ih =>
    intro h made out left a l' h₁ e u
    cases q with
    | fn g => exact ih _ h made out left e u
    | ora z => exact ih _ h made out left e u
    | trade m => cases e
    | leave m => exact ih () h made out (some m) e u
    | spent => cases e
    | fresh pu => exact (ih _ (h.aim pu).fresh.2 _ out left e u).trans (by unfold Host.fresh; dsimp only; split <;> rfl)
    | lacks a => exact ih _ h _ out left e u
    | create a x => exact (ih _ (h.create a x).2 _ out left e u).trans (by unfold Host.create; split <;> rfl)
    | filled b => exact (ih _ (if b then h.fail else h) _ out left e u).trans (by cases b <;> rfl)
    | dec ct => exact ih _ h _ out left e u
end Refine.MoulinMajorityFull
