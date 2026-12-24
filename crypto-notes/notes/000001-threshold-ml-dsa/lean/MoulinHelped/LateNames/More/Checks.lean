import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
/-! # The two games -/
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}
theorem bind_congr_leaves {Q : Type} {R : Q → Type} {β γ : Type} (P : β → Prop) (f g : β → Prog Q R γ) (h : ∀ b, P b → f b = g b) :
    ∀ p : Prog Q R β, Leaves P p → p.bind f = p.bind g
  | .ret a, l => h a l
  | .draw p k, l => by simp only [Prog.bind]; congr; funext b; exact bind_congr_leaves P f g h _ (l b)
  | .ask x k, l => by simp only [Prog.bind]; congr; funext b; exact bind_congr_leaves P f g h _ (l b)
theorem serve_eq_early (last : α → State G → X Bool) : ∀ (A : Prog (Move G) Move.Reply α) (z : GameState G), EarlyOn last A z →
    A.serve (gameLate last).host z = A.serve (gameProbed last).host z
  | .ret _, _, _ => rfl
  | .draw p k, z, h => by simp only [Prog.serve]; congr; funext b; exact serve_eq_early last _ _ (h b)
  | .ask x k, z, h => by
    have e : (gameLate last).host x z = (gameProbed last).host x z := by
      show Hop.lower (hostLate _ x z) = Hop.lower (host _ x z)
      rw [same_when_early G _ _ x z h.1]
    simp only [Prog.serve]
    rw [e]
    exact bind_congr_leaves _ _ _ (fun r hr => serve_eq_early last _ _ hr) _ h.2
theorem same_chance (last : α → State G → X Bool) (A : Adversary G α) (h : EarlyOn last (A ()) GameState.init) :
    (gameLate last).chance A = (gameProbed last).chance A := by
  unfold Game.chance Layer.run
  have := serve_eq_early last (A ()) GameState.init h
  show Common.odds (aside _ (((A ()).serve (gameLate last).host GameState.init) >>= _)) = Common.odds (aside _ (((A ()).serve (gameProbed last).host GameState.init) >>= _))
  rw [this]; rfl
theorem same_honest (G : Setup) (α : Type) (last : α → State G → X Bool) (h : G.corrupt = ∅) : gameLate last = gameProbed last := by
  have e : hostLate (G := G) (modeProbed realHooks fun _ _ _ => pure 0) = host (modeProbed realHooks fun _ _ _ => pure 0) := by
    funext x z
    refine same_when_early G _ _ x z ?_
    cases x with
    | reply c r p => exact fun a _ _ _ => by funext j; simp [renamed, h]
    | _ => trivial
  unfold gameLate gameProbed; rw [e]
end MoulinHelped.LateNames
