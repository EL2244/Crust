import Moulin.Game
import Fips.Verify
/-! The game of Moulin/Game, where the adversary names with each command one machine of a family. -/
namespace Bridge
open Threshold Threshold.Moulin Skel
open E2E (Y)

/-- The chance of a win. The machine m₀ gives the public parts of stores. -/
noncomputable def played {Ξ σ : Type} (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) (W : Num → Com)
    (verify : Bytes → Bytes → Bytes → Orc (Option Bool)) (A : Prog (Cmd XQ × Ξ) Ans Forgery) : Rat :=
  (((A.via (fun w c => step (m c.2) W w c.1) (start σ)).bind fun r => won m₀ W r.2 verify r.1).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- Each draw has mass 1. -/
def Whole {Q A α : Type} : Prog Q A α → Prop
  | .ret _ => True
  | .ask _ k => ∀ y, Whole (k y)
  | .coin d k => d.mass = 1 ∧ ∀ b, Whole (k b)
/-- The machines of the family show the same public parts, and their draws have mass 1. -/
def Family {Ξ σ : Type} (m₀ : Machine XQ σ) (m : Ξ → Machine XQ σ) : Prop :=
  ∀ ξ, (m ξ).view = m₀.view ∧ ∀ e s x, Whole ((m ξ).exec e s x)

end Bridge
