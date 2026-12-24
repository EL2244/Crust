import Block.Engine.Proof.Party
import Block.Engine.Statement.Network
open Common Common.Coin Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin (F)
export Moulin.Engine (Ask.gauss M PrM)
open Classical Finset
variable {G : Setup} {α Q' : Type} {R : Q' → Type}

/-- A later game as programs of the engine's kind. -/
structure Upper (F : Face G) where
  (σ : Type) (init : M (F.I × σ)) (answer : (x : F.Q) → σ → M (F.R x × σ))
  (enter : F.W → Outputs G → σ → M (Option F.T × σ))

variable (H : Bytes → Out)

variable (F : Face G)
variable {F} (ρ : Rules G) (s : Crs G) (μ : Mode F)

/-- An adversary, which gets the input of the later game and the common string. -/
abbrev Adv (F : Face G) (α : Type) := F.I → Crs G → Coin.Prog (Move F) Move.Reply α
/-- The adversary with the runs of honest parties. -/
def runs (𝒜 : Adv F α) (i : F.I) : Mid F (α × World G) := (𝒜 i s).serve (answer ρ s μ) ⟨[], [], [], []⟩
variable (U : Upper F)
/-- How the later game answers the runs. A draw is exact or from the table sampler. -/
def around : (x : Top F) → U.σ → M (x.Reply F × U.σ)
  | .base x, w => U.answer x w
  | .draw exact l, w => (·, w) <$> if exact then Coin.call (Ask.gauss l.aim.1 l.aim.2) else l.built
  | .enter v e, w => U.enter v e w
/-- Starts the later game, and runs `p` on it. -/
def Upper.play (p : F.I → Mid F α) : M (α × U.σ) := do let (i, w) ← U.init; (p i).serve (around U) w
/-- The probability of an event on the adversary's output and the last state of the later game. -/
def chance (𝒜 : Adv F α) (event : α → U.σ → Prop) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play (runs ρ s (real ρ s) 𝒜)
  pure (decide (event f w))
end MoulinBlock.Engine
