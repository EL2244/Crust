import Graupel.Turns.Whole.Proof.Streamed
import Graupel.Turns.Whole.Proof.TopPlan
open Common.Hop Graupel.Proof
/-! Graupel with tokens: the simulation, from a bound on the game in which the store keeps the draws. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- All layers over the store and its table of streams. -/
def stored : Game (Given E) (Moves F Z) (Forgery types) :=
  (toWide F Z C).comp ((Wide.Tokens.watch (rosters E Z C) caps).comp
    ((Wide.Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output).comp
      ((Wide.Tokens.store caps (rosters E Z C) (links F Z C) 0 (fun a _ _ => a) LastMessage.valid).comp
        (streams' (setup E Z C) true))))

theorem wide_ge (A : Given E → Prog (Move (scheme F Z)) (Moves F Z) (Forgery types)) :
    (stored F Z C).chance A ≤ (wideGame F Z C).chance (watched F Z C A) := by
  rw [stored, chance_comp, chance_comp, chance_comp, chance_comp, wideGame, Wide.Tokens.game, chance_comp, composes]
  exact (Hop.Moment.renames.1 ..).symm.trans_le (Wide.Tokens.streamed ..)

theorem mirrors_of (h : Always fun _ F Z C A => (ideal F Z C true).chance A ≤ (stored F Z C).chance A + 2 ^ (-1248 : ℝ)) :
    Mirrors := by
  intro E F Z C A a b
  have h1 := h E F Z C A a b
  have h2 := wide_ge F Z C A
  dsimp only at h1 ⊢
  linarith
end Graupel.Turns.Whole.Mirror
