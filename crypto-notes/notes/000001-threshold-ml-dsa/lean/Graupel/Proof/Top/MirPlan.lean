import Graupel.Proof.Top.Plan
import Graupel.Proof.TwoWholeWideMoreStream
open Common.Hop Graupel.Proof
/-! # Graupel: the simulation, from a bound on the game in which the store keeps the draws

The game below the layer toWide runs the real box of seals. The store runs the same steps with the streams of the
shares in a table of their own, and this gives the adversary no more. So it is enough to bound
the ideal game by the whole chain of layers over the store. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Game Layer)
open Graupel.Proof.Two.Whole
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- All layers over the store and its table of streams. -/
def stored : Game (Given E) (Moves F T N) (Forgery types) :=
  (toWide F T N C).comp ((Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output).comp
    ((store caps (rosters E T N C) (links F T N C) 0 (fun a _ _ => a) Up.Held.forging).comp
      (streams' (setup E T N C) true)))

theorem wide_ge (A : Given E → Prog (Move (scheme F T N)) (Moves F T N) (Forgery types)) : (stored F T N C).chance A ≤ (wideGame F T N C).chance ((toWide F T N C).run A) := by
  rw [stored, chance_comp, chance_comp, chance_comp, wideGame, Wide.game,
    chance_comp, composes]
  exact (Moment.renames.1 ..).symm.trans_le (streamed ..)

theorem mirrors_of (h : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N), T ≤ N → N ≤ 128 →
    #C < T → (ideal F T N .opened C true).chance A ≤ (stored F T N C).chance A + 2 ^ (-1248 : ℝ)) : Mirrors := by
  intro E F T N C A a b c
  have h1 := h E F T N C A a b c
  have h2 := wide_ge F T N C A
  linarith
end Graupel
