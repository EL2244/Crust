import Ml87.Glaze.Game.Statement.EngineParts
import Ml87.Glaze.MoulinUnaided.Bytes.Tested.Statement
-- A copy of `Glaze.Game.OnCalls.Statement` over the definitions of this folder.
/-! # Glaze on real messages: the term for collisions at single calls of the hash

The bounds on real messages hold the term `onWhole`, a collision of the hash on whole tasks and replies of the model, once, through `cost`. For a digest that skips the count of a batch or the fields that a round does not use, as the
specified one does, this term is 1 for a network that varies them (`Needed` in `Game/Bytes/Statement`, for the count). Here the digest has the build of the specified one (`Format`), and the parties test the form of
each task, list of nonces and reply. Then the term is at most `onCalls`, a collision between two inputs of single calls of `h`. Its solver runs the game as that of `onWhole` does, and differs in the
last step alone. `MoulinUnaided/Bytes/Tested/Statement` has the definitions and what is left out, the name of the group in the task among it. -/
noncomputable section
namespace Glaze.Game.OnCalls
open Moulin.Engine (Face After)
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Bytes

/-- **On real messages**, for each network in form, and so for each network behind the test. -/
def Wire : Prop := Formatted fun G Φ _ _ V h => ∀ α (F : Face G) ρ (K : After F α) (A : Attacker F Φ α),
  ((∀ x, (moves V.writing).InForm (A x)) → onWhole K (OnWire.openGame ρ K A) ≤ onCalls K V h (OnWire.openGame ρ K A)) ∧
  ∀ x, (moves V.writing).InForm (behind V.writing A x)
/-- **By parts**, also for the network that draws the pad of the key step. -/
def Parts : Prop := Formatted fun G Φ _ _ V h => ∀ α (F : Face G) ρ (K : After F α) (A : Asker F Φ α),
  ((∀ x, (moves V.writing).beside.InForm (A x)) → onWhole K (OnParts.openGame ρ K A) ≤ onCalls K V h (OnParts.openGame ρ K A) ∧
    ∀ (Ψ : Wider Φ) x, (moves V.writing).beside.InForm (drawingParts Ψ A x)) ∧ ∀ x, (moves V.writing).beside.InForm (behindParts V.writing A x)
end Glaze.Game.OnCalls
