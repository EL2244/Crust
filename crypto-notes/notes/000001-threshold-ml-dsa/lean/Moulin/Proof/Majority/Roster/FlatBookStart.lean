import Moulin.Proof.Majority.Roster.FlatBookAims
import Moulin.Proof.Majority.Roster.FlatBookDraw
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Piece)
open Moulin.Engine.Maj (Act Move Digest Echo Common Private)
open Moulin.Engine.Maj.Sides (renum Renames)
open Moulin.Engine.Maj.Com (Reply number opening own)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits piece)
variable {G : Setup}
open Moulin.Engine.Maj (answer real)
open Moulin.Engine.Maj.Com (Pledge)
variable {j : Party G} {y : Moulin.Engine.Task (eng G)}
theorem leads_renum (n) : isFirstHonest j (renum y n) ↔ isFirstHonest j y := by simp only [isFirstHonest, renum_old, renum_to]
theorem hands_renum (n) : hands (renum y n) = hands y := by rcases y with ⟨_ | _ | _⟩ <;> rfl
end MoulinUnaided.Whole.Marking
