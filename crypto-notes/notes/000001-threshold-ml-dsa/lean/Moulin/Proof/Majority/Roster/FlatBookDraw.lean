import Moulin.Proof.Majority.Roster.FlatBookBase
import MoulinUnaided.Layout.Join
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Piece)
open Moulin.Engine.Maj.Sides (renum Renames)
variable {G : Setup}
variable (y : Moulin.Engine.Task (eng G))
def hands : Bool := y.kind matches .hand ..
end MoulinUnaided.Whole.Marking
