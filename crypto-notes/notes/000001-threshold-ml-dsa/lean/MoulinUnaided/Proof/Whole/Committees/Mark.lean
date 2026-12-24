import MoulinUnaided.Proof.Shared.Mark
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Act Top Move World Piece)
open MoulinUnaided.Engine.Shared (answer real noStr)
open MoulinUnaided.Whole.CrsLayer (upper oracles pledges layered Cell2 Written Supply)
open Moulin.Proof.Mark (plain coined outside Dithers)
open MoulinUnaided.Whole.Parts.Mark (Face around)
open Common (Layer Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α ι : Type}

namespace Mark

def members (c : Party G → Option ι) : Moulin.Engine.Top (Face G) → Party G → Option ι
  | .enter _ e, j => if j ∈ e.t.old then c j else none | _, _ => none

end Mark
end MoulinUnaided.Whole.Committees
