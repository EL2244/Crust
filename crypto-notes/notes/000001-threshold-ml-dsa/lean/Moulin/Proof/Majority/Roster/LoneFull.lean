import Moulin.Proof.Majority.Link.Full
import MoulinUnaided.Whole.Commit.CheckKeys
open MoulinUnaided.Whole.CheckKeys
noncomputable section
namespace Moulin.Proof.Strung.Lone.Full
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine.Maj (Rules)
open Moulin.Engine.Maj.Full (Side)
open Moulin.Engine.Maj.Dig (ridOf)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Setup}

def seats (z : Post G) (g : ℕ) : Finset (Party G) := z.2.2.2.w.1.runs[g]?.elim ∅ (·.parties)
def side (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) : Engine.Maj.Full.Side (MoulinUnaided.Whole.CheckLayer.face G) (Item G) Long (Vec 5 Fq) Long (Post G) :=
  { Real.Full.side pk with
    regate := fun P π z => let y := z.2.2.2.finalOn true P π; (y.1.getD fun _ => none, z.1, z.2.1, z.2.2.1, y.2)
    pads := fun z g L => z.2.2.2.pads (seats z g, g, L)
    repad := fun g L j π z => let y := z.2.2.2.sentOn (seats z g, g, L) j π; (((.quiet, y.1.2), []), z.1, z.2.1, z.2.2.1, y.2) }

end Moulin.Proof.Strung.Lone.Full
