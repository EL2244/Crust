import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Protocol
open MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open Shared.Gauss (Key)
open _root_.Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}

abbrev inLine (G : Box.Setup) := CrsLayer.marks (F := ProtocolLayer.face G) Join.Ask.isOra
end MoulinUnaided.Whole.Parts.Sizes
