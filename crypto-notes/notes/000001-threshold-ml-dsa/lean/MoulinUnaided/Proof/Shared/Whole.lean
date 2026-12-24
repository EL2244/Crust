import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Protocol
open Moulin.Proof.Box MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Parts.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply naming)
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends)
open Moulin.Proof.Chain (toOne toCore toSis)
open Moulin.Proof.Box (X)
variable {G : Box.Setup}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

abbrev up (z : Ora) : Join.Ask G := .up ⟨.ora z, trivial⟩
abbrev act (z : Ora) : Act (CrsLayer.upper (ProtocolLayer.face G)) := .move (.base (.inl (up z)))

end MoulinUnaided.Whole.Parts.Wide
