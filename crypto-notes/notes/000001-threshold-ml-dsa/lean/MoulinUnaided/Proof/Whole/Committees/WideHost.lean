import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Protocol
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.Committees.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open Moulin.Proof.Box (X)
variable {G : Box.Setup}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

abbrev strung (y : Option Piece) : Act (CrsLayer.upper (ProtocolLayer.face G)) := .move (.base (.inr y))
end MoulinUnaided.Whole.Committees.Solvers
