import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.End.AimFlow
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Commit.Relaxed
import MoulinUnaided.Whole.StrongWin
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine.Maj hiding Claim
open MoulinUnaided.Whole.SeedLayer (marks pulled)
open Moulin.Proof.FirmUp (Book Plea)
open _root_.Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup}
attribute [local irreducible] layoutOf placing Game.chance Layer.run

theorem unmarked (b : Bool) (l) : CheckKeys.Unmarked fun o (s : State G) => verdict b o s l := fun o _ _ _ => by cases o <;> rfl

end MoulinUnaided.Whole.StrongWin
