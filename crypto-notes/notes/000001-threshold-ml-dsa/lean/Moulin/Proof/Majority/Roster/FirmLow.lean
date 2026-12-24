import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Majority.Roster.FirmPlan
import Moulin.Proof.Signer.U.GPlan
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
open MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Taken.Firm
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open Moulin.Engine.Maj hiding Claim
open MoulinUnaided.Whole.SeedLayer (marks pulled)
open MoulinUnaided.Whole.KeyStore (Store entire)
open Moulin.Proof.FirmUp (Book Plea verdict)
open _root_.Common (Gains Sends)
open Moulin.Proof.Box (X)
attribute [local irreducible] layoutOf placing Game.chance Layer.run
structure Firms : Prop where
  (lifted : Lifted) (carried : Carried) (boxed : Boxed) (backed : Backed) (sim : FirmUp.Simulated) (clash : FirmUp.Clash)
  (box : Firm.Bound)
end Moulin.Proof.Taken.Firm
