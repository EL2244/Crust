import MoulinMajority.Sealed.Adaptive.Keys.Proof.Top
import MoulinMajority.Sealed.Adaptive.Keys.Proof.WorldOpens
import MoulinMajority.Sealed.Adaptive.Keys.Proof.RingTop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.RingFair
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Tables
import MoulinMajority.Sealed.Adaptive.Keys.Proof.NodesLog
import MoulinMajority.Sealed.Adaptive.Keys.Proof.GuardTop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Flowing
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Cleaned
import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsTop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreTop
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Names
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Settle
/-! # The twelve steps of the proof -/
namespace MoulinMajority.Adaptive.Sealed.Keys
theorem allSteps : AllSteps :=
  ⟨opens, toRing, ringIsFair, toTables, toLogged, toGuarded, Flow.toFlowing, toCleaned, Seal.toShut, Core.toBooks, Naming.toNames, toGame⟩
end MoulinMajority.Adaptive.Sealed.Keys
