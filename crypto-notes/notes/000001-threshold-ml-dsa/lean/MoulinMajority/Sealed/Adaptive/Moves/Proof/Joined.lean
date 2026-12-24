import MoulinMajority.Sealed.Adaptive.Moves.Proof.Top
import MoulinMajority.Sealed.Adaptive.Moves.Proof.WorldOpens
import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingTop
import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingFair
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Rare
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Tables
import MoulinMajority.Sealed.Adaptive.Moves.Proof.NodesLog
import MoulinMajority.Sealed.Adaptive.Moves.Proof.GuardTop
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Flowing
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Cleaned
import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsTop
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTop
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Names
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Settle
/-! # The thirteen steps of the proof -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
theorem allSteps : AllSteps :=
  ⟨opens, rare, toRing, ringIsFair, toTables, toLogged, toGuarded, Flow.toFlowing, toCleaned, Seal.toShut, Core.toBooks, Naming.toNames, toGame⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
