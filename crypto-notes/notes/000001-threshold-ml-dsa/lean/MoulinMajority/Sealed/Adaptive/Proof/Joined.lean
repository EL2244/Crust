import MoulinMajority.Sealed.Adaptive.Proof.TopSecret
import MoulinMajority.Sealed.Adaptive.Proof.WorldOpens
import MoulinMajority.Sealed.Adaptive.Proof.TablesTop
import MoulinMajority.Sealed.Adaptive.Proof.NodesLog
import MoulinMajority.Sealed.Adaptive.Proof.GuardTop
import MoulinMajority.Sealed.Adaptive.Proof.SealsTop
import MoulinMajority.Sealed.Adaptive.Proof.CoreTop
import MoulinMajority.Sealed.Adaptive.Proof.Names
import MoulinMajority.Sealed.Adaptive.Proof.Settle
/-! # The eight steps of the proof -/
namespace MoulinMajority.Adaptive.Sealed
theorem allSteps : AllSteps := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, Core.toBooks, Naming.toNames, toGame⟩
end MoulinMajority.Adaptive.Sealed
