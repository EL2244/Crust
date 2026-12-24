import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TopSecret
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldOpens
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesTop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NodesLog
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.GuardTop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsTop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreTop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Names
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Settle
/-! # The eight steps of the proof -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes
theorem allSteps : AllSteps := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, Core.toBooks, Naming.toNames, toGame⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
