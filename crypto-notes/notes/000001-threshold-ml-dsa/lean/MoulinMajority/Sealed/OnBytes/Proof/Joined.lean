import MoulinMajority.Sealed.OnBytes.Proof.Top
import MoulinMajority.Sealed.OnBytes.Proof.TablesTop
import MoulinMajority.Sealed.OnBytes.Proof.World
import MoulinMajority.Sealed.OnBytes.Proof.GuardTop
import MoulinMajority.Sealed.OnBytes.Proof.NodesLog
import MoulinMajority.Sealed.OnBytes.Proof.Names
import MoulinMajority.Sealed.OnBytes.Proof.SealsTop
import MoulinMajority.Sealed.OnBytes.Proof.Settle
/-! # Seven steps of the proof, beside the step from the machines to the books -/
namespace MoulinMajority.Sealed.OnBytes
theorem eight (c : ToBooks) : AllSteps := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, c, Naming.toNames, toGame⟩
end MoulinMajority.Sealed.OnBytes
