import MoulinMajority.Sealed.Proof.Top
import MoulinMajority.Sealed.Proof.TablesTop
import MoulinMajority.Sealed.Proof.World
import MoulinMajority.Sealed.Proof.GuardTop
import MoulinMajority.Sealed.Proof.NodesLog
import MoulinMajority.Sealed.Proof.Names
import MoulinMajority.Sealed.Proof.SealsTop
import MoulinMajority.Sealed.Proof.Settle
/-! # Seven steps of the proof, beside the step from the machines to the books -/
namespace MoulinMajority.Sealed
theorem eight (c : ToBooks) : AllSteps := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, c, Naming.toNames, toGame⟩
end MoulinMajority.Sealed
