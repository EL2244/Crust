import MoulinHelped.Sealed.Proof.Top
import MoulinHelped.Sealed.Proof.TablesTop
import MoulinHelped.Sealed.Proof.World
import MoulinHelped.Sealed.Proof.GuardTop
import MoulinHelped.Sealed.Proof.NodesLog
import MoulinHelped.Sealed.Proof.Names
import MoulinHelped.Sealed.Proof.SealsTop
import MoulinHelped.Sealed.Proof.Settle
import MoulinHelped.Sealed.Proof.VeilTop
/-! # Eight steps of the proof, beside the step from the machines to the books -/
namespace MoulinHelped.Sealed
theorem nine (c : ToBooks) : Nine := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, Veil.toVeiled, c, Naming.toNames, toGame⟩
end MoulinHelped.Sealed
