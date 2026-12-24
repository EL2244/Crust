import MoulinHelped.Sealed.OnBytes.Proof.Top
import MoulinHelped.Sealed.OnBytes.Proof.TablesTop
import MoulinHelped.Sealed.OnBytes.Proof.World
import MoulinHelped.Sealed.OnBytes.Proof.GuardTop
import MoulinHelped.Sealed.OnBytes.Proof.NodesLog
import MoulinHelped.Sealed.OnBytes.Proof.Names
import MoulinHelped.Sealed.OnBytes.Proof.SealsTop
import MoulinHelped.Sealed.OnBytes.Proof.Settle
import MoulinHelped.Sealed.OnBytes.Proof.VeilTop
/-! # Eight steps of the proof, beside the step from the machines to the books -/
namespace MoulinHelped.Sealed.OnBytes
theorem nine (c : ToBooks) : Nine := ⟨opens, toTables, toLogged, toGuarded, Seal.toShut, Veil.toVeiled, c, Naming.toNames, toGame⟩
end MoulinHelped.Sealed.OnBytes
