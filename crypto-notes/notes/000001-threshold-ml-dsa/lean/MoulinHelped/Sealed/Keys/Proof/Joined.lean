import MoulinHelped.Sealed.Keys.Proof.Bound
import MoulinHelped.Sealed.Keys.Proof.World
import MoulinHelped.Sealed.Keys.Proof.Tables
import MoulinHelped.Sealed.Keys.Proof.NodesLog
import MoulinHelped.Sealed.Keys.Proof.GuardTop
import MoulinHelped.Sealed.Keys.Proof.Flowing
import MoulinHelped.Sealed.Keys.Proof.SealsTop
import MoulinHelped.Sealed.Keys.Proof.VeilTop
import MoulinHelped.Sealed.Keys.Proof.Names
import MoulinHelped.Sealed.Keys.Proof.Settle
/-! # The steps, joined -/
namespace MoulinHelped.Sealed.Keys
theorem ten (b : ToBooks) : Ten := ⟨opens, toTables, toLogged, toGuarded, Flow.toFlowing, Seal.toShut, Veil.toVeiled, b, Naming.toNames, toGame⟩
end MoulinHelped.Sealed.Keys
