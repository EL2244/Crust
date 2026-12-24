import MoulinMajority.Sealed.Keys.Proof.Bound
import MoulinMajority.Sealed.Keys.Proof.World
import MoulinMajority.Sealed.Keys.Proof.Tables
import MoulinMajority.Sealed.Keys.Proof.NodesLog
import MoulinMajority.Sealed.Keys.Proof.GuardTop
import MoulinMajority.Sealed.Keys.Proof.Flowing
import MoulinMajority.Sealed.Keys.Proof.SealsTop
import MoulinMajority.Sealed.Keys.Proof.Names
import MoulinMajority.Sealed.Keys.Proof.Settle
/-! # The steps, joined -/
namespace MoulinMajority.Sealed.Keys
theorem nine (b : ToBooks) : Nine := ⟨opens, toTables, toLogged, toGuarded, Flow.toFlowing, Seal.toShut, b, Naming.toNames, toGame⟩
end MoulinMajority.Sealed.Keys
