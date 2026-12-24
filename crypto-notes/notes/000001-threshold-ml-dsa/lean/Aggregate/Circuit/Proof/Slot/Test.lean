import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Proof.Encoding.Bits
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot.Test

open Aggregate.Circuit.Rounds.Circ

def msg (len : ℕ) : List Octet := (List.range len).map fun i => ⟨(7 * i + 3) % 256, Nat.mod_lt _ (by norm_num)⟩

end Aggregate.Circuit.Rounds.Circ.Slot.Test
