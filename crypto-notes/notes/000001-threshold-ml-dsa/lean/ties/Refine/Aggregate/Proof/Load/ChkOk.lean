import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Context
import Refine.Aggregate.Proof.Table.MathPoints

namespace Refine.Aggregate.Packed

open Aggregate.Iop Refine.Aggregate.Terms

def payloadOf (x : ℕ × ℕ × ℕ) : ℕ := x.2.2 * (x.1 - x.2.1 + 2 ^ x.2.1 / 64 + 7)

end Refine.Aggregate.Packed
