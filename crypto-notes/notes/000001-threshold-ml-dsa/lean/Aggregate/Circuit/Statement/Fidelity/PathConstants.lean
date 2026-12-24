import Aggregate.Circuit.Statement.Fidelity.Limbs
/-! # The words of the Cantor basis

This module lists the 64 words of the Cantor basis of the field K, defined in section 1 of specs/aggregate-proof-system.md. It starts from cb_63 =
0x9dc338f8399031b4 and applies cb_(i-1) = cb_i^2 + cb_i, which ends at cb_0 = 1.
It needs only multiplication and addition in K, so the list can be computed directly. -/

namespace Aggregate.Iop.Fidelity.Paths

/-- The words cb_0 to cb_63 of the Cantor basis, as natural numbers, with index i at position i. Entry i applies the map z
to `kmul z z ^^^ z` (that is, z^2 + z in K) 63 - i times to the word 0x9dc338f8399031b4. -/
def cantor : List Nat := (List.range 64).map fun i =>
  (Nat.repeat (fun z => kmul z z ^^^ z) (63 - i) (0x9dc338f8399031b4 : UInt64)).toNat

end Aggregate.Iop.Fidelity.Paths
