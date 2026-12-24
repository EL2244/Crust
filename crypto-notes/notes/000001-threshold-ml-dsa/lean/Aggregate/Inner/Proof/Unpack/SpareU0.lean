import Aggregate.Inner.Proof.Unpack.SpareData

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode.Spare

theorem u0_ok : (u0 m).all (fun u => unitB u z) = true := by decide +kernel
theorem u1_ok : unitB (u1 m) z = true := by decide +kernel
theorem u3_ok : u3.all (fun u => unitB u z) = true := by decide +kernel

end Aggregate.Iop.Decode.Spare
