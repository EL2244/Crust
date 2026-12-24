import Aggregate.Circuit.Proof.Slot.Test
import Aggregate.Circuit.Proof.Slot.WitRnd
import Aggregate.Inner.Proof.Unpack.SpareSlotA
import Aggregate.Inner.Proof.Unpack.SpareSlotB

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode.Spare

def m : List Octet := Test.msg 37

def z : ℕ → W := ofLanes32 (slotA ++ slotB)

end Aggregate.Iop.Decode.Spare
