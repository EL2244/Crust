import Gyre.Async.Proof.Arith.RingKernel
import Gyre.Async.Proof.Arith.RingShort
import Gyre.Async.Proof.Arith.Slot
import Gyre.Async.Proof.Circuit.Ahead
import Gyre.Async.Proof.Circuit.Carry
import Gyre.Async.Proof.Circuit.ForwardSigns
import Gyre.Async.Proof.Circuit.PrepDist
open Gyre.Async.Arith Common

namespace Gyre.Async.Circuit

theorem prepared : PrepareDist := prepareDist bitDist slotDist carry
theorem stock_signs : Signs := signs prepared keyDist appScale scaleShort
theorem ahead : HopAhead := hopAhead prepared
theorem Witness.low_zero : low 0 = 0 := by funext i; simp [low_form, modpm]

end Gyre.Async.Circuit
