import Aggregate.Inner.Proof.Unpack.SpareCheck
open Aggregate.Iop.Decode

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot
open scoped Classical

namespace Aggregate.Iop.Inner.LiveWit

open Aggregate.Iop.Decode.Spare

theorem bits_zero {u x n : ℕ} (hu : u < 256) (h : x + n ≤ 100) : bits (blk z) x n u = 0 :=
  sum_eq_zero fun e he => by
    rw [(spare_ok.2.2 u hu).1 _ (by have := mem_range.1 he; omega), mul_zero]

end Aggregate.Iop.Inner.LiveWit
