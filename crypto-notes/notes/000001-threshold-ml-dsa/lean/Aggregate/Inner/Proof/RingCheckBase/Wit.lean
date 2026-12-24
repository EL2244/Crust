import Aggregate.Inner.Statement.Slots
open Aggregate.Iop.Decode


open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

def spare (j : ℕ) : BitVec 64 :=
  let b := (j - 7168) / 16
  if b < 25 then 0
  else if b < 61 then
    (if (b - 25) % 6 < 4 then 0xFFFFFFFFFFFFFFFF else if (b - 25) % 6 = 4 then 0 else 0xAAAAAAAAAAAAAAAA)
  else if b = 61 then 0xFFFFFFFFFFFFFFFF else if b = 62 then 0x3333333333333333 else 0

theorem spare_y : ∀ k < 6, ∀ u < 256, yv (blk spare) k u = 8380416 := by decide +kernel

theorem zero_slot : ∀ u < 256, (∀ k < 6, yv (blk fun _ => 0) k u = 0) ∧
    bits (blk fun _ => 0) 252 4 u = 0 := by decide +kernel

end Aggregate.Iop.Inner.FrontProof
