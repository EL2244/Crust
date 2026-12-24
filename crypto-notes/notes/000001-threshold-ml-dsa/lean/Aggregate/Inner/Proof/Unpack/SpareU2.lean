import Aggregate.Circuit.Proof.Slot.Sound
import Aggregate.Inner.Proof.Unpack.SpareData

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode.Spare

theorem u2_0 : ((u2.drop 0).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_1 : ((u2.drop 1).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_2 : ((u2.drop 2).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_3 : ((u2.drop 3).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_4 : ((u2.drop 4).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_5 : ((u2.drop 5).take 1).all (fun u => unitB u z) = true := by decide +kernel
theorem u2_6 : ((u2.drop 6).take 1).all (fun u => unitB u z) = true := by decide +kernel

theorem u2_split : u2 = (u2.drop 0).take 1 ++ (u2.drop 1).take 1 ++ (u2.drop 2).take 1 ++ (u2.drop 3).take 1 ++
    (u2.drop 4).take 1 ++ (u2.drop 5).take 1 ++ (u2.drop 6).take 1 := by
  have h := u2_length
  generalize u2 = l at h
  match l, h with
  | [_, _, _, _, _, _, _], _ => rfl

theorem u2_ok : u2.all (fun u => unitB u z) = true := by
  rw [u2_split]
  simp only [List.all_append, u2_0, u2_1, u2_2, u2_3, u2_4, u2_5, u2_6, Bool.and_self]

end Aggregate.Iop.Decode.Spare
