import Refine.Aggregate.Proof.Check.MathEntry
import Refine.Aggregate.Proof.Check.MathOpen
open Aggregate.Reader

open Finset Aggregate.Iop Aggregate.Iop.Entries Aggregate.Iop.KeyLists Aggregate.Iop.CompileOuter Aggregate.Iop.Compile

namespace Refine.Aggregate.Math.Check

theorem entryOf_eq (b : Bytes) :
    entryOf b = entryFrom (b.headD 0).val (b.tail.map Fin.val) := by
  have e : ∀ i, (b.tail.map Fin.val).getD i 0 = (b.tail.getD i 0).val := fun i =>
    List.getD_map (f := Fin.val) (d := (0 : Fin 256)) ..
  simp only [entryOf, entryFrom, bitSet, e, List.length_map]

theorem chunk_eq {α : Type} (b : List α) {e k c : ℕ} (hc : c < k) :
    (((b.drop 1).take (k * e)).drop (c * e)).take e = (b.drop (1 + c * e)).take e := by
  have : c * e + e ≤ k * e := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  rw [List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]

end Refine.Aggregate.Math.Check
