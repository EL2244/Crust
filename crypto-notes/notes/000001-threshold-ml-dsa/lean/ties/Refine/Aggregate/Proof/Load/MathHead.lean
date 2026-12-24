import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Outer.Statement.Bytes
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Packed.Test
open Aggregate.Iop.MessageClaim Aggregate.Reader

namespace Refine.Aggregate.Packed

open Aggregate.Iop

def toU8 (b : Fin 256) : UInt8 := UInt8.ofNat b.val

theorem leNat_sum (c : List (Fin 256)) :
    leNat (c.map toU8) = ∑ i ∈ Finset.range c.length, (c.getD i 0).val * 256 ^ i := by
  induction c with
  | nil => simp [leNat]
  | cons b l ih =>
    rw [List.map_cons, leNat, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, Nat.add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [pow_succ]; ring
    · simp [toU8]

theorem leNat_lt (l : List UInt8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons b l ih =>
    have := b.toNat_lt
    rw [leNat, List.length_cons, pow_succ]
    omega

theorem leWords_eq (n : ℕ) (b : List (Fin 256)) (h : 8 * n ≤ b.length) :
    leWords n (b.map toU8) = ((wordsOf b).map Fin.val).take n := by
  induction n generalizing b with
  | zero => simp [leWords]
  | succ n ih =>
    obtain _ | ⟨x, l⟩ := b
    · simp at h
    have := ih ((x :: l).drop 8) (by rw [List.length_drop]; omega)
    simp only [wordsOf] at this ⊢
    rw [leWords, ← List.map_take, ← List.map_drop, this, chunks8]
    simp only [List.map_cons (l := chunks8 _), List.map_cons (l := List.map _ (chunks8 _)),
      List.take_succ_cons]
    congr 1
    have lt := leNat_lt (((x :: l).take 8).map toU8)
    rw [List.length_map, List.length_take, min_eq_left (by omega)] at lt
    rw [leWord, ← leNat_sum]
    exact (Nat.mod_eq_of_lt (lt.trans_eq (by norm_num))).symm

structure HeadIs (p : Pinned) (w : List ℕ) : Prop where
  mu : w.getD 3 0 = p.stack.1
  m : w.getD 4 0 = p.stack.2.1
  lty : w.getD 5 0 = p.stack.2.2
  one : w.getD 6 0 = 1
  kind : (w.drop 8).take (w.getD 7 0) = paramWords p.kind
  code : w.getD (8 + w.getD 7 0) 0 = 2

end Refine.Aggregate.Packed
