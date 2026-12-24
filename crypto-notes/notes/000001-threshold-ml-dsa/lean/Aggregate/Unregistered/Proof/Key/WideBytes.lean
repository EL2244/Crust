import Aggregate.Unregistered.Statement.Key.WideDefs

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem byte_ext {a b : Octet} (h : ∀ j < 8, a.val.testBit j = b.val.testBit j) : a = b := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 8
  · exact h j hj
  · have ha : a.val < 2 ^ j := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ j by omega))
    have hb : b.val < 2 ^ j := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ j by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

theorem lanesBytes_laneOf (bs : List Octet) (n : ℕ) (h : 8 * n ≤ bs.length) :
    lanesBytes (Shake.laneOf bs) n = bs.take (8 * n) := by
  refine Shake.list_ext_getD 0 (by rw [lanesBytes_length, List.length_take]; omega) fun p hp => ?_
  rw [lanesBytes_length] at hp
  refine byte_ext fun j hj => ?_
  rw [lanesBytes_getD _ _ _ hp, Shake.wordBytes_testBit _ _ _ (by omega) hj,
    Shake.laneOf_getLsbD _ _ _ (by omega), List.getD_eq_getElem?_getD (l := List.take _ _),
    List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD,
    show 8 * (p / 8) + (8 * (p % 8) + j) / 8 = p by omega, show (8 * (p % 8) + j) % 8 = j by omega]

theorem bitsToInteger_sum : ∀ y : List Bool,
    bitsToInteger y = ∑ i ∈ Finset.range y.length, (y.getD i false).toNat * 2 ^ i
  | [] => by simp [bitsToInteger]
  | b :: y => by
    rw [List.length_cons, Finset.sum_range_succ', show bitsToInteger (b :: y) = 2 * bitsToInteger y + b.toNat from rfl,
      bitsToInteger_sum y, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem slice_getD {α : Type} (s : List α) (a n i : ℕ) (d : α) (hi : i < n) :
    (slice s a n).getD i d = s.getD (a + i) d := by
  rw [slice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem t1_bits (pk : List Octet) (hpk : pk.length = 1952) (k : Fin 6) (u : Fin 256) :
    (pkDecode pk).2 k u = ((∑ e ∈ Finset.range 10,
      ((bytesToBits pk).getD (256 + 10 * (256 * k.val + u.val) + e) false).toNat * 2 ^ e : ℕ) : ℤ) := by
  have hc : bitlen (2 ^ 10 - 1) = 10 := by decide
  have hk := k.isLt
  have hu := u.isLt
  have hl : (slice pk (32 + 320 * k.val) 320).length = 320 := slice_length _ _ _ (by omega)
  simp only [pkDecode, simpleBitUnpack, hc]
  rw [bitsToInteger_sum, slice_length _ _ _ (by rw [bytesToBits_length, hl]; omega)]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [slice_getD _ _ _ _ _ he, Shake.bytesToBits_getD, Shake.bytesToBits_getD, slice_getD _ _ _ _ _ (by omega),
    show 32 + 320 * k.val + (u.val * 10 + e) / 8 = (256 + 10 * (256 * k.val + u.val) + e) / 8 by omega,
    show (u.val * 10 + e) % 8 = (256 + 10 * (256 * k.val + u.val) + e) % 8 by omega]

theorem row_t1 (pk mu : List Octet) (k y e u : ℕ) (hk : k < 6) (hy : y < 4) (he : e < 10) (hu : u < 64) :
    (rowOf pk mu (4 + 40 * k + 10 * y + e)).getLsbD u =
      (bytesToBits pk).getD (256 + 10 * (256 * k + (64 * y + u)) + e) false := by
  rw [rowOf, if_pos (by omega), keyWord, if_neg (by omega), BitVec.getLsbD_ofFnLE, dif_pos hu]
  congr 1
  simp only
  omega

theorem row_rho (pk mu : List Octet) (i : ℕ) (hi : i < 4) : rowOf pk mu i = Shake.laneOf pk i := by
  rw [rowOf, if_pos (by omega), keyWord, if_pos hi]

theorem row_mu (pk mu : List Octet) (i : ℕ) : rowOf pk mu (244 + i) = Shake.laneOf mu i := by
  rw [rowOf, if_neg (by omega), Nat.add_sub_cancel_left]

theorem rho_bytes (pk : List Octet) (hpk : pk.length = 1952) : lanesBytes (Shake.laneOf pk) 4 = (pkDecode pk).1 := by
  rw [lanesBytes_laneOf _ _ (by omega)]
  simp [pkDecode, slice]

theorem mu_bytes (mu : List Octet) (hmu : mu.length = 64) : lanesBytes (Shake.laneOf mu) 8 = mu := by
  rw [lanesBytes_laneOf _ _ (by omega), List.take_of_length_le (by omega)]

end Aggregate.Circuit.Unregistered.Wide
