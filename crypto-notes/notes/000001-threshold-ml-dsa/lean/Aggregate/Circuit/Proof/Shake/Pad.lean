import Aggregate.Circuit.Proof.Gates.Linear
import Aggregate.Circuit.Proof.Shake.Bytes
import Aggregate.Circuit.Statement.Sponge

namespace Aggregate.Circuit.Rounds.Shake

open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ

theorem laneOf_getLsbD_past (bs : List Octet) (l i : ℕ) (h : bs.length ≤ 8 * l + i / 8) :
    (laneOf bs l).getLsbD i = false := by
  by_cases hi : i < 64
  · rw [laneOf_getLsbD _ _ _ hi, List.getD_eq_default _ _ h]; simp
  · simp [laneOf, BitVec.getLsbD_ofFnLE, hi]

theorem getD_set_of_lt {α : Type} (l : List α) (i : ℕ) (a d : α) (hi : i < l.length) (j : ℕ) :
    (l.set i a).getD j d = if j = i then a else l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [List.getD_eq_getElem?_getD]

theorem bv_ofNat_31 (s i : ℕ) (hs : s + 5 ≤ 64) (hi : i < 64) :
    (BitVec.ofNat 64 (0x1f * 2 ^ s)).getLsbD i = (decide (s ≤ i) && decide (i < s + 5)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, show (0x1f : ℕ) = 2 ^ 5 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : s ≤ i
  · simp only [hi, h1, decide_true, Bool.true_and]
    exact decide_eq_decide.2 (by omega)
  · simp [h1]

theorem bv_ofNat_63 (i : ℕ) (hi : i < 64) : (BitVec.ofNat 64 (2 ^ 63)).getLsbD i = decide (i = 63) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  exact decide_eq_decide.2 (by omega)

def lv (lanes : List WordExpr) (z : ℕ → W) (j : ℕ) : W :=
  if j < lanes.length then (lanes.getD j (kc 0)).eval z else 0#64

theorem padL_getD (lanes : List WordExpr) (L : ℕ) (z : ℕ → W) (hle : lanes.length ≤ (L / 136 + 1) * 17)
    (j : ℕ) (hj : j < (L / 136 + 1) * 17) :
    ((padL lanes L).getD j (kc 0)).eval z =
      ((if j = L / 8 then lv lanes z j &&& low (8 * (L % 8)) else lv lanes z j) ^^^
        (if j = L / 8 then BitVec.ofNat 64 (0x1f * 2 ^ (8 * (L % 8))) else 0#64)) ^^^
        (if j = (L / 136 + 1) * 17 - 1 then BitVec.ofNat 64 (2 ^ 63) else 0#64) := by
  have h8 : L / 8 < (L / 136 + 1) * 17 := by omega
  have hlen0 : (lanes ++ List.replicate ((L / 136 + 1) * 17 - lanes.length) (kc 0)).length =
      (L / 136 + 1) * 17 := by rw [List.length_append, List.length_replicate]; omega
  have hl0 : ∀ j, ((lanes ++ List.replicate ((L / 136 + 1) * 17 - lanes.length) (kc 0)).getD j (kc 0)).eval z =
      lv lanes z j := by
    intro j
    unfold lv
    split_ifs with hj'
    · rw [List.getD_append _ _ _ _ hj']
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      by_cases hr : j - lanes.length < (L / 136 + 1) * 17 - lanes.length
      · rw [List.getD_replicate _ hr, eval_kc]; rfl
      · rw [List.getD_eq_default _ _ (by simp; omega), eval_kc]; rfl
  unfold padL
  simp only []
  rw [getD_set_of_lt _ _ _ _ (by rw [List.length_set, hlen0]; omega)]
  by_cases hjn : j = (L / 136 + 1) * 17 - 1
  · rw [if_pos hjn, if_pos hjn, eval_xor, eval_kc, getD_set_of_lt _ _ _ _ (by rw [hlen0]; exact h8)]
    by_cases hj8 : (L / 136 + 1) * 17 - 1 = L / 8
    · rw [if_pos hj8, if_pos (hjn.trans hj8), if_pos (hjn.trans hj8), eval_xor, eval_mask, eval_kc,
        hl0, hjn, hj8]
    · rw [if_neg hj8, if_neg (fun h => hj8 (hjn ▸ h)), if_neg (fun h => hj8 (hjn ▸ h)), hl0, hjn,
        BitVec.xor_zero]
  · rw [if_neg hjn, if_neg hjn, BitVec.xor_zero, getD_set_of_lt _ _ _ _ (by rw [hlen0]; exact h8)]
    by_cases hj8 : j = L / 8
    · rw [if_pos hj8, if_pos hj8, if_pos hj8, eval_xor, eval_mask, eval_kc, hl0, hj8]
    · rw [if_neg hj8, if_neg hj8, if_neg hj8, hl0, BitVec.xor_zero]

theorem padL_eval (bs : List Octet) (lanes : List WordExpr) (z : ℕ → W)
    (hl : lanes.length = (bs.length + 7) / 8)
    (h : ∀ k < lanes.length, ∀ i < 64, 8 * k + i / 8 < bs.length →
      ((lanes.getD k (kc 0)).eval z).getLsbD i = (laneOf bs k).getLsbD i) :
    (padL lanes bs.length).length = 17 * nBlocks bs ∧
      ∀ j < 17 * nBlocks bs, ((padL lanes bs.length).getD j (kc 0)).eval z = laneOf (padBytes bs) j := by
  have hn : (bs.length / 136 + 1) * 17 = 17 * nBlocks bs := by unfold nBlocks; ring
  have hle : lanes.length ≤ (bs.length / 136 + 1) * 17 := by rw [hl]; omega
  refine ⟨?_, fun j hj => ?_⟩
  · unfold padL
    simp only [List.length_set, List.length_append, List.length_replicate]
    omega
  rw [padL_getD lanes _ z hle j (by omega), laneOf_padBytes]
  refine laneOf_ext fun i hi => ?_
  simp only [BitVec.getLsbD_xor]
  have c1 : (if j = bs.length / 8 then BitVec.ofNat 64 (0x1f * 2 ^ (8 * (bs.length % 8))) else 0#64).getLsbD i =
      (if j = bs.length / 8 then 0x1F#64 <<< (8 * (bs.length % 8)) else 0#64).getLsbD i := by
    split_ifs
    · rw [bv_ofNat_31 _ _ (by omega) hi, bv_0x1F_shift _ _ hi]
    · rfl
  have c2 : (if j = (bs.length / 136 + 1) * 17 - 1 then BitVec.ofNat 64 (2 ^ 63) else 0#64).getLsbD i =
      (if j + 1 = 17 * nBlocks bs then 0x80#64 <<< 56 else 0#64).getLsbD i := by
    by_cases hj1 : j = (bs.length / 136 + 1) * 17 - 1
    · rw [if_pos hj1, if_pos (by omega), bv_ofNat_63 _ hi, bv_0x80_shift _ hi]
    · rw [if_neg hj1, if_neg (by omega)]
  rw [c1, c2]
  congr 2
  unfold lv
  split_ifs with hj8 hjl hjl
  · rw [BitVec.getLsbD_and, getLsbD_low _ _ (by omega)]
    by_cases hi8 : i < 8 * (bs.length % 8)
    · rw [decide_eq_true hi8, Bool.and_true, h j hjl i hi (by omega)]
    · rw [decide_eq_false hi8, Bool.and_false, laneOf_getLsbD_past _ _ _ (by omega)]
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.false_and, laneOf_getLsbD_past _ _ _ (by omega)]
  · rw [h j hjl i hi (by omega)]
  · rw [BitVec.getLsbD_zero, laneOf_getLsbD_past _ _ _ (by omega)]

theorem leWord_getLsbD (c : List Octet) (hc : c.length ≤ 8) (i : ℕ) (hi : i < 64) :
    (leWord c).getLsbD i = (c.getD (i / 8) 0).val.testBit (i % 8) := by
  have key : ∀ (c : List Octet) (i : ℕ),
      (∑ k ∈ Finset.range c.length, (c.getD k 0).val * 256 ^ k).testBit i =
        (c.getD (i / 8) 0).val.testBit (i % 8) := by
    intro c
    induction c with
    | nil => intro i; simp
    | cons x c ih =>
      intro i
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      have e : ∑ k ∈ Finset.range c.length, (c.getD k 0).val * 256 ^ (k + 1) =
          2 ^ 8 * ∑ k ∈ Finset.range c.length, (c.getD k 0).val * 256 ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [e, Nat.testBit_two_pow_mul_add _ (lt_of_lt_of_eq x.isLt (by norm_num))]
      split_ifs with h8
      · have : i / 8 = 0 := by omega
        rw [this, List.getD_cons_zero, Nat.mod_eq_of_lt h8]
      · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ,
          show (i - 8) % 8 = i % 8 by omega]
  rw [leWord, BitVec.getLsbD_ofNat, key, decide_eq_true hi, Bool.true_and]

end Aggregate.Circuit.Rounds.Shake
