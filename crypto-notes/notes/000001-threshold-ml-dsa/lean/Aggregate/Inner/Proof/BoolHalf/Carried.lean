import Aggregate.Inner.Proof.BoolHalf.Row
import Aggregate.Inner.Proof.Verifier.Sum

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

theorem sum_bits (g : ℕ → Bool) : ∀ n : ℕ, ∑ z ∈ range n, 2 ^ z * (g z).toNat < 2 ^ n ∧
    ∀ b < n, (∑ z ∈ range n, 2 ^ z * (g z).toNat).testBit b = g b
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := sum_bits g n
    rw [sum_range_succ, add_comm]
    refine ⟨?_, fun b hb => ?_⟩
    · have : (g n).toNat ≤ 1 := Bool.toNat_le _
      have := Nat.mul_le_mul_left (2 ^ n) this
      rw [pow_succ]; omega
    · rw [Nat.testBit_two_pow_mul_add _ h1]
      split_ifs with h
      · exact h2 b h
      · rw [show b = n by omega, Nat.sub_self]; cases g n <;> rfl

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem testBit_word (w : K) (b : Fin 64) : (wordNat β w).testBit b = decide (bit β w b = 1) := by
  have e : wordNat β w = ∑ z ∈ range 64,
      2 ^ z * (if h : z < 64 then decide (bit β w ⟨z, h⟩ = 1) else false).toNat := by
    rw [wordNat, ← Fin.sum_univ_eq_sum_range (fun z =>
      2 ^ z * (if h : z < 64 then decide (bit β w ⟨z, h⟩ = 1) else false).toNat) 64]
    refine sum_congr rfl fun z _ => ?_
    rw [dif_pos z.2]
    exact congrArg _ ((by decide : ∀ x : ZMod 2, x.val = (decide (x = 1)).toNat) _)
  rw [e, (sum_bits _ 64).2 b b.2, dif_pos b.2]

variable [Field E]

theorem bitE_words (n lr0 : ℕ) (a : Tab K) (i : ℕ) {j : ℕ} (hj : j < 2 ^ 13) (b : Fin 64) :
    (bitE β (slot n lr0 a i j) b : E) = wb (words β n lr0 a i) j b := by
  rw [bitE, wb, words, if_pos hj, BitVec.getLsbD_ofNat, testBit_word]
  simp [Chi.bit]

theorem word_sum [Algebra K E] {x : K} (hβ : ∀ z, β z = x ^ (z : ℕ)) (w : K) :
    algebraMap K E w = ∑ b : Fin 64, algebraMap K E x ^ (b : ℕ) * bitE β w b := by
  conv_lhs => rw [← β.sum_repr w, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [bitE, bit, hβ]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (β.repr w b) with h | h <;> simp [h]

theorem bits_seg (a m y : ℕ) {k : ℕ} (hk : k < m) :
    drop a (bitsOf y : ℕ → E) k = bitsOf (y / 2 ^ a % 2 ^ m) k := by
  simp only [drop, bitsOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hk, decide_true,
    Bool.true_and, add_comm a k]

variable [CharP E 2]

theorem link_bits {len : ℕ} (hl : len ≤ 10) (l : Link E) {b j : ℕ} (hb : b < 2 ^ 6) (hj : j < 2 ^ 13) :
    Bool8.linkWeight len l (bitsOf (2 ^ 13 * b + j)) =
      if 7168 ≤ j ∧ j < 7168 + 2 ^ len then l.wt b (j - 7168) else 0 := by
  have e1 : ∑ b' ∈ range 64, ∑ j' ∈ range (2 ^ len), eqv 6 (drop 13 (bitsOf (2 ^ 13 * b + j))) b' *
      eqv len (bitsOf (2 ^ 13 * b + j)) j' * l.wt b' j' = l.wt b ((2 ^ 13 * b + j) % 2 ^ len) := by
    simp only [mul_assoc, ← mul_sum]
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, sum_eqv_of_bits hb fun k hk => by
      rw [bits_seg 13 6 _ hk, show (2 ^ 13 * b + j) / 2 ^ 13 % 2 ^ 6 = b by omega]]
    refine sum_eqv_of_bits (Nat.mod_lt _ (by positivity)) (fun k hk => ?_) _
    simp only [bitsOf, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and]
  have e2 : (∏ k ∈ Ico len 13, if (7168 : ℕ).testBit k then (bitsOf (2 ^ 13 * b + j) k : E)
      else 1 + bitsOf (2 ^ 13 * b + j) k) =
      eqv (13 - len) (drop len (bitsOf (2 ^ 13 * b + j))) (7168 / 2 ^ len) := by
    rw [prod_Ico_eq_prod_range, eqv]
    refine prod_congr rfl fun k _ => ?_
    rw [Nat.testBit_div_two_pow, add_comm k len]; rfl
  rw [Bool8.linkWeight, e1, e2, eqv_drop_bits _ _ _ (by interval_cases len <;> norm_num)]
  have c : ((2 ^ 13 * b + j) / 2 ^ len % 2 ^ (13 - len) = 7168 / 2 ^ len ↔
      7168 ≤ j ∧ j < 7168 + 2 ^ len) ∧
      (7168 ≤ j ∧ j < 7168 + 2 ^ len → (2 ^ 13 * b + j) % 2 ^ len = j - 7168) := by
    interval_cases len <;> norm_num at hb hj ⊢ <;> omega
  by_cases h : 7168 ≤ j ∧ j < 7168 + 2 ^ len
  · rw [if_pos (c.1.2 h), if_pos h, c.2 h, mul_one]
  · rw [if_neg fun e => h (c.1.1 e), if_neg h, mul_zero]

omit [Algebra (ZMod 2) K] in
theorem sample_bits [Algebra K E] (B : Bool8 K E) (p1w : ℕ → E) {b j : ℕ} (hb : b < 2 ^ 6)
    (hj : j < 2 ^ 13) : B.sampleWeight p1w (bitsOf (2 ^ 13 * b + j)) =
      algebraMap K E B.x ^ b * eqv 13 p1w j := by
  rw [Bool8.sampleWeight, eqPt_bits]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun k hk => ?_)
  · have hs : ∀ b < 64, ∑ k ∈ range 6, (if b.testBit k then 2 ^ k else 0) = b := by decide
    conv_rhs => rw [← hs b (by omega), ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun k hk => ?_
    have := bits_seg (E := E) 13 6 (2 ^ 13 * b + j) (mem_range.1 hk)
    rw [show (2 ^ 13 * b + j) / 2 ^ 13 % 2 ^ 6 = b by omega, drop] at this
    rw [this, bitsOf]
    split_ifs
    · rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp
  · rw [Nat.testBit_two_pow_mul_add _ hj, if_pos (mem_range.1 hk)]

theorem bool_carried : CarriedStmt := by
  intro K E _ _ _ _ _ β B n lr0 a i hβ
  refine ⟨fun j hj b => bitE_words β n lr0 a i hj b, fun len hl l => ?_, fun p1w => ?_⟩
  · have h10 : 2 ^ len ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hl
    rw [sum_comm, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      ∑ j ∈ range (2 ^ 13), Bool8.linkWeight len l (bitsOf (2 ^ 13 * b + j)) *
        wb (words β n lr0 a i) j b) 64]
    refine sum_congr rfl fun b _ => ?_
    have e : ∑ j ∈ range (2 ^ 13), Bool8.linkWeight len l (bitsOf (2 ^ 13 * (b : ℕ) + j)) *
        wb (words β n lr0 a i) j b = ∑ j ∈ range (2 ^ 13), if 7168 ≤ j ∧ j < 7168 + 2 ^ len then
          l.wt b (j - 7168) * wb (words β n lr0 a i) j b else 0 := sum_congr rfl fun j hj => by
      rw [link_bits hl l (by omega) (mem_range.1 hj), ite_mul, zero_mul]
    rw [e, ← sum_filter, show (range (2 ^ 13)).filter (fun j => 7168 ≤ j ∧ j < 7168 + 2 ^ len) =
        Ico 7168 (7168 + 2 ^ len) by ext j; simp only [mem_filter, mem_range, mem_Ico]; omega,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.add_sub_cancel_left, bitE_words β n lr0 a i (by omega)]
  · rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [word_sum β hβ, mul_sum, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      B.sampleWeight p1w (bitsOf (2 ^ 13 * b + j)) * wb (words β n lr0 a i) j b) 64]
    refine sum_congr rfl fun b _ => ?_
    rw [sample_bits B p1w (by omega) (mem_range.1 hj), bitE_words β n lr0 a i (mem_range.1 hj)]
    ring

end Aggregate.Iop.Inner.BoolProof
