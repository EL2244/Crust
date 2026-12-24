import Aggregate.Inner.Proof.BoolHalf.Carried
import Aggregate.Unregistered.Statement.Inner.BoolDefs

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (testBit_word word_sum bits_seg eqv_drop_bits)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

namespace Carried

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) [Field E]

theorem bitE_words (n lr0 : ℕ) (a : Tab K) (i : ℕ) {j : ℕ} (hj : j < 2 ^ 17) (b : Fin 64) :
    (bitE β (slot n lr0 a i j) b : E) = zb (words β n lr0 a i) j b := by
  rw [bitE, zb, BoolProof.wb, words, if_pos hj, BitVec.getLsbD_ofNat, testBit_word]
  simp [Chi.bit]

theorem range_le : ∀ q : Fin 4, linkBase q + 2 ^ linkLen q ≤ 2 ^ 17 := by decide

variable [CharP E 2]

theorem link_bits (q : Fin 4) (l : Link E) {b j : ℕ} (hb : b < 2 ^ 6) (hj : j < 2 ^ 17) :
    linkWeight q l (bitsOf (2 ^ 17 * b + j)) =
      if linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q then l.wt b (j - linkBase q) else 0 := by
  have e1 : ∑ b' ∈ range 64, ∑ j' ∈ range (2 ^ linkLen q), eqv 6 (drop 17 (bitsOf (2 ^ 17 * b + j))) b' *
      eqv (linkLen q) (bitsOf (2 ^ 17 * b + j)) j' * l.wt b' j' = l.wt b ((2 ^ 17 * b + j) % 2 ^ linkLen q) := by
    simp only [mul_assoc, ← mul_sum]
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, sum_eqv_of_bits hb fun k hk => by
      rw [bits_seg 17 6 _ hk, show (2 ^ 17 * b + j) / 2 ^ 17 % 2 ^ 6 = b by omega]]
    refine sum_eqv_of_bits (Nat.mod_lt _ (by positivity)) (fun k hk => ?_) _
    simp only [bitsOf, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and]
  have e2 : (∏ k ∈ Ico (linkLen q) 17, if (linkBase q).testBit k then (bitsOf (2 ^ 17 * b + j) k : E)
      else 1 + bitsOf (2 ^ 17 * b + j) k) =
      eqv (17 - linkLen q) (drop (linkLen q) (bitsOf (2 ^ 17 * b + j))) (linkBase q / 2 ^ linkLen q) := by
    rw [prod_Ico_eq_prod_range, eqv]
    refine prod_congr rfl fun k _ => ?_
    rw [Nat.testBit_div_two_pow, add_comm k (linkLen q)]; rfl
  have hq : ∀ q : Fin 4, linkBase q / 2 ^ linkLen q < 2 ^ (17 - linkLen q) := by decide
  rw [linkWeight, e1, e2, eqv_drop_bits _ _ _ (hq q)]
  have c : ((2 ^ 17 * b + j) / 2 ^ linkLen q % 2 ^ (17 - linkLen q) = linkBase q / 2 ^ linkLen q ↔
      linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q) ∧
      (linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q →
        (2 ^ 17 * b + j) % 2 ^ linkLen q = j - linkBase q) := by
    have v : ∀ q : Fin 4, (linkBase q = 114688 ∧ linkLen q = 14) ∨ (linkBase q = 114688 ∧ linkLen q = 13) ∨
        (linkBase q = 126976 ∧ linkLen q = 12) ∨ (linkBase q = 122880 ∧ linkLen q = 13) := by decide
    rcases v q with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] <;> norm_num at hb hj ⊢ <;> omega
  by_cases h : linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q
  · rw [if_pos (c.1.2 h), if_pos h, c.2 h, mul_one]
  · rw [if_neg fun e => h (c.1.1 e), if_neg h, mul_zero]

omit [Algebra (ZMod 2) K] in
theorem sample_bits [Algebra K E] (B : Bool8 K E) (p1w : ℕ → E) {b j : ℕ} (hb : b < 2 ^ 6)
    (hj : j < 2 ^ 17) : sampleWeight B p1w (bitsOf (2 ^ 17 * b + j)) =
      algebraMap K E B.x ^ b * eqv 17 p1w j := by
  rw [sampleWeight, eqPt_bits]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun k hk => ?_)
  · have hs : ∀ b < 64, ∑ k ∈ range 6, (if b.testBit k then 2 ^ k else 0) = b := by decide
    conv_rhs => rw [← hs b (by omega), ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun k hk => ?_
    have := bits_seg (E := E) 17 6 (2 ^ 17 * b + j) (mem_range.1 hk)
    rw [show (2 ^ 17 * b + j) / 2 ^ 17 % 2 ^ 6 = b by omega, drop] at this
    rw [this, bitsOf]
    split_ifs
    · rw [one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp
  · rw [Nat.testBit_two_pow_mul_add _ hj, if_pos (mem_range.1 hk)]

end Carried

open Aggregate.Iop.Inner.Any.BoolK.Carried in
theorem bool_carried : CarriedStmt := by
  intro K E _ _ _ _ _ β B n lr0 a i hβ
  refine ⟨fun j hj b => bitE_words β n lr0 a i hj b, fun q l => ?_, fun p1w => ?_⟩
  · have h10 := range_le q
    rw [sum_comm, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      ∑ j ∈ range (2 ^ 17), linkWeight q l (bitsOf (2 ^ 17 * b + j)) * zb (words β n lr0 a i) j b) 64]
    refine sum_congr rfl fun b _ => ?_
    have e : ∑ j ∈ range (2 ^ 17), linkWeight q l (bitsOf (2 ^ 17 * (b : ℕ) + j)) *
        zb (words β n lr0 a i) j b = ∑ j ∈ range (2 ^ 17),
          if linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q then
            l.wt b (j - linkBase q) * zb (words β n lr0 a i) j b else 0 := sum_congr rfl fun j hj => by
      rw [link_bits q l (by omega) (mem_range.1 hj), ite_mul, zero_mul]
    rw [e, ← sum_filter, show (range (2 ^ 17)).filter (fun j => linkBase q ≤ j ∧ j < linkBase q + 2 ^ linkLen q) =
        Ico (linkBase q) (linkBase q + 2 ^ linkLen q) by
          ext j; simp only [mem_filter, mem_range, mem_Ico]; omega,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.add_sub_cancel_left, bitE_words β n lr0 a i (by omega)]
  · rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [word_sum β hβ, mul_sum, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      sampleWeight B p1w (bitsOf (2 ^ 17 * b + j)) * zb (words β n lr0 a i) j b) 64]
    refine sum_congr rfl fun b _ => ?_
    rw [sample_bits B p1w (by omega) (mem_range.1 hj), bitE_words β n lr0 a i (mem_range.1 hj)]
    ring

end Aggregate.Iop.Inner.Any.BoolK
