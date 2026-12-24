import Aggregate.Inner.Proof.BoolHalf.Carried
import Aggregate.Unregistered.Proof.Inner.BoolSplitC
open Aggregate.Iop.Inner.BoolProof

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (blockWord sigWord)
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (rowv bits_seg)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK.SplitD

open Aggregate.Iop.Inner.Any.BoolK.SplitA Aggregate.Iop.Inner.Any.BoolK.SplitC

variable {E : Type} [Field E]

theorem term_bit (m : ℕ) (z : ℕ → W) (hz : ∀ j, m ≤ j → z j = 0) (t : Term) {b' : ℕ} (hb : b' < 64) :
    (Chi.bit ((t.eval z).getLsbD b') : E) = ∑ j ∈ range m, ∑ b ∈ range 64,
      (if puts t j b b' then (1 : E) else 0) * zb z j b := by
  have key : ∀ (w b₀ : ℕ) (on : Bool), (∀ j, ∀ b < 64, puts t j b b' ↔ j = w ∧ b = b₀ ∧ on = true) →
      ∑ j ∈ range m, ∑ b ∈ range 64, (if puts t j b b' then (1 : E) else 0) * zb z j b =
        Chi.bit ((z w).getLsbD b₀ && on) := by
    intro w b₀ on h
    have e : ∀ j, ∑ b ∈ range 64, (if puts t j b b' then (1 : E) else 0) * zb z j b =
        if j = w then Chi.bit ((z w).getLsbD b₀ && on) else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        by_cases h0 : b₀ < 64
        · rw [sum_eq_single b₀ (fun b hb hne => by
            rw [if_neg fun hp => hne ((h _ _ (mem_range.1 hb)).1 hp).2.1, zero_mul])
            fun hn => absurd (mem_range.2 h0) hn]
          cases on
          · rw [if_neg fun hp => by simpa using ((h _ _ h0).1 hp).2.2]; simp
          · rw [if_pos ((h _ _ h0).2 ⟨rfl, rfl, rfl⟩)]; simp [BoolProof.wb]
        · rw [BitVec.getLsbD_of_ge _ _ (not_lt.1 h0)]
          refine (sum_eq_zero fun b hb => ?_).trans (by simp)
          have hb := mem_range.1 hb
          rw [if_neg fun hp => h0 (((h _ _ hb).1 hp).2.1 ▸ hb), zero_mul]
      · exact sum_eq_zero fun b hb => by
          rw [if_neg fun hp => hj ((h _ _ (mem_range.1 hb)).1 hp).1, zero_mul]
    simp only [e]
    rw [sum_ite_eq']
    split_ifs with hw
    · rfl
    · rw [hz w (not_lt.1 fun h => hw (mem_range.2 h))]; simp
  cases t with
  | rot w m r =>
    rw [key w ((b' + (64 - r % 64)) % 64) (m.getLsbD ((b' + (64 - r % 64)) % 64)) fun j b hb' => ?_,
      Term.eval, getLsbD_rotl _ _ _ hb, BitVec.getLsbD_and]
    have hr := Nat.mod_lt r (show 64 > 0 by norm_num)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : b = (b' + (64 - r % 64)) % 64 := by omega
      exact ⟨h1, this, this ▸ h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2 ▸ h3, by omega⟩
  | spread w s m =>
    rw [key w s (m.getLsbD b') fun j b _ => Iff.rfl, Term.eval]
    cases (z w).getLsbD s <;> simp

variable [CharP E 2]

theorem terms_bit (m : ℕ) (z : ℕ → W) (hz : ∀ j, m ≤ j → z j = 0) {b' : ℕ} (hb : b' < 64) :
    ∀ l : List Term, (Chi.bit ((evalTerms z l).getLsbD b') : E) =
      ∑ j ∈ range m, ∑ b ∈ range 64, (l.map fun t => if puts t j b b' then (1 : E) else 0).sum * zb z j b
  | [] => by simp only [evalTerms, List.map_nil, List.sum_nil, zero_mul, sum_const_zero]; simp
  | t :: l => by
    rw [evalTerms, BitVec.getLsbD_xor, Chi.bit_xor, term_bit m z hz t hb, terms_bit m z hz hb l]
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]

theorem row_eq (P : Prop) [Decidable P] (c : CCirc) (m : ℕ) (z : ℕ → W) (hz : ∀ j, m ≤ j → z j = 0) (ρ : ℕ) :
    (rowv (cS P c) z ρ : E) = ∑ j ∈ range m, ∑ b ∈ range 64, tOf E c ρ (64 * j + b) * zb z j b +
      (if P then 1 else 0) * kOf E c ρ := by
  have hb : ρ % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have lin : ∑ j ∈ range m, ∑ b ∈ range 64, tOf E c ρ (64 * j + b) * zb z j b =
      Chi.bit ((evalTerms z (exprAt c (ρ / 64 % 2) (ρ / 128)).terms).getLsbD (ρ % 64)) := by
    rw [terms_bit m z hz hb]
    refine sum_congr rfl fun j _ => sum_congr rfl fun b hb => ?_
    have hb := mem_range.1 hb
    rw [tOf, show (64 * j + b) / 64 = j by omega, show (64 * j + b) % 64 = b by omega]
  rw [lin, rowv, rowB, exprAt_cS, WordExpr.eval, BitVec.getLsbD_xor, Chi.bit_xor, add_comm, kOf]
  congr 1
  by_cases h1 : P
  · simp only [if_pos h1, one_mul, Chi.bit]
  · simp [if_neg h1, Chi.bit]

omit [CharP E 2] in
theorem bit_blk {y β : ℕ} (h : y / 2 ^ 7 % 2 ^ 5 = β) {k : ℕ} (hk : k < 5) :
    (bitsOf y : ℕ → E) (7 + k) = bitsOf β k := by
  rw [← h]; exact bits_seg 7 5 y hk

theorem eh_bits (r : ℕ → E) {y β : ℕ} (h : y / 2 ^ 7 % 2 ^ 5 = β) : eh r (bitsOf y) = blk r β := by
  rw [blk, ← eqPt_bits, eh, prod_Ico_eq_prod_range, eqPt]
  exact prod_congr rfl fun k hk => by rw [bit_blk h (mem_range.1 hk)]; rfl

omit [CharP E 2] in
theorem top_bits {y β : ℕ} (h : y / 2 ^ 7 % 2 ^ 5 = β) : top (bitsOf y : ℕ → E) = if β < 30 then 0 else 1 := by
  have hβ : β < 32 := by omega
  have e : ∀ β < 32, (β < 30 ↔ ¬ (β.testBit 1 ∧ β.testBit 2 ∧ β.testBit 3 ∧ β.testBit 4)) := by decide
  rw [top_eq, bit_blk h (k := 1) (by norm_num), bit_blk h (k := 2) (by norm_num), bit_blk h (k := 3) (by norm_num),
    bit_blk h (k := 4) (by norm_num)]
  simp only [bitsOf, e β hβ]
  cases β.testBit 1 <;> cases β.testBit 2 <;> cases β.testBit 3 <;> cases β.testBit 4 <;> simp

omit [CharP E 2] in
theorem blk30 (r : ℕ → E) : blk r 30 = (1 + r 7) * top r := by
  rw [top_eq]
  simp [blk, eqv, drop, prod_range_succ, show (30 : ℕ).testBit 0 = false from rfl,
    show (30 : ℕ).testBit 1 = true from rfl, show (30 : ℕ).testBit 2 = true from rfl,
    show (30 : ℕ).testBit 3 = true from rfl, show (30 : ℕ).testBit 4 = true from rfl]
  ring

omit [CharP E 2] in
theorem blk31 (r : ℕ → E) : blk r 31 = r 7 * top r := by
  rw [top_eq]
  simp [blk, eqv, drop, prod_range_succ, show (31 : ℕ).testBit 0 = true from rfl,
    show (31 : ℕ).testBit 1 = true from rfl, show (31 : ℕ).testBit 2 = true from rfl,
    show (31 : ℕ).testBit 3 = true from rfl, show (31 : ℕ).testBit 4 = true from rfl]
  ring

theorem bs_bits (r : ℕ → E) {y β : ℕ} (h : y / 2 ^ 7 % 2 ^ 5 = β) :
    bs r (bitsOf y) = if β < 30 then blk r β else 0 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [bs, eh_bits r h, top_bits h, bit_blk h (k := 0) (by norm_num)]
  split_ifs with hβ
  · ring
  · obtain rfl | rfl : β = 30 ∨ β = 31 := by omega
    · rw [blk30, show (bitsOf 30 0 : E) = 0 from if_neg (by decide)]
      linear_combination ((1 + r 7) * top r) * h2
    · rw [blk31, show (bitsOf 31 0 : E) = 1 from if_pos (by decide)]
      linear_combination ((1 + r 7) * top r) * h2

theorem blk_sum (r : ℕ → E) : ∑ b ∈ range 30, blk r b = 1 + top r := by
  have h : ∑ b ∈ range 32, blk r b = 1 := sum_eqv_one 5 (drop 7 r)
  rw [sum_range_succ, sum_range_succ, blk30, blk31] at h
  linear_combination h - (top r + r 7 * top r) * (CharTwo.two_eq_zero (R := E))

theorem ownExt_bits (tl : ℕ) (htl : tl ≤ 12) (T : ℕ → E) {b l t s : ℕ} (hb : b < 64) (hl : l < 32) (hs : s < 2 ^ 12)
    (ht : s % 2 ^ tl = t) :
    ownExt tl T (bitsOf (2 ^ 17 * b + (2 ^ 12 * l + s))) = T (64 * (2 ^ tl * l + t) + b) := by
  have htl' : t < 2 ^ tl := ht ▸ Nat.mod_lt _ (by positivity)
  have hj : 2 ^ tl * l + t < 2 ^ (tl + 5) := by
    rw [pow_add]; nlinarith
  refine sum_eqv_of_bits (x := 64 * (2 ^ tl * l + t) + b) (by
    rw [show tl + 11 = tl + 5 + 6 by ring, pow_add _ (tl + 5)]; omega) (fun k hk => ?_) T
  have hJ : 2 ^ 12 * l + s < 2 ^ 17 := by omega
  rw [show 64 * (2 ^ tl * l + t) + b = 2 ^ 6 * (2 ^ tl * l + t) + b by norm_num, bitsOf_add (a := 6) hb, own]
  split_ifs with h1 h2
  · rw [bitsOf_add hJ, if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [bitsOf_add hJ, if_pos (by omega), bitsOf_add hs, if_pos (by omega), bitsOf_add htl', if_pos (by omega), ← ht]
    simp only [bitsOf, Nat.testBit_mod_two_pow, show k - 6 < tl by omega, decide_true, Bool.true_and]
  · rw [bitsOf_add hJ, if_pos (by omega), bitsOf_add hs, if_neg (by omega), bitsOf_add htl', if_neg (by omega)]
    congr 1
    omega

omit [CharP E 2] in
theorem words_split (F : ℕ → E) : ∑ j ∈ range (2 ^ 17), F j =
    ∑ β ∈ range 30, ∑ l ∈ range 32, ∑ t ∈ range 128, F (2 ^ 12 * l + (128 * β + t)) +
      ∑ l ∈ range 32, ∑ t ∈ range 256, F (2 ^ 12 * l + (3840 + t)) := by
  have s1 : ∀ G : ℕ → E, ∑ t ∈ range (2 ^ 12), G t =
      ∑ b ∈ range 30, ∑ t ∈ range 128, G (128 * b + t) + ∑ t ∈ range 256, G (3840 + t) := fun G => by
    rw [show (2 : ℕ) ^ 12 = 128 * 30 + 256 by norm_num, sum_range_add, sum_mul_range]
  have s0 : ∑ j ∈ range (2 ^ 17), F j = ∑ l ∈ range (2 ^ 5), ∑ s ∈ range (2 ^ 12), F (2 ^ 12 * l + s) :=
    sum_pow_add 12 5 F
  rw [s0, sum_congr rfl fun l _ => s1 fun s => F (2 ^ 12 * l + s), sum_add_distrib, sum_comm,
    show (2 : ℕ) ^ 5 = 32 by norm_num]

end Aggregate.Iop.Inner.Any.BoolK.SplitD
