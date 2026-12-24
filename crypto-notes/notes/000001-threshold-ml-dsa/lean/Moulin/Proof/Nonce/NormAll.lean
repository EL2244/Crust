import Moulin.Proof.Nonce.NormChkL2
import Moulin.Proof.Nonce.NormL2
import Moulin.Proof.Nonce.NormL5
import Moulin.Proof.Nonce.Spec
import Moulin.Proof.Renyi.AsmPieces
open Moulin.Proof.Nonce

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Nat ENNReal NNReal

namespace Moulin.Proof.Renyi.K21.Hl4

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

theorem row_one : ∀ j ∈ range 41, ubq j ≤ g2 aT 1 j := by decide +kernel

theorem n1_ok : ∀ j ∈ Icc 2 12, cq 1 j * g2 aT 1 j ≤ n1q (2 * j) ^ 2 := by decide +kernel

lemma low_of {d : ℕ → ℝ} (hd : DBH d) : Low d where
  d0 := hd.d0
  d2 := hd.d2
  odd := hd.odd
  le j h1 h2 := (hd.le j h1 h2).trans (by exact_mod_cast row_one j (mem_range.2 (by omega)))

lemma sum_Ico_even (f : ℕ → ℝ) (hf : ∀ k, Odd k → f k = 0) (a : ℕ) :
    ∀ b, a ≤ b → ∑ K ∈ Ico (2 * a) (2 * b), f K = ∑ j ∈ Ico a b, f (2 * j) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      ih, hf (2 * b + 1) ⟨b, rfl⟩, sum_Ico_succ_top hab]
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ → ℝ} {U : Matrix ι ι ℝ}

lemma int_sq_eq (g : (ι → ℝ) → ℝ) : ∫ y, g y ^ 2 ∂(γ ι) = Num.n2 g ^ 2 := by
  unfold Num.n2; rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma int_sq_le {g : (ι → ℝ) → ℝ} {q : ℚ} (h : Num.n2 g ≤ (q : ℝ)) :
    ∫ y, g y ^ 2 ∂(γ ι) ≤ (q : ℝ) ^ 2 := by
  rw [int_sq_eq]; exact pow_le_pow_left₀ (Num.n2_nonneg _) h 2

lemma GK_odd (hU : Flat U) (K : ℕ) (hK : Odd K) (y : ι → ℝ) : GK d U K y = 0 := by
  unfold GK
  refine sum_eq_zero fun r _ => ?_
  rw [(l4S0 ι).odd d U r K hU.orth hK]; rfl

lemma mem_K1 (K : ℕ) : K ∈ K1 ↔ ∃ j, 2 ≤ j ∧ j ≤ 12 ∧ K = 2 * j := by
  unfold K1; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, h1, h2, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, ⟨h1, h2⟩, rfl⟩

theorem specL4 : SpecL4 ι := by
  intro d U c
  have hH := c.card; have hU := c.flat; have hd := low_of c.db
  have h30 : nrm (γ ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 9 := (p30 hH hU hd).trans (by norm_num)
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨h30, (Hl5.p20 hH hd hU h30).trans (by norm_num), (p12 hH hU hd).trans (by norm_num),
    (p6 hH hU hd).trans (by norm_num), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, h1, h2, rfl⟩ := (mem_K1 k).1 hk
    rw [int_sq_eq]
    have e1 := sq_le hH hU hd 1 j (2 * j) le_rfl
    have e2 := a_le hd 1 (by norm_num) j (by omega)
    have e3 : ((cq 1 j * g2 aT 1 j : ℚ) : ℝ) ≤ (n1q (2 * j) ^ 2 : ℚ) := by
      exact_mod_cast n1_ok j (mem_Icc.2 ⟨h1, h2⟩)
    have h0 : (0 : ℝ) ≤ cq 1 j := by exact_mod_cast cq_nonneg _ _
    push_cast at e3
    calc _ ≤ (cq 1 j : ℝ) * aRK d 1 (2 * j) := e1
      _ ≤ (cq 1 j : ℝ) * g2 aT 1 j := mul_le_mul_of_nonneg_left e2 h0
      _ ≤ _ := e3
  · have hf : ∀ K, Odd K → ∫ y, GK d U K y ^ 2 ∂(γ ι) = 0 := fun K hK => by
      simp [GK_odd hU K hK]
    rw [show (64 : ℕ) = 2 * 32 by norm_num, show (80 : ℕ) = 2 * 40 by norm_num,
      sum_Ico_even _ hf 32 40 (by norm_num)]
    have hm := (Rat.cast_le (K := ℝ)).2 mid_ok
    push_cast at hm
    refine le_trans (sum_le_sum fun j hj => int_sq_le (le_gq hH hU hd 1 j ?_)) ?_
    · have := (mem_Ico.1 hj).2; omega
    · exact hm.trans (by norm_num)
  · have hf : ∀ K, Odd K → ∫ y, AK d U K y ^ 2 ∂(γ ι) = 0 := fun K hK => by
      have h1 : K ∉ K1 := fun h => by
        obtain ⟨j, -, -, rfl⟩ := (mem_K1 K).1 h
        exact (Nat.not_odd_iff_even.2 (even_two_mul j)) hK
      simp [AK, GK_odd hU K hK, h1]
    rw [range_eq_Ico, show (0 : ℕ) = 2 * 0 by norm_num, show (80 : ℕ) = 2 * 40 by norm_num,
      sum_Ico_even _ hf 0 40 (by norm_num), ← range_eq_Ico]
    have hm := (Rat.cast_le (K := ℝ)).2 na_ok
    push_cast at hm
    refine le_trans (sum_le_sum fun j hj => int_sq_le ?_) (hm.trans (by norm_num))
    have hj' := mem_range.1 hj
    by_cases h : 2 ≤ j ∧ j ≤ 12
    · have hin : 2 * j ∈ K1 := (mem_K1 _).2 ⟨j, h.1, h.2, rfl⟩
      have e : AK d U (2 * j) = fun y => ∑ r ∈ Icc 2 (Fintype.card ι), FrK d U r (2 * j) y := by
        funext y; simp only [AK, if_pos hin, Asm.GK_split d U (2 * j) y, Num.G2]; ring
      rw [e, if_pos h]
      exact le_gq hH hU hd 2 j hj'
    · have hin : 2 * j ∉ K1 := fun h' => by
        obtain ⟨j', h1, h2, e⟩ := (mem_K1 _).1 h'
        exact h ⟨by omega, by omega⟩
      have e : AK d U (2 * j) = fun y => ∑ r ∈ Icc 1 (Fintype.card ι), FrK d U r (2 * j) y := by
        funext y; simp only [AK, if_neg hin, sub_zero, GK]
      rw [e, if_neg h]
      exact le_gq hH hU hd 1 j hj'

end Moulin.Proof.Renyi.K21.Hl4
