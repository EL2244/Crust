import Graupel.Proof.GNormL4
import Graupel.Proof.Rejection.NumA
import Graupel.Proof.Rejection.NumL2Base
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Nat ENNReal NNReal

namespace Mldsa.LawG.At120.Hl4

lemma bq_nonneg (r j : ℕ) : 0 ≤ bq r j := by unfold bq; split_ifs <;> positivity

def Cq (r : ℕ) : ℕ := Nat.descFactorial 20480 r / r !

lemma Cq_eq (r : ℕ) : Nat.choose 20480 r = Cq r := Nat.choose_eq_descFactorial_div_factorial _ _

def cq (r j : ℕ) : ℚ := Cq r * min 1 (Cq r * bq r j)

lemma cq_nonneg (r j : ℕ) : 0 ≤ cq r j := by
  have := bq_nonneg r j
  unfold cq; positivity

def nq (r j : ℕ) : ℚ := Num.sq (cq r j * g2 aT r j)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ → ℝ} {U : Matrix ι ι ℝ}

lemma beta_le' (hH : Fintype.card ι = 20480) (hU : Flat U) (S : Finset ι) (j : ℕ) :
    betaS U S (2 * j) ≤ (bq S.card j : ℝ) := by
  simpa [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] using beta_le hH hU S j

lemma mem (hU : Flat U) (r K : ℕ) : MemLp (FrK d U r K) 2 (gaussian ι) := by
  rw [(l2S0 ι).FrK_eq d U r K hU.orth]
  exact_mod_cast (wickS0 ι).memLp (FP d U r K) 2

lemma sq_le (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) (r j K : ℕ) (hK : 2 * j ≤ K) :
    Num.n2 (FrK d U r K) ^ 2 ≤ (cq r j : ℝ) * aRK d r K := by
  have hb : (0 : ℝ) ≤ bq r j := by exact_mod_cast bq_nonneg r j
  have h := (l2S0 ι).main d U r K (bq r j) hd.d0 hU.orth hb fun S hS =>
    (Khin.betaAnti U hU S _ _ hK).trans (hS ▸ beta_le' hH hU S j)
  rw [hH, Cq_eq] at h
  unfold Num.n2 cq
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  push_cast
  linarith

lemma zero_of (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) (r K : ℕ)
    (h : aRK d r K = 0) : Num.n2 (FrK d U r K) = 0 := by
  have := sq_le hH hU hd r 0 K (by omega)
  rw [h, mul_zero] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

lemma aRK_odd (hd : DBH d) (r K : ℕ) (hK : Odd K) : aRK d r K = 0 := by
  induction r generalizing K with
  | zero => rw [Num.L4.aRK_zero, if_neg]; rintro rfl; simp at hK
  | succ r ih =>
    rw [Num.L4.aRK_succ]
    refine sum_eq_zero fun k hk => ?_
    rcases Nat.even_or_odd k with h | h
    · rw [ih _ (Nat.Odd.sub_even (by simp at hk; omega) hK h), mul_zero]
    · simp [hd.odd k h]

lemma aRK_small (hd : DBH d) (r K : ℕ) (hK : K < 4 * r) : aRK d r K = 0 := by
  induction r generalizing K with
  | zero => omega
  | succ r ih =>
    rw [Num.L4.aRK_succ]
    refine sum_eq_zero fun k hk => ?_
    have hk' : k ≤ K := by simp at hk; omega
    by_cases h4 : k < 4
    · simp [low hd k h4]
    · rw [ih _ (by omega), mul_zero]

lemma le_nq (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) (r j : ℕ) (hr : r ≤ 20)
    (hj : j ≤ 40) : Num.n2 (FrK d U r (2 * j)) ≤ (nq r j : ℝ) := by
  have h1 := sq_le hH hU hd r j (2 * j) le_rfl
  have h2 := a_le hd r hr j hj
  have h3 : (0 : ℝ) ≤ cq r j := by exact_mod_cast cq_nonneg _ _
  rw [← Real.sqrt_sq (Num.n2_nonneg (FrK d U r (2 * j)))]
  exact Num.sqrt_le_sq' (by push_cast; exact h1.trans (mul_le_mul_of_nonneg_left h2 h3))

def gq (lo j : ℕ) : ℚ := ∑ r ∈ Icc lo 20, nq r j

lemma le_gq (hH : Fintype.card ι = 20480) (hU : Flat U) (hd : DBH d) (lo j : ℕ) (hj : j < 40) :
    Num.n2 (fun y => ∑ r ∈ Icc lo (Fintype.card ι), FrK d U r (2 * j) y) ≤ (gq lo j : ℝ) := by
  refine (Num.n2_sum_le _ _ fun r _ => mem hU r _).trans ?_
  have hs : Icc lo 20 ⊆ Icc lo (Fintype.card ι) := Icc_subset_Icc_right (by rw [hH]; norm_num)
  rw [← sum_subset hs fun r h1 h2 => zero_of hH hU hd r _ (aRK_small hd r _ (by simp at h1 h2; omega))]
  unfold gq
  push_cast
  exact sum_le_sum fun r hr => le_nq hH hU hd r j (by simp at hr; omega) (by omega)

theorem n1_ok : ∀ j ∈ Icc 2 20, cq 1 j * g2 aT 1 j ≤ n1q (2 * j) ^ 2 := by decide +kernel
theorem mid_ok : ∑ j ∈ Ico 32 40, gq 1 j ^ 2 ≤ 1 / 2 ^ 221 := by decide +kernel
theorem na_ok : ∑ j ∈ range 40, gq (if 2 ≤ j ∧ j ≤ 20 then 2 else 1) j ^ 2 ≤ 1 / 2 ^ 102 := by
  decide +kernel

end Mldsa.LawG.At120.Hl4
