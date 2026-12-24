import Graupel.Proof.GNormSignHigh

open MeasureTheory Finset Real
open scoped Nat

namespace Mldsa.LawG.At120.VS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem low_le {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (K : ℕ) (hK : K < 80) :
    bK ι d K ≤ if Even K then ((Hl4.gq 1 (K / 2) : ℚ) : ℝ) ^ 2 else 0 := by
  have hd := hc.db
  set H := Fintype.card ι with hHdef
  have hH : H = 20480 := hc.card
  have tail : ∑ r ∈ Ioc 80 H, (H.choose r : ℝ) * aRK d r K = 0 :=
    sum_eq_zero fun r hr => by
      rw [Hl4.aRK_small hd r K (by simp at hr; omega), mul_zero]
  have hb : bK ι d K = (∑ r ∈ Ioc 0 80, √((H.choose r : ℝ) * aRK d r K *
      min 1 ((H.choose r : ℝ) * βv r K))) ^ 2 := by
    simp only [bK, ← hHdef, tail, Real.sqrt_zero, add_zero]
  rw [hb]
  split_ifs with he
  · obtain ⟨j, rfl⟩ : ∃ j, K = 2 * j := ⟨K / 2, by obtain ⟨m, hm⟩ := he; omega⟩
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    have hS : ∑ r ∈ Ioc 0 80, √((H.choose r : ℝ) * aRK d r (2 * j) *
        min 1 ((H.choose r : ℝ) * βv r (2 * j))) ≤ ((Hl4.gq 1 j : ℚ) : ℝ) := by
      have hsub : Icc 1 20 ⊆ Ioc 0 80 := fun r hr => by simp at hr ⊢; omega
      rw [← sum_subset hsub fun r h1 h2 => by
        have hr : 20 < r := by simp at h1 h2; omega
        rw [Hl4.aRK_small hd r (2 * j) (by omega)]; simp]
      unfold Hl4.gq
      push_cast
      refine sum_le_sum fun r hr => ?_
      have hr20 : r ≤ 20 := (mem_Icc.1 hr).2
      have hβ : βv r (2 * j) = ((Hl4.bq r j : ℚ) : ℝ) := by
        simp only [βv, if_pos hK, if_pos (And.intro hr20 he), hj]
      rw [hβ]
      unfold Hl4.nq
      refine Num.sqrt_le_sq' ?_
      have h2 := Hl4.a_le hd r hr20 j (by omega)
      have hc0 : (0 : ℝ) ≤ Hl4.cq r j := by exact_mod_cast Hl4.cq_nonneg _ _
      have e : (H.choose r : ℝ) * aRK d r (2 * j) * min 1 ((H.choose r : ℝ) * ((Hl4.bq r j : ℚ) : ℝ)) =
          (Hl4.cq r j : ℝ) * aRK d r (2 * j) := by
        unfold Hl4.cq
        rw [hH, Hl4.Cq_eq]
        push_cast
        ring
      rw [e]
      push_cast
      exact mul_le_mul_of_nonneg_left h2 hc0
    exact pow_le_pow_left₀ (sum_nonneg fun r _ => Real.sqrt_nonneg _) hS 2
  · have ho : Odd K := Nat.not_even_iff_odd.1 he
    rw [sum_eq_zero fun r _ => by rw [Hl4.aRK_odd hd r K ho]; simp]
    simp

theorem low_ok : ∑ j ∈ range 40, Hl4.gq 1 j ^ 2 ≤ 1 / 2 ^ 58 := by decide +kernel

theorem bK_sum {d : ℕ → ℝ} {U : Matrix ι ι ℝ} (hc : Ctx d U) (n : ℕ) :
    ∑ K ∈ range n, bK ι d K ≤ 1 / 2 ^ 58 + 1 / 2 ^ 230 := by
  have h0 : ∀ K, 0 ≤ bK ι d K := fun K => bK_nonneg d K
  have hlow : ∑ K ∈ range 80, bK ι d K ≤ 1 / 2 ^ 58 := by
    have e1 : ∑ K ∈ range 80, bK ι d K ≤ ∑ K ∈ range 80,
        (if Even K then ((Hl4.gq 1 (K / 2) : ℚ) : ℝ) ^ 2 else 0) :=
      sum_le_sum fun K hK => low_le hc K (mem_range.1 hK)
    have e2 : ∑ K ∈ range 80, (if Even K then ((Hl4.gq 1 (K / 2) : ℚ) : ℝ) ^ 2 else 0) =
        ∑ j ∈ range 40, ((Hl4.gq 1 j : ℚ) : ℝ) ^ 2 := by
      have := Num.L4.sum_even (fun K => if Even K then ((Hl4.gq 1 (K / 2) : ℚ) : ℝ) ^ 2 else 0)
        (fun k hk => by simp [Nat.not_even_iff_odd.2 hk]) 39
      rw [show 2 * 39 + 1 = 79 by norm_num] at this
      rw [sum_range_succ, this, show (79 : ℕ) = 2 * 39 + 1 by norm_num]
      simp only [show ¬ Even (2 * 39 + 1) by decide, if_false, add_zero]
      refine sum_congr rfl fun j _ => ?_
      simp only [even_two_mul, if_true, Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
    have e3 : ∑ j ∈ range 40, ((Hl4.gq 1 j : ℚ) : ℝ) ^ 2 ≤ 1 / 2 ^ 58 := by
      have := (Rat.cast_le (K := ℝ)).2 low_ok
      push_cast at this
      exact this
    linarith
  rcases le_or_gt n 80 with hn | hn
  · have : ∑ K ∈ range n, bK ι d K ≤ ∑ K ∈ range 80, bK ι d K :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) fun K _ _ => h0 K
    have : (0 : ℝ) ≤ 1 / 2 ^ 230 := by positivity
    linarith
  · have e : ∑ K ∈ range n, bK ι d K = ∑ K ∈ range 80, bK ι d K +
        ∑ j ∈ range (n - 80), bK ι d (80 + j) := by
      have := sum_range_add (fun K => bK ι d K) 80 (n - 80)
      rwa [Nat.add_sub_cancel' hn.le] at this
    rw [e]
    linarith [high_le hc (n - 80)]

end Mldsa.LawG.At120.VS
