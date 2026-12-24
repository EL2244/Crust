import Rime.Proof.Lemmas.Sampler.Analysis7

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis

variable {num den : ℕ}

theorem J0.sqrt_facts (h : J0 num den) (c : ℕ) :
    ((Nat.sqrt (c * num / den) : ℕ) : ℝ) ^ 2 ≤ c * Vr num den ∧
      c * Vr num den < ((Nat.sqrt (c * num / den) + 1 : ℕ) : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < den := by exact_mod_cast h.den_pos
  have e : c * Vr num den = ((c * num : ℕ) : ℝ) / den := by unfold Vr; push_cast; ring
  have h1 : ((c * num / den : ℕ) : ℝ) ≤ ((c * num : ℕ) : ℝ) / den := Nat.cast_div_le
  have h2 : ((c * num : ℕ) : ℝ) / den < ((c * num / den : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd]
    have := Nat.lt_mul_div_succ (c * num) h.den_pos
    have : ((c * num : ℕ) : ℝ) < (den : ℝ) * ((c * num / den : ℕ) + 1 : ℕ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have s1 := Nat.sqrt_le' (c * num / den)
  have s2 := Nat.lt_succ_sqrt' (c * num / den)
  have s1' : ((Nat.sqrt (c * num / den) : ℕ) : ℝ) ^ 2 ≤ ((c * num / den : ℕ) : ℝ) := by exact_mod_cast s1
  have s2' : ((c * num / den : ℕ) : ℝ) + 1 ≤ ((Nat.sqrt (c * num / den) + 1 : ℕ) : ℝ) ^ 2 := by
    have : c * num / den + 1 ≤ (Nat.sqrt (c * num / den) + 1) ^ 2 := s2
    exact_mod_cast this
  rw [e]
  exact ⟨s1'.trans h1, h2.trans_le s2'⟩

theorem gau_le_of {V t : ℝ} (hV : 0 < V) {y : ℝ} (hy : t * (2 * V) ≤ y ^ 2) : gau V y ≤ Real.exp (-t) := by
  unfold gau; apply Real.exp_le_exp.2
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; exact hy

theorem gau_ge_of {V t : ℝ} (hV : 0 < V) {y : ℝ} (hy : y ^ 2 ≤ t * (2 * V)) : Real.exp (-t) ≤ gau V y := by
  unfold gau; apply Real.exp_le_exp.2
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; exact hy

theorem exp_neg72 : Real.exp (-72) ≤ 1 / 2 ^ 103 := by
  have h1 := Real.log_two_lt_d9
  have h2 : Real.exp (((103 : ℕ) : ℝ) * Real.log 2) = 2 ^ 103 := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  rw [← h2]; apply Real.exp_le_exp.2; push_cast; linarith

theorem exp_case_b : Real.exp (-(65536 / 992)) ≤ 1 / (6 / 5 * 2 ^ 95) := by
  have h1 := Real.log_two_lt_d9
  have h2 : Real.log (6 / 5) ≤ 1 / 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num); linarith
  have h3 : Real.exp (Real.log (6 / 5) + ((95 : ℕ) : ℝ) * Real.log 2) = 6 / 5 * 2 ^ 95 := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  rw [← h3]; apply Real.exp_le_exp.2; push_cast; linarith

theorem J0.tail_small (h : J0 num den) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ Scut num den / 2 ^ 97 ∧
      ∑' z : ℤ, gau (Vr num den) z = Scut num den + T := by
  have hV := h.V_pos
  have hV496 := h.V_le
  have hS1 := @Scut_ge_one num den
  obtain ⟨sq1, sq2⟩ := h.sqrt_facts 144
  by_cases hA : Nat.sqrt (144 * num / den) ≤ 255
  · have hG : Gc num den = Nat.sqrt (144 * num / den) := min_eq_left hA
    set G := Nat.sqrt (144 * num / den)
    have hM : Vr num den ≤ 2 * ((Gc num den : ℝ) + 1) := by
      rw [hG]; push_cast at sq2
      by_contra hc; push Not at hc
      have : 0 ≤ (G : ℝ) := G.cast_nonneg
      nlinarith
    obtain ⟨T, hT0, hT6, hZ⟩ := Z_split hV (Gc num den) hM
    refine ⟨T, hT0, ?_, by rw [hZ]; rfl⟩
    have hg : gau (Vr num den) ((Gc num den : ℝ) + 1) ≤ 1 / 2 ^ 103 := by
      refine (gau_le_of hV (t := 72) ?_).trans exp_neg72
      rw [hG]; push_cast at sq2; nlinarith
    calc T ≤ 6 * gau (Vr num den) ((Gc num den : ℝ) + 1) := hT6
      _ ≤ 6 * (1 / 2 ^ 103) := by gcongr
      _ ≤ 1 / 2 ^ 97 := by norm_num
      _ ≤ Scut num den / 2 ^ 97 := by gcongr
  · push Not at hA
    have hG : Gc num den = 255 := min_eq_right (by omega)
    have hM : Vr num den ≤ 2 * ((Gc num den : ℝ) + 1) := by rw [hG]; push_cast; linarith
    obtain ⟨T, hT0, hT6, hZ⟩ := Z_split hV (Gc num den) hM
    refine ⟨T, hT0, ?_, by rw [hZ]; rfl⟩
    have hV455 : 65536 ≤ 144 * Vr num den := by
      have : (256 : ℝ) ≤ (Nat.sqrt (144 * num / den) : ℕ) := by exact_mod_cast hA
      nlinarith
    have hg : gau (Vr num den) ((Gc num den : ℝ) + 1) ≤ 1 / (6 / 5 * 2 ^ 95) := by
      refine (gau_le_of hV (t := 65536 / 992) ?_).trans exp_case_b
      rw [hG]; push_cast; nlinarith
    have hS22 : 22 ≤ Scut num den := by
      rw [Scut_eq, hG]
      have hsub : ∑ g ∈ Finset.range 21, cg g * gau (Vr num den) g ≤
          ∑ g ∈ Finset.range (255 + 1), cg g * gau (Vr num den) g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by norm_num))
          (fun g _ _ => mul_nonneg (by unfold cg; split_ifs <;> norm_num) (gau_pos _ _).le)
      refine le_trans ?_ hsub
      have hlow : ∀ g ∈ Finset.range 21, cg g * Real.exp (-(200 / Vr num den)) ≤ cg g * gau (Vr num den) g := by
        intro g hg
        rw [Finset.mem_range] at hg
        apply mul_le_mul_of_nonneg_left _ (by unfold cg; split_ifs <;> norm_num)
        apply gau_ge_of hV
        have : (g : ℝ) ≤ 20 := by exact_mod_cast (by omega : g ≤ 20)
        have : (0 : ℝ) ≤ g := g.cast_nonneg
        have hg2 : (g : ℝ) ^ 2 ≤ 400 := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hV]
        nlinarith [mul_le_mul_of_nonneg_right hg2 hV.le]
      refine le_trans ?_ (Finset.sum_le_sum hlow)
      rw [← Finset.sum_mul]
      have hc : ∑ g ∈ Finset.range 21, cg g = 41 := by simp [Finset.sum_range_succ, cg]; norm_num
      rw [hc]
      have he := Real.add_one_le_exp (-(200 / Vr num den))
      have : 200 / Vr num den ≤ 200 / 455 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      nlinarith
    calc T ≤ 6 * gau (Vr num den) ((Gc num den : ℝ) + 1) := hT6
      _ ≤ 6 * (1 / (6 / 5 * 2 ^ 95)) := by gcongr
      _ ≤ 22 / 2 ^ 97 := by norm_num
      _ ≤ Scut num den / 2 ^ 97 := by gcongr

end Rime.Lemmas.Sampler.Analysis
