import Rime.Proof.Lemmas.Sampler.Analysis7

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis

variable {num den : ℕ}

theorem J0.nJ_pos_eq (h : J0 num den) {g : ℕ} (hg1 : 1 ≤ g) (hg : g < 256) : nJ num den g = fJ num den g := by
  unfold nJ; rw [h.weights_eq]
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  congr 1; omega

theorem J0.nJ_zero_eq (h : J0 num den) : nJ num den 0 = 2 ^ 104 - ∑ g ∈ Finset.Ico 1 256, fJ num den g := by
  unfold nJ; rw [h.weights_eq]; rfl

theorem fJ_beyond {g : ℕ} (hg : g < 256) (hgG : Gc num den < g) : fJ num den g = 0 := by
  unfold fJ; rw [pJ_eq hg, if_neg (by omega)]; simp

theorem J0.fJ_eq_two (h : J0 num den) {g : ℕ} (hg1 : 1 ≤ g) (hgG : g ≤ Gc num den) :
    pJ num den g = 2 * EJ num den g := by
  rw [pJ_eq (by have := @Gc_le num den; omega), if_pos hgG, if_neg (by omega)]; ring

theorem J0.fJ_bounds (h : J0 num den) {g : ℕ} (hg1 : 1 ≤ g) (hgG : g ≤ Gc num den) :
    2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den - 1 < fJ num den g ∧
      (fJ num den g : ℝ) ≤ 2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den := by
  have hS := h.S_pos
  have e : ((pJ num den g * 2 ^ 104 : ℤ) : ℝ) = 2 * (EJ num den g : ℝ) * 2 ^ 104 := by
    rw [h.fJ_eq_two hg1 hgG]; push_cast; ring
  constructor
  · have := lt_fdiv (a := pJ num den g * 2 ^ 104) hS; rw [e] at this; exact this
  · have := fdiv_le (a := pJ num den g * 2 ^ 104) hS; rw [e] at this; exact this

theorem SJ_split : (SJ num den : ℝ) = EJ num den 0 + ∑ g ∈ Finset.Icc 1 (Gc num den), 2 * (EJ num den g : ℝ) := by
  rw [SJ_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : cg 0 = 1 := by simp [cg]
  rw [h0, one_mul]
  congr 1
  refine Finset.sum_congr (by ext g; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun g hg => ?_
  rw [Finset.mem_Icc] at hg
  unfold cg; rw [if_neg (by omega)]

theorem J0.P0_bounds (h : J0 num den) :
    (EJ num den 0 : ℝ) / SJ num den ≤ (nJ num den 0 : ℝ) / 2 ^ 104 ∧
      (nJ num den 0 : ℝ) / 2 ^ 104 ≤ (EJ num den 0 : ℝ) / SJ num den + 255 / 2 ^ 104 := by
  have hS : (0 : ℝ) < SJ num den := by exact_mod_cast h.S_pos
  rw [h.nJ_zero_eq]
  have hsplit : ∑ g ∈ Finset.Ico 1 256, fJ num den g = ∑ g ∈ Finset.Icc 1 (Gc num den), fJ num den g := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (Gc num den)) (fun g hg => by
      simp at hg ⊢; have := @Gc_le num den; omega)]
    intro g hg hgn; simp at hg hgn; exact fJ_beyond (by omega) (by omega)
  rw [hsplit]
  push_cast
  have hlow : ∀ g ∈ Finset.Icc 1 (Gc num den), 2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den - 1 < fJ num den g :=
    fun g hg => (h.fJ_bounds (Finset.mem_Icc.1 hg).1 (Finset.mem_Icc.1 hg).2).1
  have hup : ∀ g ∈ Finset.Icc 1 (Gc num den), (fJ num den g : ℝ) ≤ 2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den :=
    fun g hg => (h.fJ_bounds (Finset.mem_Icc.1 hg).1 (Finset.mem_Icc.1 hg).2).2
  have hsum_up := Finset.sum_le_sum hup
  have hsum_lo : ∑ g ∈ Finset.Icc 1 (Gc num den), (2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den - 1) ≤
      ∑ g ∈ Finset.Icc 1 (Gc num den), (fJ num den g : ℝ) := Finset.sum_le_sum fun g hg => (hlow g hg).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hsum_lo
  have hE : ∑ g ∈ Finset.Icc 1 (Gc num den), 2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den =
      2 ^ 104 * (((SJ num den : ℝ) - EJ num den 0) / SJ num den) := by
    rw [← Finset.sum_div, ← Finset.sum_mul, SJ_split]; field_simp; ring
  rw [hE] at hsum_up hsum_lo
  have hG : ((Gc num den + 1 - 1 : ℕ) : ℝ) ≤ 255 := by have := @Gc_le num den; simp; exact_mod_cast this
  have e1 : 2 ^ 104 * (((SJ num den : ℝ) - EJ num den 0) / SJ num den) = 2 ^ 104 - 2 ^ 104 * ((EJ num den 0 : ℝ) / SJ num den) := by
    field_simp
  rw [e1] at hsum_up hsum_lo
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have : ((EJ num den 0 : ℝ) / SJ num den + 255 / 2 ^ 104) * 2 ^ 104 = 2 ^ 104 * ((EJ num den 0 : ℝ) / SJ num den) + 255 := by
      field_simp
    rw [this]; linarith

end Rime.Lemmas.Sampler.Analysis
