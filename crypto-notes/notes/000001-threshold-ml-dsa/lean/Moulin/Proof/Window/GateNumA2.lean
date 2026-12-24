import Moulin.Proof.Window.GateNumA1

namespace Moulin.Proof.Window.NumA
open Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

lemma topB (h : Bund P k) (t : Fin 3) : |tR P t - tI k t| ≤ δtv * tI k t := by
  obtain ⟨ha, hb⟩ := bx h
  have hc1 : (P.ctop.1 : ℝ) = 14379542418763 := by rw [h.top]; norm_num
  have hc2 : (P.ctop.2 : ℝ) = 2514429550063 := by rw [h.top]; norm_num
  have ha0 : (0 : ℝ) < 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 := by norm_num
  have hx0 : 0 < xI k := ha0.trans_le ha
  fin_cases t
  · show |(1 - (P.ctop.1 : ℝ) / 2 ^ 46) - xI k ^ 0 / (1 + xI k + xI k ^ 2)| ≤
      δtv * (xI k ^ 0 / (1 + xI k + xI k ^ 2))
    rw [hc1]
    have hco : (0 : ℝ) ≤ 1 - (14379542418763 : ℝ) / 2 ^ 46 := by norm_num
    refine rel_of (by positivity) (g := (1 - (14379542418763 : ℝ) / 2 ^ 46) * (1 + xI k + xI k ^ 2))
      (by field_simp) ?_
    refine absBetween
      (u := (1 - (14379542418763 : ℝ) / 2 ^ 46) * (1 + 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 + (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2))
      (w := (1 - (14379542418763 : ℝ) / 2 ^ 46) * (1 + 1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2 + (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2))
      ?_ ?_ (by rw [abs_le]; norm_num [δtv]) (by rw [abs_le]; norm_num [δtv])
    · exact mul_le_mul_of_nonneg_left (by nlinarith [ha, ha0]) hco
    · exact mul_le_mul_of_nonneg_left (by nlinarith [hb, hx0]) hco
  · show |((P.ctop.1 : ℝ) - P.ctop.2) / 2 ^ 46 - xI k ^ 1 / (1 + xI k + xI k ^ 2)| ≤
      δtv * (xI k ^ 1 / (1 + xI k + xI k ^ 2))
    rw [hc1, hc2]
    have hco : (0 : ℝ) ≤ ((14379542418763 : ℝ) - 2514429550063) / 2 ^ 46 := by norm_num
    refine rel_of (by positivity)
      (g := ((14379542418763 : ℝ) - 2514429550063) / 2 ^ 46 * (1 / xI k + 1 + xI k))
      (by field_simp) ?_
    have i1 : 1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ≤ 1 / xI k := one_div_le_one_div_of_le hx0 hb
    have i2 : 1 / xI k ≤ 1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) := one_div_le_one_div_of_le ha0 ha
    refine absBetween
      (u := ((14379542418763 : ℝ) - 2514429550063) / 2 ^ 46 * (1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) + 1 + 1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2))
      (w := ((14379542418763 : ℝ) - 2514429550063) / 2 ^ 46 * (1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) + 1 + 1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2))
      ?_ ?_ (by rw [abs_le]; norm_num [δtv]) (by rw [abs_le]; norm_num [δtv])
    · exact mul_le_mul_of_nonneg_left (by linarith) hco
    · exact mul_le_mul_of_nonneg_left (by linarith) hco
  · show |(P.ctop.2 : ℝ) / 2 ^ 46 - xI k ^ 2 / (1 + xI k + xI k ^ 2)| ≤
      δtv * (xI k ^ 2 / (1 + xI k + xI k ^ 2))
    rw [hc2]
    have hco : (0 : ℝ) ≤ (2514429550063 : ℝ) / 2 ^ 46 := by norm_num
    refine rel_of (by positivity)
      (g := (2514429550063 : ℝ) / 2 ^ 46 * (1 / xI k ^ 2 + 1 / xI k + 1))
      (by field_simp) ?_
    have i1 : 1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ≤ 1 / xI k := one_div_le_one_div_of_le hx0 hb
    have i2 : 1 / xI k ≤ 1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) := one_div_le_one_div_of_le ha0 ha
    have i3 : 1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2 ≤ 1 / xI k ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le hb 2)
    have i4 : 1 / xI k ^ 2 ≤ 1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha0.le ha 2)
    refine absBetween
      (u := (2514429550063 : ℝ) / 2 ^ 46 * (1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2 + 1 / (1 / ((21722819869944073574880705352744424766797 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) + 1))
      (w := (2514429550063 : ℝ) / 2 ^ 46 * (1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) ^ 2 + 1 / (1 / ((21722819869944073574880705390651921388407 : ℝ) / 10000000000000000000000000000000000000000) ^ 2) + 1))
      ?_ ?_ (by rw [abs_le]; norm_num [δtv]) (by rw [abs_le]; norm_num [δtv])
    · exact mul_le_mul_of_nonneg_left (by linarith) hco
    · exact mul_le_mul_of_nonneg_left (by linarith) hco

lemma dHi : (∏ i, (1 + δbv i)) * (1 + δtv) ≤ 1 + δv := by
  simp [Fin.prod_univ_succ, δbv, δtv, δv]; norm_num
lemma dLo : 1 - δv ≤ (∏ i, (1 - δbv i)) * (1 - δtv) := by
  simp [Fin.prod_univ_succ, δbv, δtv, δv]; norm_num

lemma ripA (h : Bund P k) : ripB k ≤ 35 / 10 ^ 16 := by
  have hl := hlam h
  have h0 : (0 : ℝ) ≤ k.lam := by rw [hl]; norm_num
  have h1 : k.lam ≤ 1 := by rw [hl]; norm_num
  have e1 := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  have e0 : 1 ≤ Real.exp k.lam := Real.one_le_exp h0
  have he : Real.exp k.lam - 1 ≤ k.lam + k.lam ^ 2 := by
    simp [Finset.sum_range_succ] at e1; nlinarith
  unfold ripB hU
  have hnn : 0 ≤ (Real.exp k.lam - 1) * 2 ^ 31 / 4 := by
    have := sub_nonneg.2 e0; positivity
  calc 2 * (4 / 3) * ((Real.exp k.lam - 1) * 2 ^ 31 / 4) ^ 4
      ≤ 2 * (4 / 3) * ((k.lam + k.lam ^ 2) * 2 ^ 31 / 4) ^ 4 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn ?_ 4) (by norm_num)
        linarith
    _ ≤ 35 / 10 ^ 16 := by rw [hl]; norm_num

lemma bEk (h : Bund P k) (i : Fin 11) : Real.exp (k.lam * 2 ^ (31 + i.val)) ≤ hiv i := by
  rw [hlam h]
  fin_cases i
  exacts [bE0.2, bE1.2, bE2.2, bE3.2, bE4.2, bE5.2, bE6.2, bE7.2, bE8.2, bE9.2, bE10.2]

lemma geomE {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ∑ u : Fin n, Real.exp (l * u.val) = (Real.exp (l * n) - 1) / (Real.exp l - 1) := by
  have hne : Real.exp l ≠ 1 := by
    have := Real.add_one_lt_exp (ne_of_gt hl); intro h'; linarith
  rw [Fin.sum_univ_eq_sum_range (fun u => Real.exp (l * u)) n]
  have : ∀ u : ℕ, Real.exp (l * u) = Real.exp l ^ u := fun u => by rw [mul_comm, Real.exp_nat_mul]
  simp only [this]
  rw [geom_sum_eq hne, ← Real.exp_nat_mul, mul_comm]

lemma fh0U (h : Bund P k) : fh0 k ≤ ((((250189470742027039110481048053708520963 : ℝ) / 250000000000000000000000000000000000000) - 1) / (1 / 2834602974720) / 2 ^ 31) ^ 4 := by
  have hl := hlam h
  have hl0 : 0 < k.lam := by rw [hl]; norm_num
  unfold fh0 hU
  rw [geomE hl0]
  have hE0 : Real.exp (k.lam * ((2 ^ 31 : ℕ) : ℝ)) ≤ ((250189470742027039110481048053708520963 : ℝ) / 250000000000000000000000000000000000000) := by
    have := bE0.2
    rw [hl]; push_cast; convert this using 2; norm_num
  have hE1 : 1 ≤ Real.exp (k.lam * ((2 ^ 31 : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
  have hd : k.lam ≤ Real.exp k.lam - 1 := by have := Real.add_one_le_exp k.lam; linarith
  have hn : 0 ≤ (Real.exp (k.lam * ((2 ^ 31 : ℕ) : ℝ)) - 1) / (Real.exp k.lam - 1) / 2 ^ 31 :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  refine pow_le_pow_left₀ hn ?_ 4
  rw [← hl]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact div_le_div₀ (by norm_num) (by linarith) hl0 hd

end Moulin.Proof.Window.NumA
