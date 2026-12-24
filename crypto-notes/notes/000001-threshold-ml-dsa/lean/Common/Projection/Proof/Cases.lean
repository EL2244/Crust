import Common.Projection.Proof.Near

/-! # The first two cases of one coordinate, s = 1 and 1 <= s <= 2. -/

open scoped BigOperators Real

namespace Common.Projection

lemma sq_le_of_abs {u b : ℝ} (hb : 0 ≤ b) (h : b ≤ |u|) : b ^ 2 ≤ u ^ 2 := by
  rw [← sq_abs u]; exact pow_le_pow_left₀ hb h 2

lemma abs_le_of_sq {u b : ℝ} (hb : 0 ≤ b) (h : u ^ 2 ≤ b ^ 2) : |u| ≤ b := by
  by_contra hc; push Not at hc
  have : b ^ 2 < |u| ^ 2 := by nlinarith
  rw [sq_abs] at this; linarith

/-- a (Q - x)^2 >= 2.5 k^2 when Q - x >= k b. -/
lemma sc_ge {b d k : ℝ} (hb : 0 < b) (hk : 0 ≤ k) (hd : k * b ≤ d) : 5 / 2 * k ^ 2 ≤ sc b * d ^ 2 := by
  rw [sc_mul hb]
  have h1 : (k * b) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have : k ^ 2 ≤ d ^ 2 / b ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith

lemma theta_ge (a Q x : ℝ) (ha : 0 < a) (hQ : 0 < Q) : Real.exp (-a * x ^ 2) ≤ theta a Q x := by
  have h := (summable_theta_terms ha hQ x).le_tsum 0 (fun j _ => (Real.exp_pos _).le)
  unfold theta; simpa using h

/-- Hop 3a. -/
theorem caseA_holds : CaseA := by
  intro Q b hb h4 u hu hQu
  have ha := sc_pos hb
  have hQ : 0 < Q := by linarith
  have h40 := h40_of hb h4
  have hs := hasSum_cos2 ha hQ u
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have t0 := theta0_le ha hQ h40
  have tu := theta_le ha hQ h40 hQu
  have e1 : Real.exp (-sc b * u ^ 2) ≤ Real.exp (-(5 / 2)) := by
    apply Real.exp_le_exp.mpr
    have := sc_ge hb (k := 1) (d := |u|) (by norm_num) (by linarith)
    rw [sq_abs] at this; linarith
  have e2 : Real.exp (-sc b * (Q - |u|) ^ 2) ≤ Real.exp (-10) := by
    apply Real.exp_le_exp.mpr
    have := sc_ge hb (k := 2) (d := Q - |u|) (by norm_num) (by linarith)
    linarith
  have n25 := exp25_le
  have n10 := exp10_le
  have n40 := exp40_le
  unfold rho
  linarith

lemma rpow_interp {y s : ℝ} (hy : 0 ≤ y) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    y ^ s ≤ (2 - s) * y + (s - 1) * y ^ 2 := by
  rcases eq_or_lt_of_le hy with h | h
  · subst h; rw [Real.zero_rpow (by linarith)]; simp
  have hg := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - s) (w₂ := s - 1) (p₁ := y) (p₂ := y ^ 2)
    (by linarith) (by linarith) hy (by positivity) (by ring)
  have : y ^ (2 - s) * (y ^ 2) ^ (s - 1) = y ^ s := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy, ← Real.rpow_add h]; congr 1; push_cast; ring
  rw [this] at hg; exact hg

/-- Hop 3b. -/
theorem caseB_holds : CaseB := by
  intro Q b hb h4 u s hs1 hs2 hsu
  have ha := sc_pos hb
  have hQ : 0 < Q := by linarith
  have h40 := h40_of hb h4
  have hu2 : u ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg u]
  have habs : |u| ≤ b := abs_le_of_sq hb.le hu2
  set g : ℤ → ℝ := fun n => (2 - s) * (cf (sc b) Q n * Real.cos (π * n * u / Q) ^ 2) +
    (s - 1) * (cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ 2) with hg
  have hgs : HasSum g ((2 - s) * ((theta (sc b) Q 0 + theta (sc b) Q u) / 2) +
      (s - 1) * ((3 * theta (sc b) Q 0 + 4 * theta (sc b) Q u + theta (sc b) Q (2 * u)) / 8)) :=
    ((hasSum_cos2 ha hQ u).mul_left (2 - s)).add ((hasSum_cos4 ha hQ u).mul_left (s - 1))
  have hle : ∀ n : ℤ, cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s ≤ g n := by
    intro n
    have hc := cf_nonneg (sc b) Q hQ n
    have := rpow_interp (sq_nonneg (Real.cos (π * n * u / Q))) hs1 hs2
    simp only [hg]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have hnn : ∀ n : ℤ, 0 ≤ cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s := fun n =>
    mul_nonneg (cf_nonneg _ _ hQ n) (Real.rpow_nonneg (sq_nonneg _) _)
  have hsum := Summable.of_nonneg_of_le hnn hle hgs.summable
  refine ⟨hsum, ?_⟩
  refine (Summable.tsum_le_tsum hle hsum hgs.summable).trans ?_
  rw [hgs.tsum_eq]
  -- the three values of Theta
  have t0 := theta0_le ha hQ h40
  have tu := theta_le ha hQ h40 (x := u) (by linarith)
  have t2 := theta_le ha hQ h40 (x := 2 * u) (by rw [abs_mul]; norm_num; linarith)
  have hus : sc b * u ^ 2 = 5 / 2 * s⁻¹ := by
    rw [sc_mul hb]; have : u ^ 2 / b ^ 2 = s⁻¹ := by
      rw [← hsu]; field_simp
      rcases eq_or_ne u 0 with h | h
      · subst h; simp at hsu; nlinarith
      · field_simp
    rw [this]
  have eu : Real.exp (-sc b * u ^ 2) ≤ Real.exp (-(5 / 2)) + 8 / 5 * Real.exp (-2) * (s - 1) := by
    have := exp_chord hs1
    rw [show -sc b * u ^ 2 = -(5 / 2) * s⁻¹ by rw [neg_mul, hus]; ring]; exact this
  have eQ : Real.exp (-sc b * (Q - |u|) ^ 2) ≤ Real.exp (-20) := by
    apply Real.exp_le_exp.mpr
    have := sc_ge hb (k := 3) (d := Q - |u|) (by norm_num) (by linarith)
    linarith
  have e2u : Real.exp (-sc b * (2 * u) ^ 2) ≤ Real.exp (-5) := by
    apply Real.exp_le_exp.mpr
    have : 5 ≤ sc b * (2 * u) ^ 2 := by
      rw [show sc b * (2 * u) ^ 2 = 4 * (sc b * u ^ 2) by ring, hus]
      rw [show 4 * (5 / 2 * s⁻¹) = 10 / s by field_simp; ring, le_div_iff₀ (by linarith)]; linarith
    linarith
  have e2Q : Real.exp (-sc b * (Q - |2 * u|) ^ 2) ≤ Real.exp (-10) := by
    apply Real.exp_le_exp.mpr
    have := sc_ge hb (k := 2) (d := Q - |2 * u|) (by norm_num) (by rw [abs_mul]; norm_num; linarith)
    linarith
  have n25 := exp25_le
  have n10 := exp10_le
  have n20 := exp20_le
  have n40 := exp40_le
  have n2 := exp2_le
  have n5 := exp5_le
  set A0 := theta (sc b) Q 0
  set Au := theta (sc b) Q u
  set A2 := theta (sc b) Q (2 * u)
  set C := 8 / 5 * Real.exp (-2) with hC
  set x := s - 1 with hx
  have hx0 : 0 ≤ x := by linarith
  -- Au <= U0 + C x, U0 without s
  set U0 := Real.exp (-(5 / 2)) + Real.exp (-20) + 4 * Real.exp (-40)
  have hAu : Au ≤ U0 + C * x := by linarith
  have hA2 : A2 ≤ Real.exp (-5) + Real.exp (-10) + 4 * Real.exp (-40) := by linarith
  have hid : (2 - s) * ((A0 + Au) / 2) + (s - 1) * ((3 * A0 + 4 * Au + A2) / 8) =
      (A0 + Au) / 2 + x * ((A2 - A0) / 8) := by rw [hx]; ring
  rw [hid]
  have hA0' : A0 ≥ 1 := by
    have := theta_ge (sc b) Q 0 ha hQ
    simpa using this
  have hK : x * ((A2 - A0) / 8) + x * (C / 2) ≤ 0 := by
    have : (A2 - A0) / 8 + C / 2 ≤ 0 := by rw [hC]; linarith
    nlinarith
  have : (A0 + Au) / 2 ≤ (A0 + U0) / 2 + x * (C / 2) := by nlinarith
  unfold rho
  linarith

end Common.Projection
