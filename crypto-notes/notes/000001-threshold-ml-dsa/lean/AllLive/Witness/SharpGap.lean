import AllLive.Witness.SharpRow
/-! # The gap between the envelopes of the stock row for 3 of 5, under the weight `e^(u²/4)` -/
namespace AllLive.Witness
open Finset MeasureTheory ProbabilityTheory MomentMatching
set_option exponentiation.threshold 500

def halves : List (ℕ × ℕ) := gaussTab unit (1 / 1600) 60 201
def halfAt (j : ℕ) : ℕ := (halves.getD ((j - 200 : ℤ).natAbs - 2) 0).2
def spread : ℕ := ((List.range 401).map fun j => (jumpZ j).natAbs * halfAt j).sum
theorem spread_le : spread * 8024 * 10 ^ 15 ≤ 14 * 6211 * (2 ^ 44 * (2 ^ 63 * unit)) := by decide +kernel
theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ range n, f j := rfl
attribute [local irreducible] unit halves stock3of5Table spread
theorem half_le {j : ℕ} (hj : j < 401) {θ : ℝ} (h : θ ∈ window stock3of5 j) :
    Real.exp (-(θ - stock3of5.B) ^ 2 / 4) ≤ halfAt j / unit := by
  have := (gaussTab_encl unit_pos (lam := 1 / 1600) (by norm_num [abs_of_pos]) (t := 60) (n := 201)
    (k := (j - 200 : ℤ).natAbs - 2) (by norm_num) (by omega)).2
  have U : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  rw [le_div_iff₀ U, mul_comm]
  unfold halfAt halves
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) U.le) this
  have B : stock3of5.B = 143 / 2000 := by norm_num [Row.B, stock3of5]
  have e : edge stock3of5 j = ((j : ℝ) - 200) / 20 := by simp only [edge, stock3of5]; push_cast; ring
  obtain ⟨h1, h2⟩ := h
  have η := εθ_le
  rw [e] at h1 h2; rw [B]
  have key : (((j - 200 : ℤ).natAbs - 2 : ℕ) : ℝ) / 20 ≤ |θ - 143 / 2000| := by
    rcases le_total 202 j with c | c
    · rw [show (j - 200 : ℤ).natAbs - 2 = j - 202 by omega, Nat.cast_sub c]; exact le_abs.2 (.inl (by push_cast; linarith))
    rcases le_total j 198 with c' | c'
    · rw [show (j - 200 : ℤ).natAbs - 2 = 198 - j by omega, Nat.cast_sub c']; exact le_abs.2 (.inr (by push_cast; linarith))
    · rw [show (j - 200 : ℤ).natAbs - 2 = 0 by omega]; simp
  have := pow_le_pow_left₀ (by positivity) key 2
  rw [sq_abs] at this; push_cast; linarith
theorem gap_weighted : Integrable (fun u => gap stock3of5 plain0.window u * Real.exp (u ^ 2 / 4)) γ1 ∧
    ∫ u, gap stock3of5 plain0.window u * Real.exp (u ^ 2 / 4) ∂γ1 ≤ 1.4e-14 := by
  have p := rateNear.1
  have p0 : 0 < stock3of5.p := by linarith
  have U : (0 : ℝ) < unit := by exact_mod_cast unit_pos
  have B : stock3of5.B = 143 / 2000 := by norm_num [Row.B, stock3of5]
  set c : ℕ → ℝ := fun j => 0.4012 / 0.6211 * (|jump stock3of5 j| * (halfAt j / unit))
  set I : ℕ → Set ℝ := fun j => Set.Ico (edge stock3of5 j - εθ + stock3of5.B) (edge stock3of5 j + εθ + stock3of5.B)
  have pt (u : ℝ) : pdf0 u • (gap stock3of5 plain0.window u * Real.exp (u ^ 2 / 4)) ≤ ∑ j ∈ range 401, (I j).indicator (fun _ => c j) u := by
    have g : gap stock3of5 plain0.window u = (env0.ψp (u - stock3of5.B) - env0.ψm (u - stock3of5.B)) *
        (Real.exp (stock3of5.B * u - stock3of5.B ^ 2 / 2) / stock3of5.p) := by simp only [gap, Rf]; ring
    have w : pdf0 u * (Real.exp (stock3of5.B * u - stock3of5.B ^ 2 / 2) / stock3of5.p * Real.exp (u ^ 2 / 4)) ≤
        0.4012 / 0.6211 * Real.exp (-(u - stock3of5.B - stock3of5.B) ^ 2 / 4) := by
      have e : Real.exp (-u ^ 2 / 2) * (Real.exp (stock3of5.B * u - stock3of5.B ^ 2 / 2) * Real.exp (u ^ 2 / 4)) =
          Real.exp (stock3of5.B ^ 2 / 2) * Real.exp (-(u - stock3of5.B - stock3of5.B) ^ 2 / 4) := by
        simp only [← Real.exp_add]; congr 1; ring
      have b : Real.exp (stock3of5.B ^ 2 / 2) ≤ 1.003 := by
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := stock3of5.B ^ 2 / 2) (by rw [B]; norm_num [abs_of_pos]))).2
        rw [B] at *; linarith
      calc _ ≤ 0.4 * Real.exp (-u ^ 2 / 2) * (Real.exp (stock3of5.B * u - stock3of5.B ^ 2 / 2) / 0.6211 * Real.exp (u ^ 2 / 4)) := by
            gcongr; exacts [pdf_le u, by linarith]
        _ = 0.4 / 0.6211 * (Real.exp (stock3of5.B ^ 2 / 2) * Real.exp (-(u - stock3of5.B - stock3of5.B) ^ 2 / 4)) := by rw [← e]; ring
        _ ≤ _ := by nlinarith [Real.exp_pos (-(u - stock3of5.B - stock3of5.B) ^ 2 / 4)]
    rw [smul_eq_mul, g, mul_assoc, mul_left_comm]
    refine (mul_le_mul (env_gap _) w (by have := gaussianPDFReal_nonneg 0 1 u; positivity)
      (sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    by_cases h : u - stock3of5.B ∈ window stock3of5 j
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ I j from ⟨by linarith [h.1], by linarith [h.2]⟩), mul_left_comm]
      have := half_le (mem_range.1 hj) h
      simp only [c]; gcongr
    · rw [Set.indicator_of_notMem h, zero_mul]; exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have nn (u : ℝ) : 0 ≤ pdf0 u • (gap stock3of5 plain0.window u * Real.exp (u ^ 2 / 4)) :=
    mul_nonneg (gaussianPDFReal_nonneg ..) (mul_nonneg (gap_nonneg p0 u) (Real.exp_pos _).le)
  have iI (j : ℕ) : Integrable ((I j).indicator fun _ => c j) := (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp [I]))
  have iS := integrable_finsetSum (range 401) fun j _ => iI j
  have mg := measurable_gap (r := stock3of5) (hm := plain0.window)
  constructor
  · rw [γ1, gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF]
    exact iS.mono' (Measurable.aestronglyMeasurable ((measurable_gaussianPDFReal 0 1).smul (by fun_prop)))
      (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (nn u)]; exact pt u)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ nn) iS (ae_of_all _ pt)).trans ?_
  rw [integral_finsetSum _ fun j _ => iI j]
  have e (j : ℕ) : ∫ u, (I j).indicator (fun _ => c j) u = 0.8024 / 0.6211 / (2 ^ 44 * (2 ^ 63 * unit)) * ((jumpZ j).natAbs * halfAt j : ℕ) := by
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (by linarith [εθ_pos]), smul_eq_mul]
    simp only [c, jump_eq, abs_div, εθ]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63)]
    field_simp; ring
  have s : spread = ∑ j ∈ range 401, (jumpZ j).natAbs * halfAt j := by
    delta spread; exact list_sum_range (fun j => (jumpZ j).natAbs * halfAt j) 401
  simp only [e]
  rw [← mul_sum, ← Nat.cast_sum, ← s, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) (mul_pos (by norm_num) U))]
  have := (Nat.cast_le (α := ℝ)).2 spread_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  generalize (2 : ℝ) ^ 44 * (2 ^ 63 * unit) = v at *
  linarith
theorem D0_sharp : 0 ≤ D0 stock3of5.B rule0 env0 ∧ D0 stock3of5.B rule0 env0 ≤ 1.4e-14 := by
  have p0 : 0 < stock3of5.p := by linarith [plain0.half]
  exact ⟨integral_nonneg (gap_nonneg p0), (integral_mono_of_nonneg (ae_of_all _ (gap_nonneg p0)) gap_weighted.1 (ae_of_all _ fun u =>
    le_mul_of_one_le_right (gap_nonneg p0 u) (Real.one_le_exp (by positivity)))).trans gap_weighted.2⟩
end AllLive.Witness
