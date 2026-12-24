import Ogive.Proof.Plan.Score
import Common.Tools.GaussMass
/-! # The mass of the floor of a normal variable plus a smooth dither, from below -/
noncomputable section
namespace Ogive.Ints.Mix
open Common Common.Gauss Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A move of mean zero and size at most 1 lowers the mean of the Gaussian weight by a term of second order alone. -/
theorem mean_zero {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) {e : ℝ → ℝ} (he : ContinuousOn e (Icc a b)) (h0 : ∫ t in a..b, e t = 0)
    (h1 : ∀ t ∈ Icc a b, |e t| ≤ 1) (x : ℝ) : (b - a) * ((1 - 1 / (2 * s ^ 2)) * rho s x) ≤ ∫ t in a..b, rho s (x + e t) := by
  have he' : ContinuousOn e (uIcc a b) := by rwa [uIcc_of_le hab]
  have ie := he'.intervalIntegrable (μ := volume)
  have c : ContinuousOn (fun t => rho s (x + e t)) (uIcc a b) := by unfold rho; fun_prop
  have low (t : ℝ) (ht : t ∈ Icc a b) : (1 - 1 / (2 * s ^ 2)) * rho s x - rho s x * x / s ^ 2 * e t ≤ rho s (x + e t) := by
    have e1 : rho s (x + e t) = rho s x * exp (-(x * e t / s ^ 2) - e t ^ 2 / (2 * s ^ 2)) := by
      rw [rho, rho, ← exp_add]; congr 1; field_simp; ring
    have sq : e t ^ 2 / (2 * s ^ 2) ≤ 1 / (2 * s ^ 2) := by
      gcongr; exact (sq_le_one_iff_abs_le_one _).2 (h1 t ht)
    calc _ = rho s x * (1 - x * e t / s ^ 2 - 1 / (2 * s ^ 2)) := by ring
      _ ≤ _ := by
        rw [e1]
        exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(x * e t / s ^ 2) - e t ^ 2 / (2 * s ^ 2))]) (rho_pos _ _).le
  refine le_trans (le_of_eq ?_)
    (intervalIntegral.integral_mono_on hab (intervalIntegrable_const.sub (ie.const_mul _)) c.intervalIntegrable low)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ie.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, h0]
  simp

/-- The mass of the floor of a normal variable. -/
theorem floor_mass {s : ℝ} (s0 : 0 < s) (a : ℝ) (n : ℤ) :
    ENNReal.ofReal ((1 - 1 / (2 * s ^ 2)) * rho s (a - n - 1 / 2) / (s * √(2 * π))) ≤ gaussianReal 0 1 {ξ | ⌊a - s * ξ⌋ = n} := by
  set x : ℝ := a - n - 1 / 2 with hx
  have eq : {ξ : ℝ | ⌊a - s * ξ⌋ = n} = Ioc ((x - 1 / 2) / s) ((x + 1 / 2) / s) := by
    ext ξ
    rw [mem_ofPred_eq, Int.floor_eq_iff, mem_Ioc, div_lt_iff₀ s0, le_div_iff₀ s0]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have le' : (x - 1 / 2) / s ≤ (x + 1 / 2) / s := by gcongr; linarith
  rw [eq, gaussianReal_apply_eq_integral 0 one_ne_zero, ← intervalIntegral.integral_of_le le']
  refine ENNReal.ofReal_le_ofReal ?_
  have sub := intervalIntegral.integral_comp_add_div (a := -1 / 2) (b := 1 / 2) (gaussianPDFReal 0 1) s0.ne' (x / s)
  have e (t : ℝ) : gaussianPDFReal 0 1 (x / s + t / s) = (√(2 * π))⁻¹ * rho s (x + t) := by
    simp only [gaussianPDFReal, rho, NNReal.coe_one, mul_one, sub_zero]
    congr 2; field_simp
  simp only [e, intervalIntegral.integral_const_mul, smul_eq_mul] at sub
  rw [show (x - 1 / 2) / s = x / s + -1 / 2 / s by ring, show (x + 1 / 2) / s = x / s + 1 / 2 / s by ring,
    div_le_iff₀ (by positivity), mul_comm _ (s * _), mul_comm s, mul_assoc, ← sub, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have := mean_zero s0 (a := -1 / 2) (b := 1 / 2) (e := fun t => t) (by norm_num) continuousOn_id (by rw [integral_id]; norm_num)
    (fun t ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) x
  rwa [show (1 / 2 : ℝ) - -1 / 2 = 1 by norm_num, one_mul] at this

variable {D : ℝ → ℝ} {N : ℕ}
/-- The mean of D over the cell k of N equal cells of [0, 1]. -/
def mid (D : ℝ → ℝ) (N k : ℕ) : ℝ := N * ∫ u in (k / N : ℝ)..((k + 1 : ℕ) / N), D u
/-- The function D moves by at most 1/2 inside a cell. -/
def Slow (D : ℝ → ℝ) (N : ℕ) : Prop := ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u - D v| ≤ N / 2 * |u - v|

theorem cell_sub (hN : 0 < N) {k : ℕ} (hk : k < N) : Icc (k / N : ℝ) ((k + 1 : ℕ) / N) ⊆ Icc 0 1 :=
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  Icc_subset_Icc (by positivity) ((div_le_one p).2 (by exact_mod_cast hk))
theorem cell_len (N k : ℕ) : ((k + 1 : ℕ) / N : ℝ) - k / N = 1 / N := by push_cast; ring
theorem cell_le (N k : ℕ) : (k / N : ℝ) ≤ (k + 1 : ℕ) / N := by
  have := cell_len N k
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith
theorem cell_int (hN : 0 < N) (hD : ContinuousOn D (Icc 0 1)) {k : ℕ} (hk : k < N) :
    IntervalIntegrable D volume (k / N) ((k + 1 : ℕ) / N) :=
  (hD.mono (by rw [uIcc_of_le (cell_le N k)]; exact cell_sub hN hk)).intervalIntegrable

theorem mid_near (hN : 0 < N) (hD : ContinuousOn D (Icc 0 1)) (slow : Slow D N) {k : ℕ} (hk : k < N) {u : ℝ}
    (hu : u ∈ Icc (k / N : ℝ) ((k + 1 : ℕ) / N)) : |D u - mid D N k| ≤ 1 / 2 := by
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have len := cell_len N k
  have e : D u - mid D N k = N * ∫ v in (k / N : ℝ)..((k + 1 : ℕ) / N), (D u - D v) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (cell_int hN hD hk), intervalIntegral.integral_const, len, mid,
      smul_eq_mul]
    field_simp
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k / N : ℝ)) (b := (k + 1 : ℕ) / N) (C := 1 / 2)
    (f := fun v => D u - D v) fun v hv => by
      rw [uIoc_of_le (cell_le N k)] at hv
      refine (slow u (cell_sub hN hk hu) v (cell_sub hN hk (Ioc_subset_Icc_self hv))).trans ?_
      have : |u - v| ≤ 1 / N := abs_le.2 ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
      calc _ ≤ N / 2 * (1 / N : ℝ) := by gcongr
        _ = _ := by field_simp
  rw [len, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at b
  rw [e, abs_mul, abs_of_pos p]
  calc _ ≤ N * (1 / 2 * (1 / N) : ℝ) := by gcongr
    _ = _ := by field_simp

theorem cell_mean {s : ℝ} (hs : 0 < s) (hN : 0 < N) (hD : ContinuousOn D (Icc 0 1)) (slow : Slow D N) {k : ℕ} (hk : k < N) (x : ℝ) :
    1 / N * ((1 - 1 / (2 * s ^ 2)) * rho s (x + mid D N k)) ≤ ∫ u in (k / N : ℝ)..((k + 1 : ℕ) / N), rho s (x + D u) := by
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have := mean_zero hs (cell_le N k) (e := fun u => D u - mid D N k) ((hD.mono (cell_sub hN hk)).sub continuousOn_const)
    (by
      rw [intervalIntegral.integral_sub (cell_int hN hD hk) intervalIntegrable_const, intervalIntegral.integral_const, cell_len N, mid,
        smul_eq_mul]
      field_simp; ring)
    (fun u hu => (mid_near hN hD slow hk hu).trans (by norm_num)) (x + mid D N k)
  simpa only [cell_len N, add_add_sub_cancel] using this

/-- The mass of ⌊C - s ξ + D(U)⌋ lies above a mixture of normal densities, one for each cell of U. -/
theorem fine_mass {s : ℝ} (hs : 1 ≤ s) (hN : 0 < N) (hD : ContinuousOn D (Icc 0 1)) (mD : Measurable D) (slow : Slow D N)
    (C : ℝ) (n : ℤ) :
    ENNReal.ofReal (∑ k ∈ Finset.range N, 1 / N * ((1 - 1 / (2 * s ^ 2)) ^ 2 * rho s (C - n - 1 / 2 + mid D N k) / (s * √(2 * π)))) ≤
      (gaussianReal 0 1).prod (volume : Measure unitInterval) {x | ⌊C - s * x.1 + D x.2⌋ = n} := by
  have s0 : 0 < s := by linarith
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  have c0 : 0 ≤ 1 - 1 / (2 * s ^ 2) := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  set K : ℝ := (1 - 1 / (2 * s ^ 2)) / (s * √(2 * π)) with hK
  have K0 : 0 ≤ K := by positivity
  let F (u : ℝ) : ℝ := K * rho s (C - n - 1 / 2 + D u)
  have cF : ContinuousOn F (Icc 0 1) := by unfold F rho; fun_prop
  have mF : Measurable fun u => ENNReal.ofReal (F u) := by unfold F rho; fun_prop
  have m : MeasurableSet {x : ℝ × unitInterval | ⌊C - s * x.1 + D x.2⌋ = n} :=
    (show Measurable fun x : ℝ × unitInterval => ⌊C - s * x.1 + D x.2⌋ by fun_prop) (measurableSet_singleton n)
  rw [Measure.prod_apply_symm m]
  calc _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, ∫ u in (k / N : ℝ)..((k + 1 : ℕ) / N), F u) := by
        refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k hk => ?_)
        rw [intervalIntegral.integral_const_mul]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cell_mean s0 hN hD slow (Finset.mem_range.1 hk) _) K0)
        rw [hK]; ring
    _ = ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (F u) := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k / N : ℝ)) fun k hk => cell_int hN cF hk,
          Nat.cast_zero, zero_div, div_self p.ne', intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal (cF.integrableOn_compact isCompact_Icc)
            (Filter.Eventually.of_forall fun u => mul_nonneg K0 (rho_pos _ _).le)]
    _ = ∫⁻ U : unitInterval, ENNReal.ofReal (F U) := (unitInterval.measurePreserving_coe.lintegral_comp mF).symm
    _ ≤ _ := lintegral_mono fun U => by
        have := floor_mass s0 (C + D U) n
        refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
        · congr 1; simp only [F, hK]; rw [show C + D U - n - 1 / 2 = C - n - 1 / 2 + D U by ring]; ring
        · congr 1; ext ξ; simp only [mem_ofPred_eq, mem_preimage]; rw [show C + D U - s * ξ = C - s * ξ + D U by ring]
end Ogive.Ints.Mix
