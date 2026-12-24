import RoomLocal.Statement.Lift
import Common.Ladder.Proof.Deconvolve
import Common.Tools.GaussMeasure
/-! # A wider discrete Gaussian is a mixture of narrower ones, so its moment of classes is no larger -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Common.Gauss Common.Ladder Finset Real MeasureTheory
open scoped ENNReal

/-- The moment of the nine classes of one coefficient. -/
def moment (a c β : ℝ) : ℝ≥0∞ := (∑ r : Fin 9, (9 * classMass 9 (gauss a c) r.val) ^ β) / 9
theorem measurable_rho (s : ℝ) : Measurable (rho s) := by unfold rho; fun_prop
/-- The weight of width `b` is a mean of weights of width `a < b` over their centres. -/
theorem weight_mix {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ u x : ℝ,
    ∫⁻ v, ENNReal.ofReal (rho √(b ^ 2 - a ^ 2) (v - u)) * .ofReal (rho a (x - v)) = C * .ofReal (rho b (x - u)) := by
  have hb : 0 < b := ha.trans hab
  have hs : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set k := b ^ 2 / (2 * ((b ^ 2 - a ^ 2) * a ^ 2))
  have k0 : 0 < k := by positivity
  refine ⟨∫⁻ v : ℝ, ENNReal.ofReal (exp (-k * v ^ 2)), ?_, (integrable_exp_neg_mul_sq k0).lintegral_lt_top.ne, fun u x => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq k0) (ae_of_all _ fun _ => (exp_pos _).le), integral_gaussian]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← lintegral_sub_right_eq_self (fun v : ℝ => ENNReal.ofReal (exp (-k * v ^ 2))) (u + (b ^ 2 - a ^ 2) * (x - u) / b ^ 2),
    ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (rho_pos _ _).le, ← ENNReal.ofReal_mul (exp_pos _).le, rho, rho, rho, ← exp_add, ← exp_add, sq_sqrt hs.le]
  congr 2; simp only [k]; field_simp; ring
theorem theta_mul_class {a : ℝ} (ha : 0 < a) (v : ℝ) (r : ℤ) :
    ENNReal.ofReal (theta a v) * classMass 9 (gauss a v) r = ∑' k : ℤ, ENNReal.ofReal (rho a ((r + (9 : ℕ) * k : ℤ) - v)) := by
  rw [classMass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [gauss_apply ha.ne', ← ENNReal.ofReal_mul (theta_pos ha v).le, mul_div_cancel₀ _ (theta_pos ha v).ne']
theorem measurable_class {a : ℝ} (ha : 0 < a) (r : ℤ) : Measurable fun v => classMass 9 (gauss a v) r := by
  unfold classMass
  simp only [gauss_apply ha.ne']
  exact Measurable.tsum fun k => (((measurable_rho a).comp (by fun_prop)).div (measurable_theta a)).ennreal_ofReal
theorem moment_le {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : 1 < β) (u : ℝ) : moment b u β ≤ ⨆ c, moment a c β := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_iSup (fun c => moment a c β) u
  have hb : 0 < b := ha.trans hab
  obtain ⟨C, C0, C1, hC⟩ := weight_mix ha hab
  set g : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (rho √(b ^ 2 - a ^ 2) (v - u))
  set w : ℝ → ℝ≥0∞ := fun v => g v * .ofReal (theta a v)
  have mg : Measurable g := ((measurable_rho _).comp (by fun_prop)).ennreal_ofReal
  have mw : Measurable w := mg.mul (measurable_theta a).ennreal_ofReal
  have mr (x : ℝ) : Measurable fun v => g v * ENNReal.ofReal (rho a (x - v)) :=
    mg.mul ((measurable_rho _).comp (by fun_prop)).ennreal_ofReal
  set Z := C * ENNReal.ofReal (theta b u)
  have Z0 : Z ≠ 0 := mul_ne_zero C0 (ENNReal.ofReal_pos.2 (theta_pos hb u)).ne'
  have Z1 : Z ≠ ⊤ := ENNReal.mul_ne_top C1 ENNReal.ofReal_ne_top
  have tot : ∫⁻ v, w v = Z := by
    simp only [w, Z, ← tsum_weights ha.ne', ← tsum_weights hb.ne', ← ENNReal.tsum_mul_left]
    exact (lintegral_tsum fun x : ℤ => (mr x).aemeasurable).trans (tsum_congr fun x => hC u x)
  have cls (r : ℤ) : ∫⁻ v, w v * classMass 9 (gauss a v) r = Z * classMass 9 (gauss b u) r := by
    simp only [w, Z, mul_assoc, theta_mul_class ha, theta_mul_class hb, ← ENNReal.tsum_mul_left]
    exact (lintegral_tsum fun k : ℤ => (mr _).aemeasurable).trans (tsum_congr fun k => hC u _)
  have β0 : 0 < β := by linarith
  have jensen (r : ℤ) : Z * (9 * classMass 9 (gauss b u) r) ^ β ≤ ∫⁻ v, w v * (9 * classMass 9 (gauss a v) r) ^ β := by
    have mc := (measurable_class ha r).const_mul 9
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume) (f := fun v => w v * (9 * classMass 9 (gauss a v) r) ^ β) (g := w)
      (mw.mul (mc.pow_const β)).aemeasurable mw.aemeasurable (p := 1 / β) (q := 1 - 1 / β) (by positivity)
      (sub_nonneg.2 ((div_le_one β0).2 hβ.le)) (by ring)
    have e (v : ℝ) : (w v * (9 * classMass 9 (gauss a v) r) ^ β) ^ (1 / β) * w v ^ (1 - 1 / β) = 9 * (w v * classMass 9 (gauss a v) r) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel β0.ne', ENNReal.rpow_one, mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (sub_nonneg.2 ((div_le_one β0).2 hβ.le)), add_sub_cancel, ENNReal.rpow_one]
      ring
    simp only [e] at h
    rw [lintegral_const_mul' _ _ (by simp), cls, tot] at h
    have h2 := ENNReal.rpow_le_rpow h β0.le
    rw [ENNReal.mul_rpow_of_nonneg _ (Z ^ _) β0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel β0.ne', ENNReal.rpow_one,
      mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ β0.le, show (1 - 1 / β) * β = β - 1 by field_simp] at h2
    have z : Z ^ β = Z ^ (β - 1) * Z := by
      conv_lhs => rw [show β = β - 1 + 1 by ring, ENNReal.rpow_add _ _ Z0 Z1, ENNReal.rpow_one]
    rw [z, mul_assoc, mul_comm _ (Z ^ (β - 1))] at h2
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 Z0) Z1).ne' (ENNReal.rpow_ne_top_of_nonneg (by linarith) Z1)).1 h2
  refine (ENNReal.mul_le_mul_iff_right Z0 Z1).1 ?_
  calc Z * moment b u β = (∑ r : Fin 9, Z * (9 * classMass 9 (gauss b u) r.val) ^ β) / 9 := by rw [moment, ← mul_sum, mul_div_assoc]
    _ ≤ (∑ r : Fin 9, ∫⁻ v, w v * (9 * classMass 9 (gauss a v) r.val) ^ β) / 9 := by gcongr with r; exact jensen _
    _ = ∫⁻ v, w v * moment a v β := by
        rw [← lintegral_finsetSum (f := fun (r : Fin 9) v => w v * (9 * classMass 9 (gauss a v) r.val) ^ β) _
          fun r _ => mw.mul (((measurable_class ha _).const_mul 9).pow_const β), div_eq_mul_inv,
          ← lintegral_mul_const' _ _ (by simp)]
        exact lintegral_congr fun v => by rw [moment, ← mul_sum, div_eq_mul_inv, mul_assoc]
    _ ≤ ∫⁻ v, w v * ⨆ c, moment a c β := lintegral_mono fun v => by gcongr; exact le_iSup (fun c => moment a c β) v
    _ = _ := by rw [lintegral_mul_const _ mw, tot]
end RoomLocal.Proof
