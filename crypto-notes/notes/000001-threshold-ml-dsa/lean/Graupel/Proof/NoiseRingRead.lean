import Graupel.Proof.NoiseRingDual
import Graupel.Proof.RowsLimbs
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise
open Classical Finset Function Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

theorem tt_ne : (P4 : ℝ) ≠ 0 := by norm_num [P4]
theorem weigh_add (W : Weights) (u v : Parts) (i : Fin 256) : weigh W (u + v) i = weigh W u i + weigh W v i := by
  simp only [weigh, Pi.add_apply, mul_add, sum_add_distrib]
theorem weigh_smul (W : Weights) (c : ℤ) (v : Parts) (i : Fin 256) : weigh W (c • v) i = c * weigh W v i := by
  simp only [weigh, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
theorem point_powers (i : Fin 256) : ∑ z ∈ points, z ^ i.val = if i = 0 then 256 else 0 := by
  rw [sum_points]
  split_ifs with h
  · simp [h]
  · have prim := unitRoot_prim (m := 512) (by norm_num)
    have pos : i.val ≠ 0 := fun e => h (Fin.ext e)
    have geo : ∑ j ∈ range 256, (unitRoot 512 ^ (2 * i.val)) ^ j = 0 := by
      rw [geom_sum_eq fun e => by have := Nat.le_of_dvd (by omega) ((prim.pow_eq_one_iff_dvd _).1 e); omega, ← pow_mul,
        (prim.pow_eq_one_iff_dvd _).2 ⟨i.val, by ring⟩]
      simp
    rw [← zero_mul (unitRoot 512 ^ i.val), ← geo, sum_range, sum_mul]
    exact sum_congr rfl fun j _ => by rw [point]; ring
theorem sum_values (c : Fin 256 → ℂ) : ∑ z ∈ points, ∑ i, c i * z ^ i.val = 256 * c 0 := by
  rw [sum_comm]
  simp only [← mul_sum, point_powers, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, mul_comm]
theorem lam_value (W : Weights) {v : RingSk} {u : Parts} (hu : RingSk.element u = cof * v) {z : ℂ} (hz : z ∈ points) :
    above (fun σ => lam W σ * σ v) z = ∑ i, ((weigh W u i / P4 : ℝ) : ℂ) * z ^ i.val := by
  have ne : (P4 : ℂ) ≠ 0 := by exact_mod_cast tt_ne
  have each (σ : Emb) (_ : σ (RingSk.ofOk X) = z) : lam W σ * σ v = (P4 : ℂ)⁻¹ * (σ (dual W) / 385 * σ (RingSk.element u)) := by
    have four : σ Rows.tp ^ 4 * σ cof = P4 := by rw [← map_pow, ← map_mul, cof, tp_four, map_natCast]
    have tp0 : σ Rows.tp ^ 4 ≠ 0 := left_ne_zero_of_mul (four ▸ ne)
    have cof0 : σ cof ≠ 0 := right_ne_zero_of_mul (four ▸ ne)
    rw [lam, hu, map_mul, ← four]
    generalize σ Rows.tp ^ 4 = a at tp0 ⊢
    field_simp
  rw [above_congr each, above_mul, dual_held W u z hz, mul_sum]
  exact sum_congr rfl fun i _ => by push_cast; ring
theorem read_held (bounds : Bounds) : Read := fun S w x W Q y v inside none meets ⟨c, hc⟩ => by
  obtain ⟨m, hm⟩ := elt_surjective (cof * c)
  obtain ⟨u, hu⟩ := elt_surjective (cof * v)
  have sum : cof * v + Q * RingSk.element m = P4 * RingSk.element y := by
    rw [hm, ← tp_four, ← cof]; linear_combination -cof * hc
  have parts : (P4 : ℤ) • y = u + (Q : ℤ) • m := elt_bijective.1 (by
    rw [elt_add, elt_smul, elt_smul, hu, Int.cast_natCast, Int.cast_natCast, sum])
  obtain ⟨all, first⟩ := bounds S w x (fun σ => σ v) (lam W) inside none meets
  refine ⟨m, fun i => weigh W u i / P4, ⟨_, sum⟩, fun i => ?_, le_of_eq_of_le ?_ all, le_of_eq_of_le ?_ first⟩
  · have : (P4 : ℤ) * weigh W y i = weigh W u i + Q * weigh W m i := by rw [← weigh_smul, parts, weigh_add, weigh_smul]
    have : (P4 : ℝ) * weigh W y i = weigh W u i + Q * weigh W m i := by
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) this
    have ne := tt_ne
    field_simp
    linarith
  · rw [rms, sum_congr (s₁ := points) rfl fun z hz => by rw [lam_value W hu hz], parseval_points]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_div_cancel_left₀ _ (by norm_num)]
  · rw [sum_congr rfl fun z hz => lam_value W hu hz, sum_values, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp
end Graupel.Proof.Noise
