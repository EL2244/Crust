import Graupel.Proof.NoiseTailTilt
import Graupel.Proof.RangeUnion
import Graupel.Proof.TwoRowsWide
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_mono chance_exists_le)
open Graupel.RingOk (basis)
open scoped ENNReal

theorem half_pow : ENNReal.ofReal (1 / 2 ^ 133) ≤ .ofReal (2 ^ (-133 : ℝ)) :=
  ENNReal.ofReal_le_ofReal (Up.Sums.Wit.small_le 133 (by norm_num))
theorem peak_tilt (σ : Emb) {e : ℂ} (he : ‖e‖ = 1) {u : ℝ} (hu : |u| ≤ 5) :
    mean (partsOf sparseTernary) (fun v => .ofReal (exp (u * (e * σ (RingSk.element v)).re))) ≤ .ofReal (exp (30720 * growth (u ^ 2))) := by
  let b (a : Fin 4) (k : Fin 15360) : ℂ := e * σ (RingSk.zeta5 ^ 2 ^ a.val) * σ.comp RingSk.ofOk (basis k)
  have side (a : Fin 4) : ‖e * σ (RingSk.zeta5 ^ 2 ^ a.val)‖ = 1 := by
    rw [norm_mul, he, map_pow, norm_pow, norm_root σ (by norm_num) zeta5_prim, one_pow, one_mul]
  have unit (a k) : ‖b a k‖ = 1 := by rw [norm_mul, side, Actual.norm_basis, one_mul]
  have form (v : Parts) : u * (e * σ (RingSk.element v)).re = ∑ a, ∑ k, u * (b a k).re * v a k := by
    simp only [hom_elt, Fintype.sum_prod_type, mul_sum, Complex.re_sum, map_mul, ← mul_assoc,
      Complex.mul_re _ (Int.cast _), Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, b, RingHom.comp_apply]
  simp only [form]
  refine (parts_tilt _ fun a k => ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  · rw [abs_mul]
    exact (mul_le_mul hu ((Complex.abs_re_le_norm _).trans_eq (unit a k)) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  · refine (sum_le_sum fun a _ => sum_le_sum fun k _ => (congrArg growth (mul_pow ..)).trans_le
      (growth_le _ (re_sq_le (unit a k)))).trans (le_of_eq ?_)
    simp only [← sum_mul, b, fun a => Two.Rows.energy (σ.comp RingSk.ofOk) (side a), sum_const, card_univ, Fintype.card_fin]
    norm_num
theorem peak : Peak := by
  refine le_trans (chance_mono _ fun v _ ⟨σ, h⟩ => ⟨σ, pow_lt_pow_left₀ h (by norm_num [smax]) two_ne_zero⟩)
    ((chance_exists_le _ (fun (σ : Emb) v => smax ^ 2 < ‖σ (RingSk.element v)‖ ^ 2) _ fun σ => radial _ (fun v => σ (RingSk.element v)) 150
      (u := 0.33) (sq_nonneg _) fun e he => peak_tilt σ he (by norm_num [abs_le])).trans (le_trans ?_ half_pow))
  rw [card_held.1]
  exact union_le 61440 105346 150 133 11284 (by norm_num [growth]) (by norm_num) (by norm_num [smax]) (by decide +kernel)

theorem second_tilt (σ : RingOk →+* ℂ) {e : ℂ} (he : ‖e‖ = 1) (u : ℝ) :
    mean (coefficientsOf ternary) (fun y => .ofReal (exp (u * (e * σ (RingOk.element y)).re))) ≤ .ofReal (exp (1920 * u ^ 2)) := by
  have form (y : Coefficients) : u * (e * σ (RingOk.element y)).re = ∑ k, u * (e * σ (basis k)).re * y k := by
    simp only [Bind.hom_elt, mul_sum, Complex.re_sum, ← mul_assoc, Complex.mul_re _ (Int.cast _), Complex.intCast_re,
      Complex.intCast_im, mul_zero, sub_zero]
  simp only [form, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [coefficientsOf, Wit.each_prod _ _ fun k (z : ℤ) => .ofReal (exp (u * (e * σ (basis k)).re * z))]
  refine (prod_le_prod' fun k _ => Actual.trit_tilt _).trans (le_of_eq ?_)
  simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, mul_pow, ← sum_div, ← mul_sum,
    Two.Rows.energy σ he]
  congr 2; ring
theorem second : Second := by
  refine le_trans (chance_mono _ fun y _ ⟨σ, h⟩ => ⟨σ.comp RingSk.ofOk, pow_lt_pow_left₀ h (by norm_num [s2max]) two_ne_zero⟩)
    ((chance_exists_le _ (fun (σ : RingOk →+* ℂ) y => s2max ^ 2 < ‖σ (RingOk.element y)‖ ^ 2) _ fun σ => radial _
      (fun y => σ (RingOk.element y)) 150 (u := 0.235) (sq_nonneg _) fun e he => second_tilt σ he _).trans (le_trans ?_ half_pow))
  rw [Bind.card_embeddings]
  exact union_le 15360 106032 150 133 11245 (by norm_num) (by norm_num) (by norm_num [s2max]) (by decide +kernel)
end Graupel.Proof.Noise.Tail
