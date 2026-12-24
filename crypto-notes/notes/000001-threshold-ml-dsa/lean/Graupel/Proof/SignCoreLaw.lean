import Common.HintMlwe.Proof.Kernel
import Common.Hops.Proof.Eval
import Common.Smoothing.Good.W123000x20800x230
import Graupel.Proof.Figures.NormalGrid
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.SignPlan
import Graupel.Proof.Signer.CGateUnit
import Graupel.Proof.Signer.WCDitherBlur
import Quantum.Proof.BaseServe
open Common.Smoothing Graupel.Proof.Figures Graupel.Proof.Signer Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Graupel.Proof.Games Common MeasureTheory
open Graupel (RealPair chance)
open Graupel.Proof.Figures (gaussAt dens)
open Graupel.Proof.Signer.W.Chain.Dither (total count count_ne_zero count_ne_top unif_w gauss_dens gaussAt_normal tsum_fibres total_near mix_apply gauss_ge lattice lattice_le)
open scoped ENNReal
variable {A : Common.Mat} {dev : ℝ × ℝ}

theorem smooth_few : chance (unif Common.Mat) (¬ Smooth ·) ≤ .ofReal eSmooth := by
  have up (A : Common.Mat) (h : Good (123000 ^ 2 * (9 / 10) / 230) (20800 ^ 2 * (9 / 10) / 230) A) : Smooth A :=
    fun v hv => h v fun i => le_trans (by cases i <;> norm_num [Smoothing.blocks]) (hv i)
  have key (i i' : Fintype Common.Mat) {E : Common.Mat → Prop} (d : DecidablePred E) {c : ℝ}
      (h : ((@Finset.filter Common.Mat E d (@Finset.univ Common.Mat i')).card : ℝ) / @Fintype.card Common.Mat i' ≤ c) : chance (@unif Common.Mat i _) E ≤ .ofReal c := by
    obtain rfl : i = i' := Subsingleton.elim _ _
    rw [Gate.chance_unif, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card Common.Mat),
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ h)
    congr
  exact le_trans (MeasureTheory.measure_mono (μ := (unif Common.Mat).toOuterMeasure) fun A (h : ¬ Smooth A) g => h (up A g))
    (key _ _ _ good_123000_20800_230)
theorem phi_eq : ENNReal.ofReal phi = .ofReal (1 + 1 / 2 ^ 240) * (ENNReal.ofReal (1 - 1 / 2 ^ 240))⁻¹ := by
  rw [phi, ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]
theorem one_le_phi : 1 ≤ phi := by rw [phi, le_div_iff₀ (by norm_num)]; norm_num
theorem phi_le_two : phi ≤ 2 := by rw [phi, div_le_iff₀ (by norm_num)]; norm_num
theorem _root_.Graupel.Rejection.WideEnough.pos (h : WideEnough dev) : 0 < dev.1 ∧ 0 < dev.2 := ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_lt_of_le (by norm_num) h.2⟩

theorem image_le (G : Smooth A) (h : WideEnough dev) (μ : RealPair) (w : Vec 6 Fq) :
    (gaussAt dev.1 dev.2 μ).map (image A) w ≤ .ofReal phi * unif (Vec 6 Fq) w := by
  obtain ⟨c, e⟩ := gaussAt_normal h.pos.1 h.pos.2 μ
  have near := total_near (f₁ := 7884) (f₂ := 1314) G (by norm_num) (by norm_num) h.1 h.2 μ
  have inv (x : ℝ≥0∞) : x = count⁻¹ * (count * x) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel count_ne_zero count_ne_top, one_mul]
  have all : .ofReal (1 - 1 / 2 ^ 240) ≤ ∑' y, W.Chain.Dither.normal dev.1 dev.2 μ y := calc
    _ = ∑' w, unif (Vec 6 Fq) w * .ofReal (1 - 1 / 2 ^ 240) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' w, W.Chain.Dither.total dev.1 dev.2 A μ w := ENNReal.tsum_le_tsum fun w => by
      rw [unif_w, inv (W.Chain.Dither.total ..)]; exact mul_le_mul_right (near w).1 _
    _ = _ := (tsum_fibres (image A) _).symm
  have small : c ≤ (ENNReal.ofReal (1 - 1 / 2 ^ 240))⁻¹ :=
    ENNReal.le_inv_iff_mul_le.2 ((mul_le_mul_right all c).trans_eq (total_of_prop e))
  have sum : (gaussAt dev.1 dev.2 μ).map (image A) w = c * W.Chain.Dither.total dev.1 dev.2 A μ w := by
    rw [PMF.map_apply, W.Chain.Dither.total, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    by_cases u : image A y = w
    · rw [if_pos u, if_pos u.symm, e]
    · rw [if_neg u, if_neg (Ne.symm u), mul_zero]
  rw [sum, inv (W.Chain.Dither.total ..), phi_eq, unif_w, mul_comm (ENNReal.ofReal _), mul_assoc, mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul' small (mul_le_mul_right (near w).2 _)

theorem blur_apply (g d μ : ℝ) (z : ℤ) :
    blurred g d μ z = ∫⁻ t, gauss √(d ^ 2 - g ^ 2) (μ + g * t) z ∂ProbabilityTheory.gaussianReal 0 1 :=
  mix_apply _ (K := fun t => gauss √(d ^ 2 - g ^ 2) (μ + g * t))
    (fun b => (HintMlwe.measurable_gauss _ b).comp (measurable_const.add (measurable_const_mul _))) z
theorem gauss_le {s : ℝ} (hs : 3 ≤ s) (u : ℝ) (z : ℤ) :
    .ofReal (1 - Gauss.delta 3) * gauss s u z ≤ .ofReal (dens s (z - u)) := by
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have tp := Gauss.theta_pos s0 u
  rw [gauss_dens s0, ← mul_assoc, mul_comm (ENNReal.ofReal (1 - _)), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
  rw [div_mul_eq_mul_div, div_le_one tp]
  exact (Gauss.theta_mem (by norm_num : (0 : ℝ) < 3) hs u).1
theorem gauss_le_blur {g d : ℝ} (hg : 0 < g) (hd : 0 < d) (h : g ^ 2 + 9 ≤ d ^ 2) (μ : ℝ) (z : ℤ) :
    .ofReal (1 - Gauss.delta 3) * gauss d μ z ≤ .ofReal (1 + Gauss.delta 3) * blurred g d μ z := by
  have three : 3 ≤ √(d ^ 2 - g ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have wide : 3 ≤ d := by nlinarith
  have conv := dens_conv hg (lt_of_lt_of_le (by norm_num) three) hd
    (by rw [Real.sq_sqrt (by linarith)]; ring) (z - μ)
  refine (gauss_le wide μ z).trans (conv.symm.le.trans ?_)
  rw [blur_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => le_of_eq_of_le (by rw [sub_add_eq_sub_sub]) (gauss_ge three (μ + g * t) z)
theorem gains (h : WideEnough dev) : (0 < smoothing.1 ∧ smoothing.1 ^ 2 + 9 ≤ dev.1 ^ 2) ∧ 0 < smoothing.2 ∧ smoothing.2 ^ 2 + 9 ≤ dev.2 ^ 2 := by
  have r : (√120 : ℝ) ^ 2 = 120 := Real.sq_sqrt (by norm_num)
  have a := pow_le_pow_left₀ (by norm_num) h.1 2
  have b := pow_le_pow_left₀ (by norm_num) h.2 2
  simp only [smoothing, div_pow, r]
  exact ⟨⟨by positivity, by linarith⟩, by positivity, by linarith⟩
theorem lower_of {d e : ℝ} {n : ℕ} (d0 : 0 ≤ d) (e1 : e ≤ 1) (n1 : 1 ≤ n) (h : (1 + d) ^ n ≤ 1 + e) :
    1 - e ≤ (1 - d) ^ n ∧ 0 ≤ 1 - d := by
  have a := (one_add_mul_le_pow (a := d) (by linarith) n).trans h
  have m : d ≤ n * d := le_mul_of_one_le_left d0 (by exact_mod_cast n1)
  have b := one_add_mul_le_pow (a := -d) (by linarith) n
  exact ⟨le_trans (by linarith) (b.trans_eq (by rw [sub_eq_add_neg])), by linarith⟩
theorem lower_le : 1 - 1 / 2 ^ 240 ≤ (1 - Gauss.delta 3) ^ 2816 ∧ 0 ≤ 1 - Gauss.delta 3 :=
  lower_of (Gauss.delta_nonneg 3) (by norm_num) (by norm_num) lattice_le
theorem gaussAt_le (h : WideEnough dev) (μ : RealPair) (y : Pair) : gaussAt dev.1 dev.2 μ y ≤ .ofReal phi * noisyResponse dev μ y := by
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {a c : ℝ≥0∞} (h : ∀ k, a * f k ≤ c * g k) : a ^ n * ∏ k, f k ≤ c ^ n * ∏ k, g k := by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] using
      Finset.prod_le_prod' fun k (_ : k ∈ Finset.univ) => h k
  have join (a x y : ℝ≥0∞) : a ^ (5 * 256) * x * (a ^ (6 * 256) * y) = a ^ 2816 * (x * y) := by
    rw [mul_mul_mul_comm, ← pow_add]
  obtain ⟨⟨a, a'⟩, b, b'⟩ := gains h
  have both := mul_le_mul' (one fun k => gauss_le_blur a h.pos.1 a' (μ.1 k) (y.1 k))
    (one fun k => gauss_le_blur b h.pos.2 b' (μ.2 k) (y.2 k))
  have d0 := Gauss.delta_nonneg 3
  rw [join, join, ← ENNReal.ofReal_pow lower_le.2, ← ENNReal.ofReal_pow (by linarith)] at both
  rw [gaussAt, noisyResponse, pair_apply, pair_apply, each_apply, each_apply, each_apply, each_apply, phi_eq,
    mul_comm (ENNReal.ofReal _), mul_assoc]
  refine (ENNReal.mul_le_iff_le_inv (by simp; norm_num) ENNReal.ofReal_ne_top).1 ?_
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal lower_le.1) _).trans
    (both.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal lattice_le) _))
end Graupel.Proof.Sign
