import Common.Tools.NormSpectral
import Graupel.Statement.Plain
open Common Common.Spectral

noncomputable section
namespace Graupel.Proof.Games.Pass
open Classical Finset

def approx (j : Fin 128) (f : Fin 256 → ℤ) : ℂ :=
  ⟨(∑ k, f k * cosine (k * (2 * j + 1)) : ℤ), (∑ k, f k * cosine (k * (2 * j + 1) + 384) : ℤ)⟩

theorem fr₁_cast (j : Fin 128) (f : Fin 256 → ℤ) : (squareAtRoot j f : ℝ) = ‖approx j f‖ ^ 2 := by
  rw [squareAtRoot, square_cast, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp only [approx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem zz_pow_eq (j k : ℕ) :
    zz j ^ k = Complex.exp ((Real.pi * ((k * (2 * j + 1) : ℕ) : ℝ) / 256 : ℝ) * Complex.I) := by
  rw [zz, ← pow_mul, om, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem cosine_near (m : ℕ) : |(cosine m : ℝ) - 2 ^ 24 * Real.cos (Real.pi * m / 256)| ≤ 1 / 2 := by
  rw [abs_sub_comm]; exact abs_sub_round _

theorem sine_near (m : ℕ) : |(cosine (m + 384) : ℝ) - 2 ^ 24 * Real.sin (Real.pi * m / 256)| ≤ 1 / 2 := by
  have : Real.cos (Real.pi * ((m + 384 : ℕ) : ℝ) / 256) = Real.sin (Real.pi * m / 256) := by
    rw [show Real.pi * ((m + 384 : ℕ) : ℝ) / 256 = Real.pi * m / 256 + Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
  rw [← this]; exact cosine_near _

theorem sum_near (f : Fin 256 → ℤ) (a : Fin 256 → ℤ) (b : Fin 256 → ℝ) (h : ∀ k, |(a k : ℝ) - b k| ≤ 1 / 2) :
    |((∑ k, f k * a k : ℤ) : ℝ) - ∑ k, (f k : ℝ) * b k| ≤ (∑ k, |(f k : ℝ)|) / 2 := by
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem approx_near_sq (j : Fin 128) (f : Fin 256 → ℤ) :
    ‖approx j f - 2 ^ 24 * ev (toR f) (zz j)‖ ^ 2 ≤ (∑ k, |(f k : ℝ)|) ^ 2 / 2 := by
  have hre : (2 ^ 24 * ev (toR f) (zz j)).re =
      ∑ k, (f k : ℝ) * (2 ^ 24 * Real.cos (Real.pi * ((k * (2 * j + 1) : ℕ) : ℝ) / 256)) := by
    have : (2 ^ 24 : ℂ) = ((2 ^ 24 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, ev, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul, zz_pow_eq, Complex.exp_ofReal_mul_I_re, toR]; ring
  have him : (2 ^ 24 * ev (toR f) (zz j)).im =
      ∑ k, (f k : ℝ) * (2 ^ 24 * Real.sin (Real.pi * ((k * (2 * j + 1) : ℕ) : ℝ) / 256)) := by
    have : (2 ^ 24 : ℂ) = ((2 ^ 24 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.im_ofReal_mul, ev, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_ofReal_mul, zz_pow_eq, Complex.exp_ofReal_mul_I_im, toR]; ring
  have h1 := sum_near f (fun k => cosine (k * (2 * j + 1))) _ fun k => cosine_near _
  have h2 := sum_near f (fun k => cosine (k * (2 * j + 1) + 384)) _ fun k => sine_near _
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]
  simp only [approx]
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [a1, a2]

theorem norm_two_pow (z : ℂ) : ‖2 ^ 24 * z‖ = 2 ^ 24 * ‖z‖ := by simp

section Challenge
variable {c : Fin 256 → ℤ} (hc1 : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) (hc2 : #{k | c k ≠ 0} ≤ 49)
include hc1 hc2

theorem sum_abs_le : ∑ k, |(c k : ℝ)| ≤ 49 := by
  have e : ∀ k, |(c k : ℝ)| = if c k ≠ 0 then 1 else 0 := fun k => by rcases hc1 k with h | h | h <;> simp [h]
  simp only [e, Finset.sum_boole]
  exact_mod_cast hc2

theorem approx_near_c (j : Fin 128) : ‖approx j c - 2 ^ 24 * ev (toR c) (zz j)‖ ≤ 35 := by
  have h := approx_near_sq j c
  have h1 := sum_abs_le hc1 hc2
  have h0 : 0 ≤ ∑ k, |(c k : ℝ)| := by positivity
  refine (abs_le_of_sq_le_sq' (h.trans ?_) (by norm_num)).2
  generalize ∑ k, |(c k : ℝ)| = a at h0 h1 ⊢
  nlinarith

end Challenge

end Graupel.Proof.Games.Pass
