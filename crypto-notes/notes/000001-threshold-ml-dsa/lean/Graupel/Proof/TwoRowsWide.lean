import Graupel.Proof.BindGap
import Graupel.Proof.RealEmbed
import Graupel.Proof.UpElseRow
import Graupel.Statement.Reductions.IdealGame
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Real
open Graupel.RingOk (basis zeta7 zeta11)
open Graupel.Proof.Actual (norm_basis)

def wide : RingOk →+ EuclideanSpace ℂ (RingOk →+* ℂ) where
  toFun x := WithLp.toLp 2 fun σ => σ x
  map_zero' := by ext σ; simp
  map_add' x y := by ext σ; simp
theorem wide_sq (x : RingOk) : ‖wide x‖ ^ 2 = ∑ σ : RingOk →+* ℂ, ‖σ x‖ ^ 2 := EuclideanSpace.norm_sq_eq _
theorem wide_mul (x : RingOk) {a : RingOk} {B : ℝ} (hB : 0 ≤ B) (h : ∀ σ : RingOk →+* ℂ, ‖σ a‖ ≤ B) : ‖wide (x * a)‖ ≤ ‖wide x‖ * B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, wide_sq, wide_sq, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [map_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h σ) 2) (sq_nonneg _)
theorem le_wide (v : Coefficients) : 16 * Bind.norm v ≤ ‖wide (RingOk.element v)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [wide_sq, mul_pow]
  exact le_trans (by norm_num) (Bind.frame_elt v).1
theorem wide_le {v : Coefficients} {c : ℕ} (h : ∀ i, 2 * |v i| ≤ c) : ‖wide (RingOk.element v)‖ ≤ 8700.3 * c := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have each (i) : (v i : ℝ) ^ 2 ≤ (c / 2) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have : (2 : ℝ) * |(v i : ℝ)| ≤ c := by exact_mod_cast h i
    linarith
  have all := sum_le_card_nsmul univ _ _ fun i _ => each i
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← Bind.norm_sq] at all
  rw [wide_sq]
  refine (Bind.frame_elt v).2.trans ((mul_le_mul_of_nonneg_left all (by norm_num)).trans ?_)
  push_cast; nlinarith [sq_nonneg (c : ℝ)]

theorem hom_le (σ : RingOk →+* ℂ) (v : Coefficients) : ‖σ (RingOk.element v)‖ ≤ ∑ i, |(v i : ℝ)| := by
  rw [Bind.hom_elt]
  exact norm_sum_le_of_le _ fun i _ => by rw [norm_mul, norm_basis, one_mul, Complex.norm_intCast]
theorem hom_ternary (σ : RingOk →+* ℂ) {y : Coefficients} (h : ∀ i, |y i| ≤ 1) : ‖σ (RingOk.element y)‖ ≤ 15360 := by
  have := sum_le_card_nsmul univ (fun i => |(y i : ℝ)|) 1 fun i _ => by exact_mod_cast h i
  exact (hom_le σ y).trans (this.trans (by simp))
theorem squares : ∑ i, basis i ^ 2 = 0 := by
  have geo := (RingOk.X_prim.pow (by norm_num) (show 512 = 2 * 256 by norm_num)).geom_sum_eq_zero (by norm_num)
  refine (Up.sum_rows (n := 60) _).trans (sum_eq_zero fun j _ => ?_)
  rw [← zero_mul ((zeta7 ^ 3 ^ (j.val / 10) * zeta11 ^ 2 ^ (j.val % 10)) ^ 2), ← geo, sum_range, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  have := j.isLt; have := e.isLt
  rw [basis]
  simp only [finProdFinEquiv_apply_val]
  rw [show (e.val + 256 * j.val) % 256 = e by omega, show (e.val + 256 * j.val) / 2560 = j / 10 by omega,
    show (e.val + 256 * j.val) / 256 = j by omega]
  ring
theorem energy (σ : RingOk →+* ℂ) {u : ℂ} (hu : ‖u‖ = 1) : ∑ i, (u * σ (basis i)).re ^ 2 = 7680 := by
  have half {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 = 1 / 2 + (z ^ 2).re / 2 := by
    have := Complex.sq_norm z
    rw [h, Complex.normSq_apply] at this
    rw [sq z, Complex.mul_re]; linarith
  have zero : ∑ i, ((u * σ (basis i)) ^ 2).re / 2 = 0 := by
    rw [← sum_div, ← Complex.re_sum]
    simp only [mul_pow, ← map_pow, ← mul_sum, ← map_sum, squares, map_zero, mul_zero, Complex.zero_re, zero_div]
  simp only [fun i => half (show ‖u * σ (basis i)‖ = 1 by rw [norm_mul, hu, norm_basis, one_mul]),
    sum_add_distrib, zero, sum_const, card_univ, Fintype.card_fin]
  norm_num
theorem hom_norm (σ : RingOk →+* ℂ) (e : Coefficients) : ‖σ (RingOk.element e)‖ ≤ 87.64 * Bind.norm e := by
  obtain ⟨u, hu, turn⟩ := Complex.exists_norm_eq_mul_self (σ (RingOk.element e))
  have re : ‖σ (RingOk.element e)‖ = ∑ i, (u * σ (basis i)).re * e i := by
    rw [← Complex.ofReal_re ‖_‖, turn, Bind.hom_elt, mul_sum, Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, ← Complex.ofReal_intCast, Complex.re_mul_ofReal]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => (u * σ (basis i)).re) fun i => (e i : ℝ)
  rw [← re, energy σ hu, ← Bind.norm_sq] at cs
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (Bind.norm_nonneg' e)) (cs.trans ?_)
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
end Graupel.Proof.Two.Rows
