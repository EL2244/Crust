import Graupel.Proof.FloodSpec
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Real
open Shared.FlRgSmGraupel.Gadget.Fresh (rmul nega)

theorem two_split {x : ℝ} (k : ℤ) (j n : ℕ) (hx : x = k + j / n) : (2 : ℝ) ^ x = 2 ^ k * (2 ^ j) ^ (n : ℝ)⁻¹ := by
  rw [hx, rpow_add two_pos, rpow_intCast, div_eq_mul_inv, rpow_mul zero_le_two, rpow_natCast]
theorem two_le {x : ℝ} (k : ℤ) (j n : ℕ) (y : ℝ) (hx : x = k + j / n) (hn : n ≠ 0) (y0 : 0 ≤ y) (h : 2 ^ j ≤ y ^ n) :
    (2 : ℝ) ^ x ≤ 2 ^ k * y := by
  rw [two_split k j n hx, ← pow_rpow_inv_natCast y0 hn]; gcongr
theorem le_two {x : ℝ} (k : ℤ) (j n : ℕ) (y : ℝ) (hx : x = k + j / n) (hn : n ≠ 0) (y0 : 0 ≤ y) (h : y ^ n ≤ 2 ^ j) :
    2 ^ k * y ≤ (2 : ℝ) ^ x := by
  rw [two_split k j n hx]; nth_rw 1 [← pow_rpow_inv_natCast y0 hn]; gcongr

def Lane.mass (v : Lane ℝ) : ℝ := ∑ c, ∑ i, |v c i|
theorem dot_le {a : Lane ℤ} (ha : ∀ c i, |a c i| ≤ 384) (v : Lane ℝ) (i : Fin 256) : |a.real.dot v i| ≤ 384 * v.mass := by
  rw [Lane.dot, Finset.sum_apply, Lane.mass, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [rmul, Matrix.mulVec, dotProduct, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have : |(a c (i - j) : ℝ)| ≤ 384 := by exact_mod_cast ha c (i - j)
  unfold nega Lane.real; split_ifs <;> simpa using this
theorem mass_ternary {D : Lane ℤ} (h : ∀ c i, |D c i| ≤ 1) : D.real.mass = D.real.sq :=
  sum_congr rfl fun c _ => sum_congr rfl fun i _ => by
    obtain ⟨l, u⟩ := abs_le.1 (h c i)
    unfold Lane.real
    generalize D c i = d at l u
    interval_cases d <;> simp
theorem mass_le {v : Lane ℝ} {b : ℝ} (b0 : 0 ≤ b) (h : v.sq ≤ b ^ 2) : v.mass ≤ 32 * b := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4 × Fin 256))) (f := fun p => |v p.1 p.2|)
  simp only [Fintype.sum_prod_type, sq_abs, card_univ, Fintype.card_prod, Fintype.card_fin] at this
  refine le_of_sq_le_sq (this.trans ?_) (by positivity)
  unfold Lane.sq at h; push_cast; linarith
theorem part_le {a D : Lane ℤ} {n : Lane ℝ} {E e w b : ℝ} (ha : ∀ c i, |a c i| ≤ 384) (hD : ∀ c i, |D c i| ≤ 1)
    (hw : D.real.sq ≤ w) (hE : |E| ≤ e) (b0 : 0 ≤ b) (hn : n.sq ≤ b ^ 2) (i : Fin 256) :
    |a.real.dot (E • D.real + n) i| ≤ 384 * (w * e + 32 * b) := by
  refine (dot_le ha _ i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have s : (E • D.real + n).mass ≤ |E| * D.real.mass + n.mass := by
    simp only [Lane.mass, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun c _ => sum_le_sum fun j _ => (abs_add_le _ _).trans_eq (by simp [abs_mul])
  have m : 0 ≤ D.real.mass := by unfold Lane.mass; positivity
  have := mul_le_mul hE ((mass_ternary hD).trans_le hw) m ((abs_nonneg _).trans hE)
  linarith [mass_le b0 hn]
end Graupel.Proof.Flood
