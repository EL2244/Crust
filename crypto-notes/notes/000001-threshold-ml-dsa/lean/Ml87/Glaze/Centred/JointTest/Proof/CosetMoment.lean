import Ml87.Glaze.Centred.JointTest.Proof.CosetMass
import Ml87.Glaze.Common.Tools.LatticeSum
-- A copy of `Glaze.Centred.JointTest.Proof.CosetMoment` at the constants of ML-DSA-87.
/-! # Moments of a ratio of densities on a coset, and masses split by an image, and means of independent draws -/
noncomputable section
namespace JointTest.Proof
open Common Classical Real
open Common.Smoothing (density)
open Finset hiding image
open scoped ENNReal

/-- The squared length of a shift, in units of the widths. -/
def len (τ s : RealPair) : ℝ := ∑ i, s.1 i ^ 2 / τ.1 i ^ 2 + ∑ i, s.2 i ^ 2 / τ.2 i ^ 2
theorem density_rpow {s : ℝ} (hs : 0 < s) (a x u v : ℝ) : density s (x - u) * (density s (x - v) / density s (x - u)) ^ a =
    density s (x - (u + a * (v - u))) * exp (a * (a - 1) / 2 * ((v - u) ^ 2 / s ^ 2)) := by
  unfold density
  rw [div_div_div_cancel_right₀ (by positivity), ← exp_sub, ← exp_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  congr 2; field_simp; ring
theorem prod_density_rpow {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (a : ℝ) (x : Fin n → ℤ) (u v : Fin n → ℝ) :
    (∏ i, density (s i) (x i - u i)) * ((∏ i, density (s i) (x i - v i)) / ∏ i, density (s i) (x i - u i)) ^ a =
      (∏ i, density (s i) (x i - (u + a • (v - u)) i)) * exp (a * (a - 1) / 2 * ∑ i, (v - u) i ^ 2 / s i ^ 2) := by
  rw [← prod_div_distrib, ← Real.finset_prod_rpow _ _ fun i _ => (div_pos (density_pos (hs i) _) (density_pos (hs i) _)).le, mul_sum, exp_sum,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => density_rpow (hs i) a _ _ _
theorem densR_rpow {τ : RealPair} (t : Wide τ) (a : ℝ) (u v : RealPair) (y : Pair) :
    densR τ u y * (densR τ v y / densR τ u y) ^ a = densR τ (u + a • (v - u)) y * exp (a * (a - 1) / 2 * len τ (v - u)) := by
  have p {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (f : Fin n → ℝ) : 0 < ∏ i, density (s i) (f i) := prod_pos fun _ _ => density_pos (hs _) _
  unfold densR len
  rw [mul_div_mul_comm, mul_rpow (div_pos (p t.1 _) (p t.1 _)).le (div_pos (p t.2 _) (p t.2 _)).le, mul_mul_mul_comm,
    prod_density_rpow t.1, prod_density_rpow t.2, mul_add, exp_add, mul_mul_mul_comm]
  rfl
/-- The moment of order `a` of the ratio of two densities, on a coset. -/
theorem moment {A : Mat} {τ : RealPair} (t : Wide τ) (a : ℝ) (u v : RealPair) (w : Common.Vec 8 Fq)
    (m : mass A τ u w ≠ 0) : mean (given (spread τ u) (image A · = w)) (fun y => .ofReal (densR τ v y / densR τ u y) ^ a) =
      .ofReal (exp (a * (a - 1) / 2 * len τ (v - u))) * (mass A τ (u + a • (v - u)) w * (mass A τ u w)⁻¹) := by
  rw [mean, ← mul_assoc, mul_comm (ENNReal.ofReal _), mass, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [given_spread t u w m, mul_right_comm]
  unfold dens
  split_ifs
  · rw [ENNReal.ofReal_rpow_of_pos (div_pos (densR_pos t _ _) (densR_pos t _ _)), ← ENNReal.ofReal_mul (densR_pos t _ _).le,
      densR_rpow t, ENNReal.ofReal_mul (densR_pos t _ _).le]
  · simp only [zero_mul]

variable {β γ δ ι : Type}
theorem split_mass (p : PMF β) (f : β → γ) (y : β) : p y = p.map f (f y) * given p (f · = f y) y := by
  have := mul_mean_given p (f · = f y) fun x => ind (x = y)
  rw [mean_ind_eq, ← mean_ind] at this
  rw [← mean_ind_eq (p.map f), mean_map, this, ← mean_ind_eq p]
  refine congrArg _ (funext fun x => ?_)
  by_cases h : x = y <;> simp [h, ind]
/-- A draw given a test on its image: first the image, then the draw given the image. -/
theorem split_given (p : PMF β) (f : β → γ) (test : γ → Prop) (y : β) :
    given p (fun x => test (f x)) y = given (p.map f) test (f y) * given p (f · = f y) y := by
  have e : (p.map f).toOuterMeasure {x | test x} = p.toOuterMeasure {x | test (f x)} := PMF.toOuterMeasure_map_apply _ _ _
  by_cases z : p.toOuterMeasure {x | test (f x)} = 0
  · rw [given_of_null z, given_of_null (e.trans z)]; exact split_mass p f y
  · rw [given_apply z, given_apply (e ▸ z), e, split_mass p f y]
    split_ifs
    · rw [mul_right_comm]
    · simp only [zero_mul]

variable [Fintype ι]
theorem mean_indep_prod (p : ι → PMF β) (f : ι → β → ℝ≥0∞) : mean (indep p) (fun x => ∏ i, f i (x i)) = ∏ i, mean (p i) (f i) := by
  have e := Gauss.mean_each_prod (fun k => p ((Fintype.equivFin ι).symm k)) fun k => f ((Fintype.equivFin ι).symm k)
  rw [(Fintype.equivFin ι).symm.prod_comp fun i => mean (p i) (f i)] at e
  rw [indep, mean_map, ← e]
  refine congrArg _ (funext fun x => ?_)
  rw [← (Fintype.equivFin ι).symm.prod_comp]
  simp only [Function.comp, Equiv.apply_symm_apply]
end JointTest.Proof
