import Common.Laws
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.GaussMeasure
-- A copy of `Common.Tools.GaussVec`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Vectors of independent discrete Gaussians -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

namespace Common.Gauss

/-- The mass of a vector of independent draws is the product of the masses. -/
theorem each_eq {α : Type} : ∀ (m : ℕ) (p : Fin m → PMF α) (x : Fin m → α), each m p x = ∏ i, p i (x i) :=
  fun _ p x => each_apply p x

lemma ofReal_dpm {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : ENNReal.ofReal (dpm s u x) = gauss s u x := by
  rw [gauss_apply hs]; rfl

/-- A mean of a product of functions of single coordinates is the product of their means. -/
theorem mean_each_prod {α : Type} : ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α → ℝ≥0∞),
    mean (each m p) (fun x => ∏ i, f i (x i)) = ∏ i, mean (p i) (f i)
  | 0, _, _ => by simp
  | m + 1, p, f => by
    have ih := mean_each_prod (fun i => p i.succ) fun i => f i.succ
    simp only [each, mean_bind', mean_pure', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih,
      mean_mul_const]

variable {m : ℕ}

/-- Moving the centres by an integer vector moves the masses. -/
theorem each_gauss_add_int {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (t x : Fin m → ℤ) :
    (each m fun i => gauss (s i) (u i + t i)) x = (each m fun i => gauss (s i) (u i)) (x - t) := by
  simp only [each_apply, gauss_add_int (hs _), Pi.sub_apply]

/-- Adding an integer vector to a Gaussian vector moves its centre. -/
theorem each_gauss_map_add {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (t : Fin m → ℤ) :
    (each m fun i => gauss (s i) (u i)).map (· + t) = each m fun i => gauss (s i) (u i + t i) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - t), if_pos (sub_add_cancel x t).symm, each_gauss_add_int hs]
  intro y hy
  rw [if_neg fun h => hy (by rw [h, add_sub_cancel_right])]

/-- The same for means: a response `t + y` is a Gaussian vector around `t`. -/
theorem mean_each_shift {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (t : Fin m → ℤ) (G : (Fin m → ℤ) → ℝ≥0∞) :
    mean (each m fun i => gauss (s i)) (fun y => G (t + y)) = mean (each m fun i => gauss (s i) (t i)) G := by
  have := each_gauss_map_add hs (fun _ => 0) t
  simp only [zero_add] at this
  rw [← this, mean_map]; simp only [add_comm]

/-! ## Pairs -/

theorem mean_indep₂ (p1 p2) (g : Pair → ℝ≥0∞) : mean (indep₂ p1 p2) g =
    mean (each _ p1) fun a => mean (each _ p2) fun b => g (a, b) := by
  simp only [indep₂, mean_bind', mean_pure']

theorem indep₂_apply (p1 p2) (x : Pair) : indep₂ p1 p2 x = (∏ i, p1 i (x.1 i)) * ∏ i, p2 i (x.2 i) := by
  rw [← mean_ind_eq, mean_indep₂, ← each_apply, ← each_apply, ← mean_ind_eq (each _ p1), ← mean_ind_eq (each _ p2),
    ← mean_mul_const]
  refine congrArg _ (funext fun a => ?_)
  rw [← mean_mul]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact ind_congr Prod.ext_iff)

theorem gauss₂_eq (s1 s2 : ℝ) : gauss₂ s1 s2 = indep₂ (fun _ => gauss s1) fun _ => gauss s2 := rfl

theorem mean_gauss₂ (s1 s2 : ℝ) (g : Pair → ℝ≥0∞) : mean (gauss₂ s1 s2) g =
    mean (each _ fun _ => gauss s1) fun a => mean (each _ fun _ => gauss s2) fun b => g (a, b) :=
  mean_indep₂ _ _ g

theorem gauss₂_apply (s1 s2 : ℝ) (x : Pair) :
    gauss₂ s1 s2 x = (∏ i, gauss s1 0 (x.1 i)) * ∏ i, gauss s2 0 (x.2 i) := indep₂_apply _ _ x

end Common.Gauss
