import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.StatDistBind
-- A copy of single lemmas of `Common.Tools.GaussMass`, `Renyi` and `StatDistBind` at the constants of ML-DSA-87.
/-! # Classes of a Gaussian, and products under divergence and distance -/
noncomputable section
namespace Common.Gauss
open Real
open scoped ENNReal
theorem gauss_ratio {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x y : ℤ) :
    gauss s u x = .ofReal (exp ((((y : ℝ) - u) ^ 2 - ((x : ℝ) - u) ^ 2) / (2 * s ^ 2))) * gauss s u y := by
  rw [gauss_apply hs, gauss_apply hs, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_div_assoc, rho, rho, ← exp_add]
  congr 3; ring

theorem tsum_gauss_class {s : ℝ} (hs : s ≠ 0) (u : ℝ) {m : ℤ} (hm : m ≠ 0) (x : ℤ) :
    ∑' k : ℤ, gauss s u (x + m * k) = .ofReal (theta (s / m) ((u - x) / m) / theta s u) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have e : ∀ k : ℤ, rho s (((x + m * k : ℤ) : ℝ) - u) = rho (s / m) (k - (u - x) / m) := fun k => by
    rw [← rho_mul hm']; congr 1; push_cast; field_simp; ring
  simp only [gauss_apply hs, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (rho_pos _ _).le (theta_pos' hs u).le)
    ((summable_rho' (div_ne_zero hs hm') _).div_const _), tsum_div_const]
  rfl

end Common.Gauss
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type} {a : ℝ}
theorem renyi_indep₂ (ha : 1 < a) {p1 p1' : Fin (7 * 256) → PMF ℤ} {p2 p2' : Fin (8 * 256) → PMF ℤ} {r r' : ℝ≥0∞}
    (h1 : ∀ i, renyi a (p1 i) (p1' i) ≤ r) (h2 : ∀ i, renyi a (p2 i) (p2' i) ≤ r') :
    renyi a (indep₂ p1 p2) (indep₂ p1' p2') ≤ r ^ 1792 * r' ^ 2048 :=
  (renyi_bind_le_mul ha _ _ fun _ _ => (renyi_map ha ..).trans (renyi_each_pow ha _ h2)).trans
    (mul_le_mul_left (renyi_each_pow ha _ h1) _)
theorem excess_each : ∀ (n : ℕ) (p p' : Fin n → PMF β), excess (each n p) (each n p') ≤ ∑ i, excess (p i) (p' i)
  | 0, _, _ => (excess_self _).le.trans zero_le
  | n + 1, p, p' => by
    rw [each_cons, each_cons, Fin.sum_univ_succ]
    exact excess_bind_le_add _ _ fun b _ => (excess_map ..).trans (excess_each n _ _)
theorem statDist_each (n : ℕ) (p p' : Fin n → PMF β) : statDist (each n p) (each n p') ≤ ∑ i, statDist (p i) (p' i) := by
  simp only [statDist_eq_excess (p _), ← ENNReal.toReal_sum fun i _ => excess_ne_top (p i) (p' i)]
  exact statDist_le_toReal (ENNReal.sum_ne_top.2 fun _ _ => excess_ne_top _ _) (excess_each n p p')
theorem statDist_pair (p p' : PMF β) (r r' : PMF γ) :
    statDist (p.bind fun a => r.map (a, ·)) (p'.bind fun a => r'.map (a, ·)) ≤ statDist p p' + statDist r r' :=
  statDist_bind_le_add p p' fun _ _ => statDist_map ..
theorem statDist_indep₂ (p1 p1' : Fin (7 * 256) → PMF ℤ) (p2 p2' : Fin (8 * 256) → PMF ℤ) :
    statDist (indep₂ p1 p2) (indep₂ p1' p2') ≤ ∑ i, statDist (p1 i) (p1' i) + ∑ i, statDist (p2 i) (p2' i) :=
  (statDist_pair ..).trans (add_le_add (statDist_each ..) (statDist_each ..))
theorem statDist_conv [Add β] (p p' r r' : PMF β) : statDist (conv p r) (conv p' r') ≤ statDist p p' + statDist r r' :=
  statDist_bind_le_add p p' fun _ _ => statDist_bind_left ..
end Common
