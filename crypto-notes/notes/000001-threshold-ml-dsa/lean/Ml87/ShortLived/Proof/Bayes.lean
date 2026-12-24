import Ml87.ShortLived.Statement.Bound
import Ml87.Common.Tools.GaussHintOne
import Ml87.Common.Tools.GaussVec
import Ml87.Common.Tools.GaussFraction
-- A copy of `ShortLived.Proof.Bayes` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The share given its noisy copy

A share `s'` from the discrete Gaussian of width `p`, its copy `e = s' + N(0, g²)` and a second share `s` drawn from the
discrete Gaussian of width `a` around `(a²/g²) e`, where `1/a² = 1/p² + 1/g²`: the pair `(s, e)` has the distribution of
`(s', e)`, exactly. The joint density of `s'`, `e` and `s` is symmetric in the two shares. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ShortLived.Bayes
open Common Common.Gauss Common.Gauss.OneHint
variable {m : ℕ} {p g a sm : ℝ}

/-- The joint density in one coordinate is symmetric in the two shares. -/
lemma swap_one (W : OneHint.Widths p g a sm) (s s' : ℤ) (e : ℝ) :
    dpm p 0 s' * phi1 g (e - s') * dpm a (a ^ 2 / g ^ 2 * e) s =
      dpm p 0 s * phi1 g (e - s) * dpm a (a ^ 2 / g ^ 2 * e) s' := by
  have h1 := W.rho_mul s e
  have h2 := W.rho_mul s' e
  unfold dpm phi1
  simp only [sub_zero]
  calc rho p s' / theta p 0 * (rho g (e - s') / (g * √(2 * π))) * (rho a (s - a ^ 2 / g ^ 2 * e) / theta a (a ^ 2 / g ^ 2 * e))
      = rho p s' * rho g (e - s') * rho a (s - a ^ 2 / g ^ 2 * e) / (theta p 0 * (g * √(2 * π)) * theta a (a ^ 2 / g ^ 2 * e)) := by
        ring
    _ = rho p s * rho g (e - s) * rho a (s' - a ^ 2 / g ^ 2 * e) / (theta p 0 * (g * √(2 * π)) * theta a (a ^ 2 / g ^ 2 * e)) := by
        rw [h1, h2]; ring
    _ = _ := by ring

/-- The density of the noise at `e - s`. -/
def noise (g : ℝ) (s : Fin m → ℤ) (e : Fin m → ℝ) : ℝ≥0∞ := ENNReal.ofReal (phi (fun _ => g) (e - fun i => (s i : ℝ)))

lemma measurable_noise (g : ℝ) (s : Fin m → ℤ) : Measurable (noise g s) :=
  ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))

/-- An integral over the noise is an integral over the copy. -/
lemma lintegral_noise (hg : 0 < g) (s : Fin m → ℤ) {F : (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F ((fun i => (s i : ℝ)) + y) ∂Gd 0 (fun _ => g) = ∫⁻ e, noise g s e * F e := by
  have hφ : Measurable fun x : Fin m → ℝ => ENNReal.ofReal (phi (fun _ => g) (x - 0)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  have hF' : Measurable fun y : Fin m → ℝ => F ((fun i => (s i : ℝ)) + y) := hF.comp (by fun_prop)
  rw [Gd_eq_withDensity _ fun _ => hg, lintegral_withDensity_eq_lintegral_mul _ hφ hF',
    ← lintegral_add_left_eq_self (fun e => noise g s e * F e) fun i => (s i : ℝ)]
  refine lintegral_congr fun y => ?_
  simp only [noise, Pi.mul_apply, sub_zero, add_sub_cancel_left]

/-- The share given the copy. -/
def given (a k : ℝ) (e : Fin m → ℝ) : PMF (Fin m → ℤ) := each m fun i => gauss a (k * e i)

lemma given_apply (ha : a ≠ 0) (k : ℝ) (e : Fin m → ℝ) (s : Fin m → ℤ) :
    given a k e s = ENNReal.ofReal (∏ i, dpm a (k * e i) (s i)) := by
  rw [given, each_apply, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _]
  simp only [ofReal_dpm ha]

lemma measurable_given (ha : a ≠ 0) (k : ℝ) (s : Fin m → ℤ) : Measurable fun e => given a k e s := by
  simp only [given_apply ha]
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dpm a (s i)).comp (by fun_prop))

lemma swap (W : OneHint.Widths p g a sm) (s s' : Fin m → ℤ) (e : Fin m → ℝ) :
    (each m fun _ => gauss p) s' * (noise g s' e * given a (a ^ 2 / g ^ 2) e s) =
      (each m fun _ => gauss p) s * noise g s e * given a (a ^ 2 / g ^ 2) e s' := by
  have hp : ∀ s : Fin m → ℤ, (each m fun _ => gauss p) s = ENNReal.ofReal (∏ i, dpm p 0 (s i)) := fun s => by
    rw [each_apply, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _]
    simp only [ofReal_dpm W.p_pos.ne']
  have h0 : ∀ (w : ℝ) (u : Fin m → ℝ) (s : Fin m → ℤ), 0 ≤ ∏ i, dpm w (u i) (s i) :=
    fun w u s => Finset.prod_nonneg fun i _ => dpm_nonneg _ _ _
  have h1 : ∀ x : Fin m → ℝ, 0 ≤ phi (fun _ => g) x := fun x => (phi_pos (fun _ => W.sg_pos) x).le
  rw [hp, hp, given_apply W.a_pos.ne', given_apply W.a_pos.ne', noise, noise, ← mul_assoc,
    ← ENNReal.ofReal_mul (h0 p (fun _ => 0) _), ← ENNReal.ofReal_mul (h0 p (fun _ => 0) _),
    ← ENNReal.ofReal_mul (mul_nonneg (h0 p (fun _ => 0) _) (h1 _)),
    ← ENNReal.ofReal_mul (mul_nonneg (h0 p (fun _ => 0) _) (h1 _))]
  congr 1
  simp only [phi, ← Finset.prod_mul_distrib, Pi.sub_apply]
  exact Finset.prod_congr rfl fun i _ => swap_one W (s i) (s' i) (e i)

/-- **Bayes.** Drawing a share, its copy, and a share again given the copy, is drawing the second share first. -/
theorem bayes (W : OneHint.Widths p g a sm) (s : Fin m → ℤ) {F : (Fin m → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    mean (each m fun _ => gauss p) (fun s' => ∫⁻ y, given a (a ^ 2 / g ^ 2) ((fun i => (s' i : ℝ)) + y) s *
        F ((fun i => (s' i : ℝ)) + y) ∂Gd 0 fun _ => g) =
      (each m fun _ => gauss p) s * ∫⁻ y, F ((fun i => (s i : ℝ)) + y) ∂Gd 0 fun _ => g := by
  have hG := measurable_given (m := m) W.a_pos.ne' (a ^ 2 / g ^ 2)
  have hN : ∀ (s : Fin m → ℤ) {F : (Fin m → ℝ) → ℝ≥0∞}, Measurable F → Measurable fun e => noise g s e * F e :=
    fun s _ hF => (measurable_noise g s).mul hF
  have hGF : Measurable fun e => given a (a ^ 2 / g ^ 2) e s * F e := (hG s).mul hF
  rw [lintegral_noise W.sg_pos s hF, ← lintegral_const_mul _ (hN s hF), mean]
  have h1 : ∀ s' : Fin m → ℤ, (each m fun _ => gauss p) s' * ∫⁻ y, given a (a ^ 2 / g ^ 2) ((fun i => (s' i : ℝ)) + y) s *
      F ((fun i => (s' i : ℝ)) + y) ∂Gd 0 (fun _ => g) =
      ∫⁻ e, (each m fun _ => gauss p) s * (noise g s e * F e) * given a (a ^ 2 / g ^ 2) e s' := fun s' => by
    rw [lintegral_noise W.sg_pos s' hGF, ← lintegral_const_mul _ (hN s' hGF)]
    refine lintegral_congr fun e => ?_
    rw [← mul_assoc (noise g s' e), ← mul_assoc, swap W s s' e]
    ring
  simp only [h1]
  have hm : ∀ s' : Fin m → ℤ, Measurable fun e => (each m fun _ => gauss p) s * (noise g s e * F e) *
      given a (a ^ 2 / g ^ 2) e s' := fun s' => ((hN s hF).const_mul _).mul (hG s')
  rw [← lintegral_tsum fun s' => (hm s').aemeasurable]
  refine lintegral_congr fun e => ?_
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- The widths of the statement meet the equation of the posterior. -/
lemma widths {p y B : ℝ} (hp : 0 < p) (hy : 2 < y) (hB : 0 < B) :
    OneHint.Widths p (Widths.copy B y) (Widths.post B p y) (p ^ 2 / √(p ^ 2 + Widths.copy B y ^ 2)) := by
  have hc : 0 < Widths.cont y := by unfold Widths.cont; nlinarith
  have hg : 0 < Widths.copy B y := Real.sqrt_pos.mpr (by positivity)
  have h := widths_exist hp hg
  have e : Widths.post B p y = (√(1 / p ^ 2 + 1 / Widths.copy B y ^ 2))⁻¹ := by
    rw [Widths.post, Real.sqrt_inv, Widths.copy, Real.sq_sqrt (by positivity), one_div_div]
  rwa [e]

end ShortLived.Bayes
