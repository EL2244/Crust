import Common.Laws
import Common.Tools.Mean
import Common.Tools.GaussMass
import Common.Tools.GaussMeasure
/-! # Vectors of independent discrete Gaussians

Masses, shifts and symmetry of `each m fun i => gauss (s i) (u i)`, of `gauss₂`, and their means as integrals against `D`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

namespace Common.Gauss

/-- The mass of a vector of independent draws is the product of the masses. -/
theorem each_eq {α : Type} : ∀ (m : ℕ) (p : Fin m → PMF α) (x : Fin m → α), each m p x = ∏ i, p i (x i) :=
  fun _ p x => each_apply p x

lemma ofReal_dpm {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : ENNReal.ofReal (dpm s u x) = gauss s u x := by
  rw [gauss_apply hs]; rfl

/-- A mean over independent Gaussian values is an integral against `D s u`. -/
theorem mean_each_gauss {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (G : (Fin m → ℤ) → ℝ≥0∞) :
    mean (each m fun i => gauss (s i) (u i)) G = ∫⁻ x, G x ∂D s u := by
  rw [lintegral_countable', mean]
  refine tsum_congr fun x => ?_
  rw [each_eq, D_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (ofReal_dpm (hs i) _ _).symm

/-- The same for an array of vectors. -/
theorem mean_each2_gauss {N m : ℕ} {s : ℝ} (hs : s ≠ 0) (u : Fin N × Fin m → ℝ) (G : (Fin N → Fin m → ℤ) → ℝ≥0∞) :
    mean (each N fun i => each m fun k => gauss s (u (i, k))) G =
      ∫⁻ z, G (fun i k => z (i, k)) ∂D (fun _ => s) u := by
  rw [lintegral_countable', mean, ← (Equiv.curry (Fin N) (Fin m) ℤ).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [each_eq, D_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _, mul_comm,
    Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [each_eq]
    exact Finset.prod_congr rfl fun k _ => (ofReal_dpm hs _ _).symm

/-- Moving the centres of an array of Gaussian values by integers. -/
theorem mean_each2_shift {N m : ℕ} {s : ℝ} (hs : s ≠ 0) (t : Fin N → Fin m → ℤ) (G : (Fin N → Fin m → ℤ) → ℝ≥0∞) :
    mean (each N fun _ => each m fun _ => gauss s) (fun r => G (fun i => t i + r i)) =
      mean (each N fun i => each m fun k => gauss s (t i k)) G := by
  rw [mean, mean, ← (Equiv.subRight t).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.subRight_apply, each_eq, Pi.sub_apply, add_sub_cancel]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  exact gauss_shift hs _ _

/-- A mean of a product of functions of single coordinates is the product of their means. -/
theorem mean_each_prod {α : Type} : ∀ {m : ℕ} (p : Fin m → PMF α) (f : Fin m → α → ℝ≥0∞),
    mean (each m p) (fun x => ∏ i, f i (x i)) = ∏ i, mean (p i) (f i)
  | 0, _, _ => by simp
  | m + 1, p, f => by
    have ih := mean_each_prod (fun i => p i.succ) fun i => f i.succ
    simp only [each, mean_bind', mean_pure', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mean_mul, ih,
      mean_mul_const]

variable {m : ℕ}

/-- The mass of a vector of independent Gaussian values. -/
theorem each_gauss_apply {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (x : Fin m → ℤ) :
    (each m fun i => gauss (s i) (u i)) x =
      .ofReal (rexp (-∑ i, ((x i : ℝ) - u i) ^ 2 / (2 * s i ^ 2)) / ∏ i, theta (s i) (u i)) := by
  rw [each_apply, ← D_proportional, D_real_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => dpm_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (ofReal_dpm (hs i) _ _).symm

theorem each_gauss_pos {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) (x : Fin m → ℤ) :
    0 < (each m fun i => gauss (s i) (u i)) x := by
  rw [each_apply, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ => (gauss_pos (hs i) _ _).ne'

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

theorem each_gauss_map_neg {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (u : Fin m → ℝ) :
    (each m fun i => gauss (s i) (u i)).map (fun x => -x) = each m fun i => gauss (s i) (-u i) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (-x), if_pos (neg_neg x).symm]
  · simp only [each_apply, Pi.neg_apply]
    exact Finset.prod_congr rfl fun i _ => by rw [← gauss_neg (hs i), neg_neg]
  · intro y hy
    rw [if_neg fun h => hy (by rw [h, neg_neg])]

/-- A centred Gaussian vector of one width keeps its distribution under a signed permutation of the coordinates. -/
theorem each_gauss_signed {s : ℝ} (hs : s ≠ 0) (e : Equiv.Perm (Fin m)) (sg : Fin m → Bool) :
    (each m fun _ => gauss s).map (fun v i => if sg i then -v (e i) else v (e i)) = each m fun _ => gauss s := by
  let φ : (Fin m → ℤ) ≃ (Fin m → ℤ) :=
    ⟨fun v i => if sg i then -v (e i) else v (e i), fun v i => if sg (e.symm i) then -v (e.symm i) else v (e.symm i),
      fun v => funext fun i => by by_cases h : sg (e.symm i) <;> simp [h],
      fun v => funext fun i => by by_cases h : sg i <;> simp [h]⟩
  change (each m fun _ => gauss s).map φ = _
  ext x
  rw [PMF.map_apply, tsum_eq_single (φ.symm x), if_pos (φ.apply_symm_apply x).symm]
  · simp only [each_apply]
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 := gauss_neg hs 0 (x i)
    rw [neg_zero] at h0
    by_cases h : sg i <;> simp [φ, h, h0]
  · intro y hy
    rw [if_neg fun h => hy (by rw [h]; exact (φ.symm_apply_apply y).symm)]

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

/-- Adding an integer pair to a centred Gaussian pair gives the Gaussian pair around it. -/
theorem gauss₂_map_add {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (t : Pair) :
    (gauss₂ s1 s2).map (· + t) = indep₂ (fun i => gauss s1 (t.1 i)) fun i => gauss s2 (t.2 i) := by
  ext x
  rw [PMF.map_apply, tsum_eq_single (x - t), if_pos (sub_add_cancel x t).symm, gauss₂_apply, indep₂_apply]
  · simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, gauss_shift h1, gauss_shift h2]
  · intro y hy
    rw [if_neg fun h => hy (by rw [h, add_sub_cancel_right])]

end Common.Gauss
