import LowerBounds.Reject.Masked.Proof.PartDensity
/-! # The averaged weight: its mean and its mean square -/
noncomputable section
namespace LowerBounds.Reject.Masked.PartNorm
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

/-- The centred normal distribution of variance `v`. -/
abbrev gauss (v : ℝ) : Measure ℝ := gaussianReal 0 v.toNNReal

/-- The indicator of the numbers above `K`. -/
def step (K : ℝ) : ℝ → ℝ := (Set.Ioi K).indicator 1

/-- The chance that `x` plus a normal of variance `v` exceeds `K`. -/
def above (K v x : ℝ) : ℝ := ∫ z, step K (x + z) ∂gauss v

theorem measurable_step (K : ℝ) : Measurable (step K) := measurable_one.indicator measurableSet_Ioi

theorem abs_step_le (K x : ℝ) : |step K x| ≤ 1 := by
  unfold step Set.indicator; split_ifs <;> simp

theorem integrable_of_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {F : X → ℝ} (hF : Measurable F)
    {C : ℝ} (hb : ∀ x, |F x| ≤ C) : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hb)

theorem measurable_above (K v : ℝ) : Measurable (above K v) :=
  (((measurable_step K).comp measurable_add).stronglyMeasurable.integral_prod_right' (ν := gauss v)).measurable

theorem abs_above_le (K v x : ℝ) : |above K v x| ≤ 1 := by
  simpa [above] using norm_integral_le_of_norm_le_const (μ := gauss v) (C := 1) (f := fun z => step K (x + z))
    (ae_of_all _ fun z => abs_step_le K (x + z))

theorem scaled (r : ℝ) {F : ℝ → ℝ} (hF : Measurable F) : ∫ x, F x ∂gauss (r ^ 2) = ∫ x, F (r * x) ∂gaussianReal 0 1 := by
  rw [gauss, gauss_scale, integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem rooted {v : ℝ} (hv : 0 ≤ v) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂gauss v = ∫ x, F (√v * x) ∂gaussianReal 0 1 := by rw [← scaled _ hF, sq_sqrt hv]

theorem conv {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hb : ∀ x, |F x| ≤ C) :
    ∫ y, ∫ z, F (y + z) ∂gauss v ∂gauss u = ∫ x, F x ∂gauss (u + v) := by
  rw [← integral_conv (integrable_of_le _ hF hb), gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hu hv]

theorem mean_above {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (K x : ℝ) : ∫ y, above K v (x + y) ∂gauss u = above K (u + v) x := by
  unfold above
  simp_rw [add_assoc]
  exact conv hu hv (F := fun t => step K (x + t)) ((measurable_step K).comp (by fun_prop)) fun t => abs_step_le K _

theorem cut_eq {t : ℝ} (ht : t < 1) (K x : ℝ) : cut K t x = above K (1 - t) x / tail K := by
  have hc : 0 < √(1 - t) := sqrt_pos.2 (by linarith)
  rw [cut, above, rooted (by linarith) (F := fun z => step K (x + z)) ((measurable_step K).comp (by fun_prop)), tail,
    ← integral_indicator_one measurableSet_Ioi]
  congr 2
  ext z
  have : (K - x) / √(1 - t) < z ↔ K < x + √(1 - t) * z := by rw [div_lt_iff₀ hc]; constructor <;> intro <;> linarith
  simp only [step, Set.indicator, Set.mem_Ioi, this, Pi.one_apply]

/-- A reflection of two standard normals. -/
theorem turn {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (a * p.1 + b * p.2, b * p.1 - a * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have key : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → a * c + b * d = 0 →
      (normal (Fin 2)).map (fun g => (a * g 0 + b * g 1, c * g 0 + d * g 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    fun a b c d h h' h0 => by
    have := map_inner_pair (α := Fin 2) (v := !₂[a, b]) (w := !₂[c, d])
      (by simp [PiLp.inner_apply, Fin.sum_univ_two]; linarith)
    have n1 : ‖(!₂[a, b] : Euc (Fin 2))‖ ^ 2 = 1 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h]
    have n2 : ‖(!₂[c, d] : Euc (Fin 2))‖ ^ 2 = 1 := by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h']
    rw [n1, n2, Real.toNNReal_one] at this
    rw [← this]
    congr 1
    ext g <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring
  conv_lhs => rw [← key 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)]
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← key a b b (-a) h (by linarith) (by ring)]
  congr 1
  ext g <;> simp [sub_eq_add_neg]

theorem sq_above {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (K : ℝ) : ∫ x, above K (1 - s) x ^ 2 ∂gauss s =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {p | K < p.1 ∧ K < s * p.1 + √(1 - s ^ 2) * p.2} := by
  have ha : √(1 - s) ^ 2 = 1 - s := sq_sqrt (by linarith)
  have hs : √s ^ 2 = s := sq_sqrt h0
  set a := √(1 - s)
  have mo := measurable_above K (1 - s)
  have ms := measurable_step K
  have bd : ∀ x y, |step K x * above K (1 - s) y| ≤ 1 := fun x y => by
    rw [abs_mul]; exact mul_le_one₀ (abs_step_le K x) (abs_nonneg _) (abs_above_le K _ y)
  have mg : Measurable fun p : ℝ × ℝ => step K p.1 * above K (1 - s) (s * p.1 + √s * a * p.2) :=
    (ms.comp measurable_fst).mul (mo.comp (by fun_prop))
  have left : ∫ x, above K (1 - s) x ^ 2 ∂gauss s = ∫ p : ℝ × ℝ, step K p.1 * above K (1 - s) (s * p.1 + √s * a * p.2)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← turn (a := √s) (b := a) (by linarith), integral_map (by fun_prop) mg.aestronglyMeasurable,
      integral_prod _ (integrable_of_le _ (by fun_prop) fun p => bd _ _), rooted h0 (mo.pow_const 2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : ∀ z, s * (√s * x + a * z) + √s * a * (a * x - √s * z) = √s * x := fun z => by
      linear_combination (√s * x) * ha - (a * z) * hs
    simp only [e]
    rw [integral_mul_const, sq]
    congr 1
    exact rooted (by linarith) (F := fun z => step K (√s * x + z)) (ms.comp (by fun_prop))
  have hS : MeasurableSet {p : ℝ × ℝ | K < p.1 ∧ K < s * p.1 + √(1 - s ^ 2) * p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (g := fun p : ℝ × ℝ => s * p.1 + √(1 - s ^ 2) * p.2) measurable_const (by fun_prop))
  rw [left, ← integral_indicator_one hS, integral_prod _ (integrable_of_le _ mg fun p => bd _ _),
    integral_prod _ ((integrable_const 1).indicator hS)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e1 : ∫ z, above K (1 - s) (s * y + √s * a * z) ∂gaussianReal 0 1 = above K (1 - s ^ 2) (s * y) := by
    rw [← scaled (√s * a) (F := fun z => above K (1 - s) (s * y + z)) (mo.comp (by fun_prop)),
      mean_above (sq_nonneg _) (by linarith), mul_pow, hs, ha]
    congr 1; ring
  simp only
  rw [integral_const_mul, e1, above, rooted (by nlinarith) (F := fun z => step K (s * y + z)) (ms.comp (by fun_prop)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [step, Set.indicator, Set.mem_Ioi, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> simp_all

theorem measurable_cut {t : ℝ} (ht : t < 1) (K : ℝ) : Measurable (cut K t) := by
  rw [funext (cut_eq ht K)]; exact (measurable_above K _).div_const _

theorem abs_cut_le {t : ℝ} (ht : t < 1) (K x : ℝ) : |cut K t x| ≤ 1 / tail K := by
  have : 0 ≤ tail K := measureReal_nonneg
  rw [cut_eq ht, abs_div, abs_of_nonneg this]
  exact div_le_div_of_nonneg_right (abs_above_le K _ x) this

theorem mean_cut {θ θ' : ℝ} (h0 : 0 ≤ θ) (h1 : θ + θ' < 1) (K x : ℝ) :
    ∫ t, cut K (θ + θ') (x + t) ∂gauss θ = cut K θ' x := by
  simp_rw [cut_eq h1]
  rw [integral_div, mean_above h0 (by linarith), cut_eq (by linarith)]
  congr 2; ring

theorem sq_cut {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (K : ℝ) : ∫ x, cut K s x ^ 2 ∂gauss s = both K s := by
  simp_rw [cut_eq h1, div_pow]
  rw [integral_div, sq_above h0 h1, both]

end LowerBounds.Reject.Masked.PartNorm
