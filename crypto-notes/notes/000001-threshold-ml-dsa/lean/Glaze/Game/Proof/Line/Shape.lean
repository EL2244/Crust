import Glaze.Game.Proof.Line.ShapeCoin
/-! # Shifts and cosine by rejection -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal
namespace Shape
variable {x : Entry} {t : ℝ}

theorem slab {u : ℝ} (h0 : 1 / 128 ≤ u) (h1 : u ≤ 1) :
    ENNReal.ofReal (Qty.dens * (1 - u ^ 2) ^ 127 / 128) ≤ projLaw 256 1 (Set.Icc (u - 1 / 128) u) := by
  have p : 0 ≤ 1 - u ^ 2 := by nlinarith
  have := Qty.dens_pos
  rw [Qty.projLaw_eq, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc (by linarith) h1)]
  calc _ = ∫⁻ _ in Set.Icc (u - 1 / 128) u, ENNReal.ofReal (Qty.dens * (1 - u ^ 2) ^ 127) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), sub_sub_cancel, mul_one_div]
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p (by nlinarith [hv.1, hv.2]) _) this.le)
theorem phi_le_one (t0 : 0 ≤ t) (t4 : t ≤ 4) (y) : phi t x y ≤ 1 := by
  have m1 := one_le_mgf t0
  have d0 := Qty.dens_pos
  have d2 := Qty.dens_le
  have ep := exp_pos (t * gain x y)
  obtain ⟨a0, a1, a2⟩ := Qty.hi_le (Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2))
  rw [phi, div_le_one (by positivity), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  rcases le_total (1 - y.2 ^ 2) 0 with n | n
  · have := Odd.pow_nonpos (n := 127) ⟨63, rfl⟩ n
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos d0.le this) ep.le).trans (by positivity)
  have one : (1 - y.2 ^ 2) ^ 127 ≤ 1 := pow_le_one₀ n (by linarith [sq_nonneg y.2])
  have pos : 0 ≤ (1 - y.2 ^ 2) ^ 127 := pow_nonneg n _
  rcases le_total y.2 (1 / 128) with s | s
  · have g : gain x y ≤ 1 / 4 := by
      have := Qty.excess_mono (Qty.ends (Qty.shell_lt (x.j + y.1.1) (x.j' + y.1.2))) s
      rw [Qty.excess_pos (x := 1 / 128) (by norm_num)] at this
      exact this.trans (by linarith)
    have e : exp (t * gain x y) ≤ 3 := (exp_le_exp.2 (by nlinarith)).trans (exp_one_lt_d9.le.trans (by norm_num))
    have := mul_le_mul (mul_le_mul d2 one pos (by norm_num)) e ep.le (by norm_num)
    linarith
  have u1 : y.2 ≤ 1 := by nlinarith
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  have key : ENNReal.ofReal (exp (t * gain x y) / 4) * shape ({y.1} ×ˢ Set.Icc (y.2 - 1 / 128) y.2) ≤ .ofReal (mgf t) := by
    rw [mgf_eq (x := x), ofReal_integral_eq_lintegral_ofReal (integrable_gain _) (.of_forall fun _ => (exp_pos _).le), ← setLIntegral_const]
    refine le_trans (setLIntegral_mono' ((measurableSet_singleton _).prod measurableSet_Icc) fun v hv => ENNReal.ofReal_le_ofReal ?_)
      (setLIntegral_le_lintegral _ _)
    obtain ⟨e, v1, v2⟩ := hv
    have g : t * gain x y - 3 / 4 ≤ t * gain x v := by
      simp only [gain, Set.mem_singleton_iff.1 e]
      rw [Qty.excess_pos (x := y.2) (by linarith), Qty.excess_pos (x := v.2) (by linarith)]
      generalize Qty.hi _ = h at *
      have : t * h ≤ 4 * 23.6 := mul_le_mul t4 a2 (a0.trans a1) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left v1 (mul_nonneg t0 (a0.trans a1))]
    refine le_trans ?_ (exp_le_exp.2 g)
    rw [sub_eq_add_neg, exp_add]
    nlinarith [add_one_le_exp (-(3 / 4 : ℝ))]
  have one : Glaze.unif (ZMod 32 × ZMod 32) {y.1} = .ofReal (1 / 1024) := by
    rw [Glaze.unif, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, Fintype.card_prod, ZMod.card, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    norm_num
  rw [shape, Measure.prod_prod, one] at key
  replace key := (mul_le_mul_right (mul_le_mul_right (slab s u1) _) _).trans key
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by linarith)] at key
  generalize (1 - y.2 ^ 2) ^ 127 = z at *
  linarith

/-- The plain draw. -/
def flat : Measure ((ZMod 32 × ZMod 32) × ℝ) := (Glaze.unif _).prod volume[|Set.Ico (-1) 1]
instance : IsProbabilityMeasure (volume[|Set.Ico (-1 : ℝ) 1]) := cond_isProbabilityMeasure_of_finite (by simp) (by simp)
theorem measurable_phi : Measurable fun y => ENNReal.ofReal (phi t x y) := by
  have := measurable_gain (x := x)
  unfold phi; fun_prop
theorem flat_phi (t0 : 0 ≤ t) : flat.withDensity (fun y => .ofReal (phi t x y)) =
    ENNReal.ofReal (1 / 2 ^ 20) • shape.withDensity fun y => .ofReal (exp (t * gain x y) / mgf t) := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := measurable_gain (x := x)
  have m1 := one_le_mgf t0
  rw [flat, shape, Qty.projLaw_eq, prod_withDensity_right (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop), ProbabilityTheory.cond,
    restrict_Ico_eq_restrict_Icc, Measure.prod_smul_right, withDensity_smul_measure, ← withDensity_smul _ measurable_phi,
    ← withDensity_smul _ (by fun_prop), Real.volume_Ico, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  congr 1
  funext y
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by norm_num), phi]
  generalize (1 - y.2 ^ 2) ^ 127 = z
  congr 1
  ring
theorem even_unit (n : ℕ) : Shadows (evenBy (-2 ^ n) (n + 1)) volume[|Set.Ico (-1 : ℝ) 1] (fun b u => |b / 2 ^ n - u| ≤ 2⁻¹ ^ n ∧ |u| ≤ 1) 0 := by
  have h := Shadows.even (-2 ^ n) (n + 1) n
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show ((-2 ^ n : ℤ) : ℝ) / 2 ^ n = -1 by push_cast; field_simp,
    show (((-2 ^ n : ℤ) : ℝ) + 2 ^ (n + 1)) / 2 ^ n = 1 by push_cast; field_simp; ring] at h
  refine (h.avoid (bad := {u | ¬ |u| ≤ 1}) (η := 0) ?_).mono (fun b _ u ⟨⟨a, c⟩, d⟩ => ⟨?_, not_not.1 d⟩) (by simp)
  · rw [cond_apply measurableSet_Ico, show Set.Ico (-1 : ℝ) 1 ∩ {u | ¬ |u| ≤ 1} = ∅ from
      Set.eq_empty_of_forall_notMem fun u hu => hu.2 (abs_le.2 ⟨hu.1.1, hu.1.2.le⟩), measure_empty, mul_zero]
  · rw [inv_pow, show (b : ℝ) / 2 ^ n - u = (b - 2 ^ n * u) * (2 ^ n)⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 p)]
    exact mul_le_of_le_one_left (inv_pos.2 p).le (abs_le.2 ⟨by linarith, by linarith⟩)
theorem half_pow (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k = .ofReal (2⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem edge_rare : shape {y | ¬ |y.2| ≤ 1 - 2⁻¹ ^ 10} ≤ .ofReal (2⁻¹ ^ 1000) := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  have m : MeasurableSet {u : ℝ | ¬ |u| ≤ 1 - 2⁻¹ ^ 10} := (measurableSet_le (f := fun u : ℝ => |u|) (by fun_prop) measurable_const).compl
  rw [show {y : (ZMod 32 × ZMod 32) × ℝ | ¬ |y.2| ≤ 1 - 2⁻¹ ^ 10} = Set.univ ×ˢ {u : ℝ | ¬ |u| ≤ 1 - 2⁻¹ ^ 10} by ext; simp, shape,
    Measure.prod_prod, measure_univ, one_mul, Qty.projLaw_eq, withDensity_apply _ m, Measure.restrict_restrict m]
  calc _ ≤ ∫⁻ _ in {u : ℝ | ¬ |u| ≤ 1 - 2⁻¹ ^ 10} ∩ Set.Icc (-1) 1, ENNReal.ofReal (2⁻¹ ^ 1001) :=
        setLIntegral_mono' (m.inter measurableSet_Icc) fun u hu => ENNReal.ofReal_le_ofReal ?_
    _ ≤ ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (2⁻¹ ^ 1001) := lintegral_mono_set Set.inter_subset_right
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  have a := not_le.1 hu.1
  have b : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.2.1, hu.2.2]
  have c : 1 - u ^ 2 ≤ 2⁻¹ ^ 9 := by rw [← sq_abs]; nlinarith
  exact (mul_le_mul Qty.dens_le (pow_le_pow_left₀ b c _) (pow_nonneg b _) (by norm_num)).trans (by norm_num)

end Shape
open Shape

theorem shapeNear : ShapeNear := fun ρ c σ t x h => by
  intro l
  have := unif_prob (ZMod 32 × ZMod 32)
  have t0 : 0 ≤ lam ρ c σ t x := lam_nonneg
  have t4 := lam_le h
  have e := flat_phi (x := x) t0
  rw [← tilted_eq] at e
  have : IsProbabilityMeasure (shape.tilted fun y => t * bound ρ c σ x y) := isProbabilityMeasure_tilted integrable_bound
  have total : ∫⁻ y, .ofReal (phi (lam ρ c σ t x) x y) ∂flat = .ofReal (1 / 2 ^ 20) := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, e, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h1 := ((Shadows.unif (ZMod 32 × ZMod 32)).prod (even_unit P)).reject (measurable_phi (t := lam ρ c σ t x) (x := x))
    (fun y => ENNReal.ofReal_le_one.2 (phi_le_one t0 t4 y))
    (fun b y r => Shape.coin_near t0 t4 (slope_abs h) (slope_le h) r.1 r.2.1 r.2.2 (phi_le_one t0 t4 y) rfl) (a := .ofReal (15 / 2 ^ 24))
    (le_of_le_of_eq (by
      rw [zero_add, zero_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)) total.symm) (3 * 2 ^ 26) (0, 0)
  rw [← Shape.flat, total, e, smul_smul, ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, one_smul] at h1
  have rare : (shape.tilted fun y => t * bound ρ c σ x y) {y | ¬ |y.2| ≤ 1 - 2⁻¹ ^ 10} ≤ .ofReal (2⁻¹ ^ 252) := by
    refine (tiltBounded ρ c σ t x h _).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two]
    refine (mul_le_mul_right edge_rare _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (h1.avoid rare).mono (fun b _ y ⟨⟨⟨e, w, u⟩, _⟩, n⟩ => ⟨e, w, not_not.1 n, ?_⟩) ?_
  · have a := abs_le.1 (rise_near (x := x) t0 t4 (slope_abs h) e w u)
    have f : |t * ((fix 640 (margin ρ σ) : ℝ) / 2 ^ 640 - margin ρ σ)| ≤ 100 * 2⁻¹ ^ 640 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul (tilt_le h) (fix_near ..) (abs_nonneg _) (by norm_num)
    rw [Shape.bound_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast, abs_le]
    rw [abs_le] at f
    constructor <;> linarith [a.1, a.2, f.1, f.2]
  · have a : (1 - ENNReal.ofReal (15 / 2 ^ 24)) ^ (3 * 2 ^ 26) ≤ 2⁻¹ ^ 252 := tries_le (by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
    refine (add_le_add_left (add_le_add_left a _) _).trans ?_
    rw [zero_add, zero_add, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line
