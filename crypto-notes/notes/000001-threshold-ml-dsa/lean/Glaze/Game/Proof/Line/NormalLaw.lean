import Glaze.Game.Proof.Line.Plan
import Glaze.Game.Proof.Fixed.NormalTail
/-! # Normal values on whole numbers: the laws -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open scoped ENNReal

/-- The density at a point of a short interval lies near its mean there. -/
theorem pdf_le_mean {a h x : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hx : x ∈ Set.Ico a (a + h)) (b : |x| ≤ 64) :
    gaussianPDF 0 1 x ≤ gaussianReal 0 1 (Set.Ico a (a + h)) * (ENNReal.ofReal h)⁻¹ + .ofReal (65 * h) * gaussianPDF 0 1 x := by
  have p0 := gaussianPDFReal_nonneg 0 1 x
  have low : ENNReal.ofReal ((1 - 65 * h) * gaussianPDFReal 0 1 x) * .ofReal h ≤ gaussianReal 0 1 (Set.Ico a (a + h)) := by
    rw [gaussianReal_apply _ one_ne_zero]
    refine le_trans (le_of_eq ?_) (setLIntegral_mono (f := fun _ => ENNReal.ofReal ((1 - 65 * h) * gaussianPDFReal 0 1 x))
      (measurable_gaussianPDF _ _) fun y hy => ENNReal.ofReal_le_ofReal ?_)
    · rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left]
    · simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : exp (-y ^ 2 / 2) = exp ((x ^ 2 - y ^ 2) / 2) * exp (-x ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (add_one_le_exp _)) (exp_pos _).le
      obtain ⟨b1, b2⟩ := abs_le.1 b
      have d : |y - x| ≤ h := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      obtain ⟨d1, d2⟩ := abs_le.1 d
      have s : |y + x| ≤ 129 := abs_le.2 ⟨by linarith, by linarith⟩
      have := (le_abs_self _).trans ((abs_mul (y - x) (y + x)).le.trans (mul_le_mul d s (abs_nonneg _) h0.le))
      nlinarith
  rw [← div_eq_mul_inv, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (add_le_add_left ((ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 h0).ne') (.inl ENNReal.ofReal_ne_top)).2 low) _)
  exact le_trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) ENNReal.ofReal_add_le

theorem floor_cell (k : ℕ) (c : ℤ) : {e : ℝ | ⌊2 ^ k * e⌋ = c} = Set.Ico ((c : ℝ) / 2 ^ k) (c / 2 ^ k + 1 / 2 ^ k) := by
  have S0 : (0 : ℝ) < 2 ^ k := by positivity
  ext x
  simp only [Set.mem_setOf_eq, Int.floor_eq_iff, Set.mem_Ico, ← add_div, div_le_iff₀ S0, lt_div_iff₀ S0, mul_comm x]

/-- A cell by its mass, and then a uniform point in it. -/
theorem cells_shadow {k n p : ℕ} (hp : p = k + n) : Shadows ((Flurry.cell k 1).bind fun c => evenBy (c * 2 ^ n) n) (gaussianReal 0 1)
    (fun b x => ((b : ℝ) ≤ 2 ^ p * x ∧ 2 ^ p * x < b + 1) ∧ |x| ≤ 64) (.ofReal (65 * (1 / 2 ^ k)) + gaussianReal 0 1 {x | 64 ≤ |x|}) := fun F G m one le => by
  subst hp
  have S0 : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have S1 : (1 : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  let S : Set ℝ := {x | |x| ≤ 64}
  have mS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have m' : Measurable (S.indicator G) := m.indicator mS
  have one' (x) : S.indicator G x ≤ 1 := (Set.indicator_le_self _ _ x).trans (one x)
  let I (c : ℤ) : Set ℝ := {e | ⌊2 ^ k * e⌋ = c}
  have mI (c) : MeasurableSet (I c) := by simp only [I]; rw [floor_cell]; exact measurableSet_Ico
  have cell (c) : Flurry.cell k 1 c = gaussianReal 0 1 (I c) := by rw [Flurry.Bridged.cell_apply]; simp [I]
  have vol (c) : volume (I c) = .ofReal (1 / 2 ^ k) := by simp only [I]; rw [floor_cell, Real.volume_Ico, add_sub_cancel_left]
  let ψ (x : ℝ) : ℝ≥0∞ := Flurry.cell k 1 ⌊2 ^ k * x⌋ * (ENNReal.ofReal (1 / 2 ^ k))⁻¹
  have point (x) : gaussianPDF 0 1 x * S.indicator G x ≤ ψ x * S.indicator G x + .ofReal (65 * (1 / 2 ^ k)) * gaussianPDF 0 1 x := by
    by_cases h : x ∈ S
    · have := pdf_le_mean S0 S1 ((Set.ext_iff.1 (floor_cell k ⌊2 ^ k * x⌋) x).1 rfl) h
      rw [← floor_cell] at this
      refine (mul_le_mul_left this _).trans ?_
      rw [add_mul]
      exact add_le_add (by simp only [ψ]; rw [cell]) (mul_le_of_le_one_right' (one' x))
    · simp [Set.indicator_of_notMem h]
  have parts : ∫⁻ x, ψ x * S.indicator G x ≤ mean ((Flurry.cell k 1).bind fun c => evenBy (c * 2 ^ n) n) F := by
    have all : ⋃ c, I c = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, rfl⟩
    rw [← setLIntegral_univ, ← all, lintegral_iUnion mI fun c c' h => Set.disjoint_left.2 fun x a b => h (a.symm.trans b), mean_bind, mean]
    refine ENNReal.tsum_le_tsum fun c => ?_
    rw [setLIntegral_congr_fun (g := fun x => Flurry.cell k 1 c * (ENNReal.ofReal (1 / 2 ^ k))⁻¹ * S.indicator G x) (mI c)
      (fun x (hx : ⌊2 ^ k * x⌋ = c) => by simp only [ψ, hx]), lintegral_const_mul _ m', mul_assoc]
    refine mul_le_mul_right ?_ _
    have := Shadows.even (c * 2 ^ n) n (k + n) F _ m' one' fun b x h => by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; exact le b x ⟨h, hx⟩
      · simp [Set.indicator_of_notMem hx]
    have e : Set.Ico (((c * 2 ^ n : ℤ) : ℝ) / 2 ^ (k + n)) ((((c * 2 ^ n : ℤ) : ℝ) + 2 ^ n) / 2 ^ (k + n)) = I c := by
      simp only [I]; rw [floor_cell]; push_cast; congr 1 <;> field_simp <;> ring
    rwa [e, ProbabilityTheory.cond, lintegral_smul_measure, vol, add_zero] at this
  have inner : ∫⁻ x, S.indicator G x ∂gaussianReal 0 1 ≤ mean ((Flurry.cell k 1).bind fun c => evenBy (c * 2 ^ n) n) F + .ofReal (65 * (1 / 2 ^ k)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) m']
    refine (lintegral_mono point).trans ?_
    rw [lintegral_add_right _ ((measurable_gaussianPDF 0 1).const_mul _), lintegral_const_mul _ (measurable_gaussianPDF 0 1),
      lintegral_gaussianPDF_eq_one 0 one_ne_zero, mul_one]
    exact add_le_add_left parts _
  rw [← lintegral_add_compl G mS, ← lintegral_indicator mS, ← add_assoc]
  refine add_le_add inner ((lintegral_mono one).trans ?_)
  rw [setLIntegral_one]
  exact measure_mono fun x (hx : ¬ |x| ≤ 64) => (not_le.1 hx).le

theorem normal_out : gaussianReal 0 1 {x | 64 ≤ |x|} ≤ .ofReal (1 / 2 ^ 600) := by
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((Fixed.mills_abs (by norm_num)).trans ?_)
  have r := Fixed.root_two_pi.1
  have e : exp (-(64 : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ 600 :=
    calc _ ≤ exp ((600 : ℕ) * (-1)) := exp_le_exp.2 (by norm_num)
      _ = exp (-1) ^ 600 := exp_nat_mul _ _
      _ ≤ (1 / 2) ^ 600 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_neg_one_lt_d9]) _
      _ = _ := by rw [div_pow, one_pow]
  have p := exp_pos (-(64 : ℝ) ^ 2 / 2)
  generalize exp (-(64 : ℝ) ^ 2 / 2) = y at *
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

theorem cell_ladder : Common.excess (Flurry.cell 512 1) (Cost.Leak.ladder (4 ^ 512) 1 254) ≤ .ofReal (1 / 2 ^ 509 + 1 / 2 ^ 545) := by
  have a := Cost.Leak.cellNear 1 le_rfl
  have b := Cost.Leak.ladderNear (4 ^ 512) 1 254 one_pos le_rfl (by decide +kernel) (by decide +kernel)
  rw [show √(((4 ^ 512 : ℕ) : ℝ) / (1 : ℕ)) = 2 ^ 512 * 1 by
    rw [Nat.cast_pow, Nat.cast_one, div_one, mul_one, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, pow_right_comm, sqrt_sq (by positivity)]] at b
  exact excess_le_ofReal ((statDist_triangle _ _ _).trans (add_le_add a b))

theorem within_floor {b : ℤ} {x : ℝ} (h : (b : ℝ) ≤ 2 ^ P * x ∧ 2 ^ P * x < b + 1) : Within (2⁻¹ ^ P) b x := by
  rw [Within, inv_pow]
  have S0 : (0 : ℝ) < 2 ^ P := by positivity
  generalize (2 : ℝ) ^ P = S at *
  rw [show b / S - x = (b - S * x) * S⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 S0)]
  exact mul_le_of_le_one_left (inv_pos.2 S0).le (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)

theorem ofReal_half (k : ℕ) : ENNReal.ofReal (1 / 2 ^ k) = 2⁻¹ ^ k := by
  rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem normalNear : NormalNear := by
  refine ((cells_shadow (k := 512) (n := P - 512) (p := P) rfl).near
    ((excess_bind_left _ _ _).trans cell_ladder)).mono (fun b _ x h => ⟨within_floor h.1, h.2⟩) ?_
  refine (add_le_add_left (add_le_add_right normal_out _) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_half]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem normals_near (h : NormalNear) {n : ℕ} (hn : n ≤ 1024) : Shadows (each n fun _ => normalBy) (Measure.pi fun _ => gaussianReal 0 1)
    (fun G g => ∀ i, Normal (G i) (g i)) (2⁻¹ ^ 490) := by
  refine (Shadows.pi fun _ => h).mono (fun _ _ _ => id) ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ofReal_half, ← ofReal_half, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  have : (n : ℝ) ≤ 1024 := by exact_mod_cast hn
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))

theorem vectorNear : VectorNear := by
  have := Shadows.map (f := id) (g := (WithLp.toLp 2 : (Fin 257 → ℝ) → Vec 257)) (PiLp.continuous_toLp 2 _).measurable
    (R' := fun (G : Ints 257) (g : Vec 257) => ∀ i, Normal (G i) (g i)) (normals_near normalNear (by norm_num))
  rwa [PMF.map_id, map_pi_eq_stdGaussian] at this

end Glaze.Game.Line
