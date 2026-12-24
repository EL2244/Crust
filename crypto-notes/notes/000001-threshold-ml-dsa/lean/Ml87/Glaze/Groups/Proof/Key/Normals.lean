import Ml87.Glaze.Centred.Game.Proof.ContinuousRound
import Ml87.Glaze.Common.Tools.LatticeSum
/-! # Independent normal values from one error and their distances from a weighted mean -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian JointTest JointTest.Proof MeasureTheory ProbabilityTheory Real Classical
open Finset hiding image
open scoped ENNReal NNReal
variable {ι : Type} [Fintype ι]

theorem dual_normal (v : ℝ≥0) (L : StrongDual ℝ ℝ) : charFunDual (gaussianReal 0 v) L = Complex.exp (-(v * L 1 ^ 2 / 2 : ℝ)) := by
  have e : (L : ℝ → ℝ) = (L 1 * ·) := funext fun x => by rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_eq_charFun_map_one, e, charFun_map_mul, charFun_gaussianReal]
  congr 1; push_cast; ring
/-- The sums `e + w + g_x - s ∑ g_l/V_l`. -/
def spreadOut (V : ι → ℝ) (s : ℝ) : ℝ × ℝ × (ι → ℝ) →L[ℝ] ι → ℝ := LinearMap.toContinuousLinearMap
  { toFun y x := y.1 + y.2.1 + y.2.2 x - s * ∑ l, y.2.2 l / V l
    map_add' y z := funext fun x => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_div, sum_add_distrib]; ring
    map_smul' c y := funext fun x => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc, ← mul_sum]; ring }
theorem spreadOut_apply (V : ι → ℝ) (s : ℝ) (y) (x : ι) : spreadOut V s y x = y.1 + y.2.1 + y.2.2 x - s * ∑ l, y.2.2 l / V l := rfl
theorem map_spreadOut {V : ι → ℝ} {a b s : ℝ} (hV : ∀ x, 0 < V x) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = s) (one : s * ∑ x, 1 / V x = 1) :
    ((gaussianReal 0 a.toNNReal).prod ((gaussianReal 0 b.toNNReal).prod (Measure.pi fun x => gaussianReal 0 (V x).toNNReal))).map (spreadOut V s) =
      Measure.pi fun x => gaussianReal 0 (V x).toNNReal := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have lin (v : ι → ℝ) : L v = ∑ x, v x * L (Pi.single x 1) := by
    conv_lhs => rw [← univ_sum_single v, map_sum]
    exact sum_congr rfl fun x _ => by rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, charFunDual_pi, charFunDual_pi]
  simp only [dual_normal, ← Complex.exp_sum, ← Complex.exp_add, coe_toNNReal _ ha, coe_toNNReal _ hb, coe_toNNReal _ (hV _).le,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply]
  set t : ι → ℝ := fun x => L (Pi.single x 1) with ht
  have e1 : L (spreadOut V s (1, 0)) = ∑ x, t x := by rw [lin]; simp [spreadOut_apply, ht]
  have e2 : L (spreadOut V s (0, 1, 0)) = ∑ x, t x := by rw [lin]; simp [spreadOut_apply, ht]
  have e3 (l : ι) : L (spreadOut V s (0, 0, Pi.single l 1)) = t l - s / V l * ∑ x, t x := by
    rw [lin]
    simp only [spreadOut_apply, add_zero, zero_add, sub_mul, sum_sub_distrib, ← mul_sum]
    congr 1
    · rw [sum_eq_single l (fun x _ n => by simp [n]) (by simp)]; simp [ht]
    · rw [sum_eq_single l (fun x _ n => by simp [n]) (by simp)]; simp [ht, div_eq_mul_inv]
  simp only [e1, e2, e3]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  generalize hT : ∑ x, t x = T
  have e (l : ι) : -(V l * (t l - s / V l * T) ^ 2 / 2) = -(V l * t l ^ 2 / 2) + s * T * t l - s * T ^ 2 / 2 * (s * (1 / V l)) := by
    have := (hV l).ne'; field_simp; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hT, one]
  rw [← sum]; ring

/-- The rounding of one real to the grid. -/
theorem measurable_round (j : ℤ) : Measurable fun y : ℝ => gauss 2 (32 * y) j := by
  simp only [← ofReal_dpm two_ne_zero]
  exact ENNReal.measurable_ofReal.comp ((measurable_dpm 2 j).comp (measurable_const_mul 32))
/-- A rounded normal value lies between two multiples of the normal density at the points of the grid. -/
theorem rounded_mem {v : ℝ} (h : 4 < v) (j : ℤ) : let x := ∫⁻ y, gauss 2 (32 * y) j ∂gaussianReal 0 ((v - 4) / 1024).toNNReal
    .ofReal ((1 + delta 2)⁻¹ * phi1 √v j) ≤ x ∧ x ≤ .ofReal ((1 - delta 2)⁻¹ * phi1 √v j) := by
  intro x
  obtain ⟨a, ha, sq⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = (v - 4) / 1024 := ⟨√_, sqrt_pos.2 (by linarith), sq_sqrt (by linarith)⟩
  obtain ⟨σ, hs, sv⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 2 = v := ⟨√_, sqrt_pos.2 (by linarith), sq_sqrt (by linarith)⟩
  have root : √v = σ := by rw [← sv, sqrt_sq hs.le]
  have hw : 0 < 2 * a / σ := by positivity
  have d := one_add_delta_pos 2
  have d' := one_sub_delta_pos (α := 2) one_le_two
  have join (e : ℝ) : phi1 a (e - 0) * phi1 2 (j - 32 * e) = phi1 σ j * phi1 (2 * a / σ) (e - 32 * a ^ 2 * j / σ ^ 2) := by
    simp only [phi1, rho, div_mul_div_comm, ← exp_add]
    congr 1
    · congr 1
      have : σ ^ 2 = 1024 * a ^ 2 + 4 := by rw [sq, sv]; ring
      simp only [mul_pow, div_pow, this]
      field_simp; ring
    · field_simp
  have m (s c : ℝ) : Measurable fun e : ℝ => ENNReal.ofReal (phi1 s (e - c)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi1 s).measurable.comp (measurable_sub_const c))
  have one : ∫⁻ e, ENNReal.ofReal (phi1 (2 * a / σ) (e - 32 * a ^ 2 * j / σ ^ 2)) = 1 := by
    simp only [← gaussianPDFReal_eq_phi1 hw]; exact lintegral_gaussianPDF_eq_one _ (sq0_ne hw)
  have law : gaussianReal 0 ((v - 4) / 1024).toNNReal = volume.withDensity fun e => .ofReal (phi1 a (e - 0)) := by
    simp only [← gaussianPDFReal_eq_phi1 ha]
    rw [← sq, toNNReal_of_nonneg (sq_nonneg a)]; exact gaussianReal_of_var_ne_zero _ (sq0_ne ha)
  have sum (k : ℝ) (hk : 0 ≤ k) : ENNReal.ofReal (k * phi1 σ j) = ∫⁻ e, .ofReal (phi1 a (e - 0) * (k * phi1 2 (j - 32 * e))) := by
    simp only [mul_left_comm _ k, join, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hk (phi1_pos hs _).le)]
    rw [lintegral_const_mul _ (m ..), one, mul_one]
  simp only [x]
  rw [root, law, lintegral_withDensity_eq_lintegral_mul _ (m ..) (measurable_round j), sum _ (inv_nonneg.2 d.le), sum _ (inv_nonneg.2 d'.le)]
  simp only [Pi.mul_apply, ← ofReal_dpm two_ne_zero, ← ENNReal.ofReal_mul (phi1_pos ha _).le]
  exact ⟨lintegral_mono fun e => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dpm_mem one_le_two le_rfl (32 * e) j).1 (phi1_pos ha _).le),
    lintegral_mono fun e => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dpm_mem one_le_two le_rfl (32 * e) j).2 (phi1_pos ha _).le)⟩
/-- `e^ι`. -/
def band : ℝ := (1 + delta 2) / (1 - delta 2)
theorem one_le_band : 1 ≤ band := (one_le_div (one_sub_delta_pos one_le_two)).2 (by linarith [delta_nonneg 2])
/-- It lies within `e^ι` of a true copy, both ways. -/
theorem rounded_near {v : ℝ} (h : 4 < v) (j : ℤ) : let x := ∫⁻ y, gauss 2 (32 * y) j ∂gaussianReal 0 ((v - 4) / 1024).toNNReal
    gauss √v 0 j ≤ .ofReal band * x ∧ x ≤ .ofReal band * gauss √v 0 j := by
  intro x
  have two : 2 ≤ √v := le_sqrt_of_sq_le (by linarith)
  have d := one_add_delta_pos 2
  have d' := one_sub_delta_pos (α := 2) one_le_two
  have p := (phi1_pos (s := √v) (by linarith) j).le
  obtain ⟨lo, hi⟩ := dpm_mem one_le_two two 0 j
  obtain ⟨lo', hi'⟩ := rounded_mem h j
  have b0 : 0 ≤ band := zero_le_one.trans one_le_band
  rw [sub_zero] at lo hi
  rw [← ofReal_dpm (by linarith)]
  refine ⟨le_trans ?_ (mul_le_mul_right lo' _), hi'.trans ?_⟩ <;> rw [← ENNReal.ofReal_mul b0] <;> refine ENNReal.ofReal_le_ofReal ?_
  · refine hi.trans_eq ?_
    rw [band]; field_simp
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo b0)
    rw [band]; field_simp
theorem lintegral_all {X : Type} [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y, ∏ i, f i (y i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

end Glaze.Game.Joined.Groups
