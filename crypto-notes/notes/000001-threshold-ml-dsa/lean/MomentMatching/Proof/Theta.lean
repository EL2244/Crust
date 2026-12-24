import MomentMatching.Statement
/-! # Theta sums on the integers -/

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace MomentMatching.Proof.Mass

theorem summable_exp_neg_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-((n : ℝ) ^ 2 / (2 * a))) := by
  have hnat : Summable fun n : ℕ => Real.exp (-((n : ℝ) ^ 2 / (2 * a))) := by
    have hc : -(2 * a)⁻¹ < 0 := neg_neg_of_pos (by positivity)
    have h := Real.summable_exp_nat_mul_of_ge hc (f := fun n : ℕ => (n : ℝ) ^ 2) fun n => by
      exact_mod_cast Nat.le_self_pow two_ne_zero n
    refine h.congr fun n => ?_
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using hnat

end MomentMatching.Proof.Mass
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators Real
namespace MomentMatching.Proof.Mass
noncomputable def theta (u c : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-((n : ℝ) - c) ^ 2 / (2 * u))

theorem summable_theta {u : ℝ} (hu : 0 < u) (c : ℝ) :
    Summable fun n : ℤ => Real.exp (-((n : ℝ) - c) ^ 2 / (2 * u)) := by
  have h2 : 0 < 2 * u := by positivity
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_exp_neg_sq_int h2).mul_left (Real.exp (c ^ 2 / (2 * u))))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : c ^ 2 / (2 * u) + -((n : ℝ) ^ 2 / (2 * (2 * u))) - -((n : ℝ) - c) ^ 2 / (2 * u)
      = ((n : ℝ) - 2 * c) ^ 2 / (4 * u) := by
    field_simp
    ring
  have h3 : 0 ≤ ((n : ℝ) - 2 * c) ^ 2 / (4 * u) := by positivity
  linarith

theorem theta_pos {u : ℝ} (hu : 0 < u) (c : ℝ) : 0 < theta u c :=
  (summable_theta hu c).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

end MomentMatching.Proof.Mass
end

section
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof.Gauss
abbrev E (ι : Type) := EuclideanSpace ℝ ι

noncomputable abbrev N {ι : Type} [Fintype ι] [DecidableEq ι] (μ : E ι) (S : Matrix ι ι ℝ) :
    Measure (E ι) := multivariateGaussian μ S

noncomputable def mv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) : E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

@[simp] lemma mv_ofLp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : E ι) : (mv M x).ofLp = M *ᵥ x.ofLp := rfl

end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix Real
namespace MomentMatching.Proof.Gauss
noncomputable def rho (s x : ℝ) : ℝ := rexp (-x ^ 2 / (2 * s ^ 2))
noncomputable def theta (s u : ℝ) : ℝ := ∑' j : ℤ, rho s ((j : ℝ) - u)

noncomputable def delta (s : ℝ) : ℝ :=
  2 * ∑' j : ℕ, rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2)
lemma rho_pos (s x : ℝ) : 0 < rho s x := Real.exp_pos _

lemma summable_delta {s : ℝ} (hs : 0 < s) :
    Summable fun j : ℕ => rexp (-2 * π ^ 2 * s ^ 2 * ((j : ℝ) + 1) ^ 2) := by
  have hc : -2 * π ^ 2 * s ^ 2 < 0 := by
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  refine Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => ((j : ℝ) + 1) ^ 2) fun i => ?_
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

theorem delta_antitone {a s : ℝ} (ha : 0 < a) (has : a ≤ s) : delta s ≤ delta a := by
  unfold delta
  have hs : 0 < s := lt_of_lt_of_le ha has
  have := (summable_delta hs).tsum_le_tsum (fun j => ?_) (summable_delta ha)
  · linarith
  · apply Real.exp_le_exp.mpr
    have h1 : a ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * π ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]

lemma delta_le_geom {s : ℝ} (hs : 0 < s) :
    delta s ≤ 2 * (rexp (-2 * π ^ 2 * s ^ 2) * (1 - rexp (-2 * π ^ 2 * s ^ 2))⁻¹) := by
  set c := -2 * π ^ 2 * s ^ 2 with hc
  have hc0 : c < 0 := by
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  have hr1 : rexp c < 1 := by simpa using Real.exp_lt_exp.mpr hc0
  have hr0 : 0 ≤ rexp c := (Real.exp_pos _).le
  have hg : HasSum (fun j : ℕ => rexp c * rexp c ^ j) (rexp c * (1 - rexp c)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  unfold delta
  have := (summable_delta hs).tsum_le_tsum (fun j => ?_) hg.summable
  · rw [hg.tsum_eq] at this; linarith
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have h3 : c * ((j : ℝ) + 1) ^ 2 ≤ c * ((j : ℝ) + 1) := by nlinarith
    rw [← hc]; linarith

lemma delta_le_rpow {s k : ℝ} (hs : 0 < s) (h8 : 8 ≤ 2 * π ^ 2 * s ^ 2)
    (hk : (k + 1) * Real.log 2 + 1 / 1000 ≤ 2 * π ^ 2 * s ^ 2) : delta s ≤ (2 : ℝ) ^ (-k) := by
  have h := delta_le_geom hs
  set c := 2 * π ^ 2 * s ^ 2 with hc
  have e : -2 * π ^ 2 * s ^ 2 = -c := by rw [hc]; ring
  rw [e] at h
  have hr : rexp (-c) ≤ 1 / 2000 := by
    have h1 : rexp (-c) ≤ rexp (-8) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2000 : ℝ) ≤ rexp 8 := by
      have := Real.exp_one_gt_d9
      have h3 : rexp 8 = rexp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (2000 : ℝ) ≤ 2.7 ^ 8 := by norm_num
        _ ≤ rexp 1 ^ 8 := by gcongr; linarith
    have h4 : rexp (-8) ≤ 1 / 2000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
    linarith
  have hr0 : 0 < rexp (-c) := Real.exp_pos _
  have hinv : (1 - rexp (-c))⁻¹ ≤ rexp (1 / 1000) := by
    have h1 : (1 : ℝ) / 1000 + 1 ≤ rexp (1 / 1000) := Real.add_one_le_exp _
    have h2 : (1 - rexp (-c))⁻¹ ≤ (1 - 1 / 2000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h3 : (1 - 1 / 2000 : ℝ)⁻¹ ≤ 1 / 1000 + 1 := by norm_num
    linarith
  have h2 : (2 : ℝ) = rexp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  calc delta s ≤ 2 * (rexp (-c) * rexp (1 / 1000)) := by
        refine h.trans ?_; gcongr
    _ = rexp (Real.log 2 + (-c + 1 / 1000)) := by
        rw [Real.exp_add, Real.exp_add, ← h2]
    _ ≤ rexp (Real.log 2 * (-k)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2 : ℝ) ^ (-k) := by rw [Real.rpow_def_of_pos (by norm_num)]

lemma pi_sq_gt : (9.8696 : ℝ) < π ^ 2 := by
  have := Real.pi_gt_d6
  nlinarith

theorem delta_two_le : delta 2 ≤ (2 : ℝ) ^ (-(112.9 : ℝ)) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  apply delta_le_rpow (by norm_num) <;> nlinarith

lemma summable_rho {s : ℝ} (hs : 0 < s) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  have hc : -(1 / (4 * s ^ 2)) < 0 := by
    have : 0 < 1 / (4 * s ^ 2) := by positivity
    linarith
  have key : ∀ x : ℝ, rho s (x - u) ≤ rexp (u ^ 2 / (2 * s ^ 2)) * rexp (-(1 / (4 * s ^ 2)) * x ^ 2) := by
    intro x
    unfold rho
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 : 0 < 4 * s ^ 2 := by positivity
    have : -(x - u) ^ 2 / (2 * s ^ 2) - (u ^ 2 / (2 * s ^ 2) + -(1 / (4 * s ^ 2)) * x ^ 2)
        = -((x - 2 * u) ^ 2) / (4 * s ^ 2) := by field_simp; ring
    have h5 : -((x - 2 * u) ^ 2) / (4 * s ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 2 * u)]) h4.le
    linarith
  have hN : Summable fun n : ℕ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) :=
    Real.summable_exp_nat_mul_of_ge hc (f := fun j : ℕ => (j : ℝ) ^ 2) fun i => by
      have : i ≤ i ^ 2 := Nat.le_self_pow (by norm_num) i
      exact_mod_cast this
  have hZ : Summable fun n : ℤ => rexp (-(1 / (4 * s ^ 2)) * (n : ℝ) ^ 2) := by
    apply Summable.of_nat_of_neg
    · simpa using hN
    · simpa using hN
  exact Summable.of_nonneg_of_le (fun j => (rho_pos _ _).le) (fun j => key j) (hZ.mul_left _)

lemma theta_pos {s : ℝ} (hs : 0 < s) (u : ℝ) : 0 < theta s u :=
  (summable_rho hs u).tsum_pos (fun j => (rho_pos _ _).le) 0 (rho_pos _ _)

end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def intE (v : ι → ℤ) : E ι := WithLp.toLp 2 fun i => (v i : ℝ)
noncomputable def phi1 (s x : ℝ) : ℝ := rho s x / (s * √(2 * π))
noncomputable def phi (s : ι → ℝ) (x : ι → ℝ) : ℝ := ∏ i, phi1 (s i) (x i)

lemma phi1_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < phi1 s x :=
  div_pos (rho_pos _ _) (by positivity)

lemma phi_pos {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) : 0 < phi s x :=
  Finset.prod_pos fun i _ => phi1_pos (hs i) _

lemma continuous_phi1 (s : ℝ) : Continuous (phi1 s) := by
  unfold phi1 rho; fun_prop

lemma continuous_phi (s : ι → ℝ) : Continuous (phi s) := by
  unfold phi
  exact continuous_finsetProd _ fun i _ => (continuous_phi1 _).comp (continuous_apply i)

lemma phi1_le {s : ℝ} (hs : 0 < s) (x : ℝ) : phi1 s x ≤ 1 / (s * √(2 * π)) := by
  unfold phi1 rho
  gcongr
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)

lemma phi_le {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) :
    phi s x ≤ ∏ i, 1 / (s i * √(2 * π)) :=
  Finset.prod_le_prod₀ (fun i _ => (phi1_pos (hs i) _).le) fun i _ => phi1_le (hs i) _
noncomputable def sq0 (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

lemma sq0_ne {s : ℝ} (hs : 0 < s) : sq0 s ≠ 0 := by
  intro h
  have : ((sq0 s : ℝ≥0) : ℝ) = 0 := by rw [h]; rfl
  have h2 : s ^ 2 = 0 := this
  exact (pow_pos hs 2).ne' h2

lemma gaussianPDFReal_eq_phi1 {s : ℝ} (hs : 0 < s) (μ x : ℝ) :
    gaussianPDFReal μ (sq0 s) x = phi1 s (x - μ) := by
  unfold gaussianPDFReal phi1 rho
  have : ((sq0 s : ℝ≥0) : ℝ) = s ^ 2 := rfl
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  field_simp

lemma pi_withDensity_ofReal {X : Type} [MeasurableSpace X] (ν : ι → Measure X)
    [∀ i, SigmaFinite (ν i)] (f : ι → X → ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hf : ∀ i, Integrable (f i) (ν i)) :
    (Measure.pi fun i => (ν i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi ν).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := f) fun i => (hf i).restrict)
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hf0 i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      fun i _ => integral_nonneg fun x => hf0 i x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (ht i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict
    (Filter.Eventually.of_forall fun x => hf0 i x)]

noncomputable def Gd (μ s : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (μ i) (sq0 (s i))
instance (μ s : ι → ℝ) : IsProbabilityMeasure (Gd μ s) := by unfold Gd; infer_instance

lemma Gd_eq_withDensity (μ : ι → ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Gd μ s = volume.withDensity fun x => ENNReal.ofReal (phi s (x - μ)) := by
  unfold Gd
  have h : ∀ i, gaussianReal (μ i) (sq0 (s i)) =
      volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal (μ i) (sq0 (s i)) x) :=
    fun i => gaussianReal_of_var_ne_zero _ (sq0_ne (hs i))
  simp_rw [h]
  rw [pi_withDensity_ofReal (fun _ => volume) (fun i x => gaussianPDFReal (μ i) (sq0 (s i)) x)
    (fun i x => gaussianPDFReal_nonneg _ _ _) fun i => integrable_gaussianPDFReal _ _]
  simp_rw [gaussianPDFReal_eq_phi1 (hs _)]
  rfl

lemma posSemidef_diag_sq (s : ι → ℝ) : (diagonal fun i => s i ^ 2).PosSemidef :=
  PosSemidef.diagonal fun i => sq_nonneg (s i)

theorem N_diag_eq_map (μ : E ι) (s : ι → ℝ) :
    N μ (diagonal fun i => s i ^ 2) = (Gd μ.ofLp s).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun (E := E ι)
  ext t
  rw [charFun_multivariateGaussian (posSemidef_diag_sq s)]
  unfold Gd
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have h : ∀ i, ((sq0 (s i) : ℝ≥0) : ℝ) = s i ^ 2 := fun i => rfl
  simp only [h, PiLp.inner_apply, dotProduct, mulVec_diagonal, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_div, RCLike.inner_apply, conj_trivial]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem N_diag_eq_withDensity (μ : E ι) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    N μ (diagonal fun i => s i ^ 2) =
      volume.withDensity fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) := by
  rw [N_diag_eq_map, Gd_eq_withDensity _ hs]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi s (x - μ).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  have hm' : Measurable fun x : ι → ℝ => ENNReal.ofReal (phi s (x - μ.ofLp)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hm' (by fun_prop),
    ← (PiLp.volume_preserving_toLp ι).lintegral_comp (hm.mul hg)]
  rfl

end MomentMatching.Proof.Gauss
end

section
open Finset
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Means
section

theorem tsum_pi_prod {α : Type*} (ι : Type*) [Fintype ι] (w : ι → α → ℝ≥0∞) :
    ∑' f : ι → α, ∏ i, w i (f i) = ∏ i, ∑' a, w i a := by
  revert w
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ w : ι → α → ℝ≥0∞, ∑' f : ι → α, ∏ i, w i (f i) = ∏ i, ∑' a, w i a) ?_ ?_ ?_ ι
  · intro ι κ _ e ih w
    let _ : Fintype ι := Fintype.ofEquiv κ e.symm
    rw [← (e.arrowCongr (Equiv.refl α)).tsum_eq, ← e.prod_comp, ← ih fun i => w (e i)]
    refine tsum_congr fun f => ?_
    rw [← e.prod_comp]
    simp
  · intro w; simp
  · intro ι _ ih w
    rw [← (Equiv.piOptionEquivProd (β := fun _ => α)).symm.tsum_eq, ENNReal.tsum_prod',
      Fintype.prod_option, ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    rw [Fintype.prod_option]
    rfl

noncomputable def indep {ι α : Type*} [Fintype ι] (p : ι → PMF α) : PMF (ι → α) :=
  ⟨fun f => ∏ i, p i (f i), ENNReal.summable.hasSum_iff.2 (by rw [tsum_pi_prod]; simp)⟩

theorem indep_apply {ι α : Type*} [Fintype ι] (p : ι → PMF α) (f : ι → α) :
    indep p f = ∏ i, p i (f i) := rfl

end
end MomentMatching.Proof.Means
end

section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Gauss
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma N_conv (μ : E ι) {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    N μ S ∗ N 0 T = N μ (S + T) := by
  apply Measure.ext_of_charFun (E := E ι)
  ext t
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, add_mulVec, dotProduct_add]
  push_cast; ring

lemma conv_withDensity_volume (ν : Measure (E ι)) [SFinite ν] {φ : E ι → ℝ≥0∞}
    (hφ : Measurable φ) :
    ν ∗ volume.withDensity φ = volume.withDensity fun x => ∫⁻ u, φ (x - u) ∂ν := by
  have hm2 : Measurable fun p : E ι × E ι => φ (p.1 - p.2) := hφ.comp measurable_sub
  have hc : Measurable fun x : E ι => ∫⁻ u, φ (x - u) ∂ν := hm2.lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_conv hg, lintegral_withDensity_eq_lintegral_mul _ hc hg]
  have h1 : ∀ u : E ι, ∫⁻ y, g (u + y) ∂(volume.withDensity φ) = ∫⁻ x, φ (x - u) * g x := by
    intro u
    rw [lintegral_withDensity_eq_lintegral_mul _ hφ (by fun_prop),
      ← lintegral_add_left_eq_self (fun x => φ (x - u) * g x) u]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply, add_sub_cancel_left]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  rfl

end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
namespace MomentMatching.Proof.Gauss
attribute [local irreducible] mv

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

@[simp] lemma mv_one (x : E ι) : mv (1 : Matrix ι ι ℝ) x = x := by
  ext i; simp

@[simp] lemma mv_zero (x : E ι) : mv (0 : Matrix α ι ℝ) x = 0 := by
  ext i; simp

end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof.Gauss
variable {ι : Type}
section
variable [Fintype ι] [DecidableEq ι]
open scoped MatrixOrder

theorem N_eq_map (μ : E ι) (S : Matrix ι ι ℝ) :
    N μ S = (stdGaussian (E ι)).map (fun x => μ + mv (CFC.sqrt S) x) := rfl

end
end MomentMatching.Proof.Gauss
end

section
open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace ENNReal
namespace MomentMatching.Proof.Gauss.Real
set_option linter.unusedSectionVars false
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[simp] lemma mv_one (x : E ι) : mv (1 : Matrix ι ι ℝ) x = x := by
  ext i; simp

end
end MomentMatching.Proof.Gauss.Real
end
