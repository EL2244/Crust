import Glaze.Proof.LatentAlgebra

/-! # Glaze, lemma 2: covariances of a standard latent and an independent normal noise -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace Matrix

/-- The sources of an honest party's randomness: a standard normal latent and an independent normal noise. -/
structure Sources {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] (pr : Measure Ω) (g : Ω → Vec (m + 1)) (n : Ω → Vec d)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Prop where
  mg : Measurable g
  mn : Measurable n
  ind : IndepFun g n pr
  lg : pr.map g = stdGaussian (Vec (m + 1))
  ln : pr.map n = multivariateGaussian 0 Q
  hQ : Q.PosSemidef

namespace Sources
variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {pr : Measure Ω} [IsProbabilityMeasure pr]
  {g : Ω → Vec (m + 1)} {n : Ω → Vec d} {Q : Matrix (Fin d) (Fin d) ℝ} (h : Sources pr g n Q)
include h

lemma gauss_g : HasGaussianLaw g pr := ⟨h.mg.aemeasurable, by rw [h.lg]; infer_instance⟩
lemma gauss_n : HasGaussianLaw n pr := ⟨h.mn.aemeasurable, by rw [h.ln]; infer_instance⟩
lemma gauss_joint : HasGaussianLaw (fun ω => (g ω, n ω)) pr :=
  IndepFun.hasGaussianLaw h.gauss_g h.gauss_n h.ind

lemma memLp_g (a : Vec (m + 1)) : MemLp (fun ω => ⟪a, g ω⟫) 2 pr :=
  (h.gauss_g.map (innerSL ℝ a)).memLp_two

lemma memLp_n (x : Vec d) : MemLp (fun ω => ⟪x, n ω⟫) 2 pr :=
  (h.gauss_n.map (innerSL ℝ x)).memLp_two

lemma cov_gg (a b : Vec (m + 1)) : cov[fun ω => ⟪a, g ω⟫, fun ω => ⟪b, g ω⟫; pr] = ⟪a, b⟫ := by
  have e := covariance_map (μ := pr) (X := fun y : Vec (m + 1) => ⟪a, y⟫) (Y := fun y => ⟪b, y⟫)
    (by fun_prop) (by fun_prop) h.mg.aemeasurable
  rw [h.lg] at e
  rw [show (fun ω => ⟪a, g ω⟫) = (fun y : Vec (m + 1) => ⟪a, y⟫) ∘ g from rfl,
    show (fun ω => ⟪b, g ω⟫) = (fun y : Vec (m + 1) => ⟪b, y⟫) ∘ g from rfl, ← e,
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  rfl

lemma cov_nn (x z : Vec d) :
    cov[fun ω => ⟪x, n ω⟫, fun ω => ⟪z, n ω⟫; pr] = ⟪x, Matrix.toEuclideanLin Q z⟫ := by
  have e := covariance_map (μ := pr) (X := fun y : Vec d => ⟪x, y⟫) (Y := fun y => ⟪z, y⟫)
    (by fun_prop) (by fun_prop) h.mn.aemeasurable
  rw [h.ln] at e
  rw [show (fun ω => ⟪x, n ω⟫) = (fun y : Vec d => ⟪x, y⟫) ∘ n from rfl,
    show (fun ω => ⟪z, n ω⟫) = (fun y : Vec d => ⟪z, y⟫) ∘ n from rfl, ← e,
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian h.hQ,
    inner_vec, toEuclideanLin_vec]

lemma cov_gn (a : Vec (m + 1)) (x : Vec d) : cov[fun ω => ⟪a, g ω⟫, fun ω => ⟪x, n ω⟫; pr] = 0 := by
  have hi : IndepFun (fun ω => ⟪a, g ω⟫) (fun ω => ⟪x, n ω⟫) pr :=
    h.ind.comp (by fun_prop : Measurable fun y : Vec (m + 1) => ⟪a, y⟫) (by fun_prop : Measurable fun y : Vec d => ⟪x, y⟫)
  exact hi.covariance_eq_zero (h.memLp_g a) (h.memLp_n x)

lemma mean_g (a : Vec (m + 1)) : ∫ ω, ⟪a, g ω⟫ ∂pr = 0 := by
  rw [← integral_map (f := fun y : Vec (m + 1) => ⟪a, y⟫) h.mg.aemeasurable (by fun_prop), h.lg]
  have e : ∫ y, ⟪a, y⟫ ∂stdGaussian (Vec (m + 1)) = ⟪a, ∫ y, y ∂stdGaussian (Vec (m + 1))⟫ :=
    integral_inner IsGaussian.integrable_id a
  rw [e, integral_id_stdGaussian, inner_zero_right]

lemma mean_n (x : Vec d) : ∫ ω, ⟪x, n ω⟫ ∂pr = 0 := by
  rw [← integral_map (f := fun y : Vec d => ⟪x, y⟫) h.mn.aemeasurable (by fun_prop), h.ln]
  have e : ∫ y, ⟪x, y⟫ ∂multivariateGaussian 0 Q = ⟪x, ∫ y, y ∂multivariateGaussian (0 : Vec d) Q⟫ :=
    integral_inner IsGaussian.integrable_id x
  rw [e, integral_id_multivariateGaussian, inner_zero_right]

/-- The covariance of two linear forms of the latent and the noise. -/
lemma cov_forms (a a' : Vec (m + 1)) (x x' : Vec d) :
    cov[fun ω => ⟪a, g ω⟫ + ⟪x, n ω⟫, fun ω => ⟪a', g ω⟫ + ⟪x', n ω⟫; pr] =
      ⟪a, a'⟫ + ⟪x, Matrix.toEuclideanLin Q x'⟫ := by
  have e1 : (fun ω => ⟪a, g ω⟫ + ⟪x, n ω⟫) = (fun ω => ⟪a, g ω⟫) + (fun ω => ⟪x, n ω⟫) := rfl
  have e2 : (fun ω => ⟪a', g ω⟫ + ⟪x', n ω⟫) = (fun ω => ⟪a', g ω⟫) + (fun ω => ⟪x', n ω⟫) := rfl
  rw [e1, e2, covariance_add_left (h.memLp_g a) (h.memLp_n x) ((h.memLp_g a').add (h.memLp_n x')),
    covariance_add_right (h.memLp_g a) (h.memLp_g a') (h.memLp_n x'),
    covariance_add_right (h.memLp_n x) (h.memLp_g a') (h.memLp_n x'),
    h.cov_gg, h.cov_nn, h.cov_gn, covariance_comm, h.cov_gn]
  ring

lemma mean_forms (a : Vec (m + 1)) (x : Vec d) : ∫ ω, (⟪a, g ω⟫ + ⟪x, n ω⟫) ∂pr = 0 := by
  rw [integral_add ((h.memLp_g a).integrable one_le_two) ((h.memLp_n x).integrable one_le_two), h.mean_g, h.mean_n,
    add_zero]

end Sources

namespace Party
variable {d m : ℕ} (P : Party d m)

/-- `Lᵀ x` for `L = X κ⁻¹`. -/
def liftT (x : Vec d) : Vec m := Matrix.toEuclideanLin P.liftᵀ x

/-- `s = Σ⁻¹ (c x)`. -/
def sv : Vec d := Matrix.toEuclideanLin P.cov⁻¹ P.shift

lemma inner_nonce (x : Vec d) (g : Vec (m + 1)) (n : Vec d) :
    ⟪x, P.nonce g n⟫ = ⟪ext (P.liftT x), g⟫ + ⟪x, n⟫ := by
  rw [nonce, inner_add_right, inner_toEuclideanLin, inner_ext]; rfl

lemma padded_eq (g : Vec (m + 1)) (n : Vec d) :
    P.padded g = (⟪-P.key, g⟫ + ⟪(0 : Vec d), n⟫) + -P.len ^ 2 / 2 := by
  rw [padded, inner_neg_left, inner_zero_left]; ring

lemma diff_eq (g : Vec (m + 1)) (n : Vec d) :
    P.padded g - P.trueScore (P.nonce g n) =
      (⟪ext (P.liftT P.sv) - P.key, g⟫ + ⟪P.sv, n⟫) + (P.shiftSq / 2 - P.len ^ 2 / 2) := by
  have h1 : ⟪P.nonce g n, Matrix.toEuclideanLin P.cov⁻¹ P.shift⟫ = ⟪ext (P.liftT P.sv), g⟫ + ⟪P.sv, n⟫ := by
    rw [real_inner_comm]; exact P.inner_nonce _ g n
  rw [padded, trueScore, h1, inner_sub_left]; ring

lemma cov_symm (h : P.Ok) (u v : Vec d) :
    ⟪u, Matrix.toEuclideanLin P.cov v⟫ = ⟪Matrix.toEuclideanLin P.cov u, v⟫ := by
  rw [inner_toEuclideanLin]
  congr 2
  have := h.1.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [this]

lemma cov_sv (h : P.Ok) : Matrix.toEuclideanLin P.cov P.sv = P.shift := by
  ext i
  simp only [sv, toEuclideanLin_vec, mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1.det_pos.ne'), one_mulVec]

lemma inner_noiseCov (u v : Vec d) :
    ⟪u, Matrix.toEuclideanLin (P.cov - P.lift * P.liftᵀ) v⟫ =
      ⟪u, Matrix.toEuclideanLin P.cov v⟫ - ⟪P.liftT u, P.liftT v⟫ := by
  simp only [inner_vec, toEuclideanLin_vec, liftT, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose]

lemma inner_kc_liftT (h : P.Ok) (z : Vec d) : ⟪P.kc, P.liftT z⟫ = ⟪P.shift, z⟫ := by
  rw [liftT, inner_toEuclideanLin, transpose_transpose, P.lift_kc h]

lemma shiftSq_eq : P.shiftSq = ⟪P.shift, P.sv⟫ := rfl

end Party

/-- A linear form of the latent and the noise, as a continuous linear map of the pair. -/
def formL {d m : ℕ} (a : Vec (m + 1)) (x : Vec d) : Vec (m + 1) × Vec d →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ _ _) + (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The first `m` coordinates, as a continuous linear map. -/
def headL (m : ℕ) : Vec (m + 1) →L[ℝ] Vec m :=
  LinearMap.toContinuousLinearMap
    { toFun := Party.head
      map_add' := fun _ _ => by ext i; simp [Party.head]
      map_smul' := fun _ _ => by ext i; simp [Party.head] }

/-- The nonce as a continuous linear map of the pair. -/
def nonceL {d m : ℕ} (P : Party d m) : Vec (m + 1) × Vec d →L[ℝ] Vec d :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P.lift)).comp ((headL m).comp
    (ContinuousLinearMap.fst ℝ _ _)) + ContinuousLinearMap.snd ℝ _ _

lemma formL_apply {d m : ℕ} (a : Vec (m + 1)) (x : Vec d) (p : Vec (m + 1) × Vec d) :
    formL a x p = ⟪a, p.1⟫ + ⟪x, p.2⟫ := rfl

lemma nonceL_apply {d m : ℕ} (P : Party d m) (p : Vec (m + 1) × Vec d) : nonceL P p = P.nonce p.1 p.2 := rfl

namespace Sources
variable {d m : ℕ} {Ω : Type} [MeasurableSpace Ω] {pr : Measure Ω} [IsProbabilityMeasure pr]
  {g : Ω → Vec (m + 1)} {n : Ω → Vec d} {Q : Matrix (Fin d) (Fin d) ℝ} (h : Sources pr g n Q)
include h

lemma gauss_form (a : Vec (m + 1)) (x : Vec d) : HasGaussianLaw (fun ω => ⟪a, g ω⟫ + ⟪x, n ω⟫) pr :=
  h.gauss_joint.map (formL a x)

/-- The law of a form with a constant: normal with the form's variance. -/
lemma map_form (a : Vec (m + 1)) (x : Vec d) (c : ℝ) :
    pr.map (fun ω => (⟪a, g ω⟫ + ⟪x, n ω⟫) + c) =
      gaussianReal c (⟪a, a⟫ + ⟪x, Matrix.toEuclideanLin Q x⟫).toNNReal := by
  have hG := h.gauss_form a x
  have hmeas : Measurable fun ω => ⟪a, g ω⟫ + ⟪x, n ω⟫ := by
    have := h.mg; have := h.mn; fun_prop
  rw [show (fun ω => (⟪a, g ω⟫ + ⟪x, n ω⟫) + c) = (· + c) ∘ fun ω => ⟪a, g ω⟫ + ⟪x, n ω⟫ from rfl,
    ← Measure.map_map (measurable_add_const c) hmeas, hG.map_eq_gaussianReal, gaussianReal_map_add_const,
    h.mean_forms, zero_add, ← covariance_self hmeas.aemeasurable, h.cov_forms]

end Sources

theorem latentLaw : LatentLaw := by
  intro d m P Ω _ pr _ g n hP hg hn hind hlg hln
  have h : Sources pr g n (P.cov - P.lift * P.liftᵀ) := ⟨hg, hn, hind, hlg, hln, hP.2.2.2⟩
  have hnonce : ∀ ω, P.nonce (g ω) (n ω) = nonceL P (g ω, n ω) := fun ω => rfl
  have hGn : HasGaussianLaw (fun ω => P.nonce (g ω) (n ω)) pr := h.gauss_joint.map (nonceL P)
  have hmn : Measurable fun ω => P.nonce (g ω) (n ω) := by
    have : Measurable fun ω => nonceL P (g ω, n ω) := (nonceL P).continuous.measurable.comp (hg.prodMk hn)
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the nonce is `N(0, Σ)`
    have := hGn.isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map hmn.aemeasurable (by fun_prop), integral_id_multivariateGaussian']
      simp only [id]
      refine ext_inner_left ℝ fun x => ?_
      rw [← integral_inner hGn.integrable, inner_zero_right]
      simp_rw [P.inner_nonce]
      exact h.mean_forms _ _
    · ext x z
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hP.1.posSemidef,
        covariance_map (by fun_prop) (by fun_prop) hmn.aemeasurable]
      simp only [Function.comp_def, P.inner_nonce]
      have e : ⟪x, Matrix.toEuclideanLin P.cov z⟫ = WithLp.ofLp x ⬝ᵥ P.cov *ᵥ WithLp.ofLp z := by
        rw [inner_vec, toEuclideanLin_vec]
      rw [h.cov_forms, Party.inner_ext_ext, P.inner_noiseCov, e]
      ring
  · -- the padded score is `N(-B²/2, B²)`
    have e := h.map_form (-P.key) 0 (-P.len ^ 2 / 2)
    simp only [← P.padded_eq] at e
    rw [e, inner_neg_neg, real_inner_self_eq_norm_sq, P.norm_key_sq hP, inner_zero_left, add_zero]
  · -- the difference is independent of the nonce
    have hpair : HasGaussianLaw (fun ω => (⟪Party.ext (P.liftT P.sv) - P.key, g ω⟫ + ⟪P.sv, n ω⟫,
        P.nonce (g ω) (n ω))) pr :=
      h.gauss_joint.map ((formL (Party.ext (P.liftT P.sv) - P.key) P.sv).prod (nonceL P))
    have hind0 : IndepFun (fun ω => ⟪Party.ext (P.liftT P.sv) - P.key, g ω⟫ + ⟪P.sv, n ω⟫)
        (fun ω => P.nonce (g ω) (n ω)) pr := by
      refine hpair.indepFun_of_covariance_inner fun r z => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [covariance_mul_const_left]
      simp only [P.inner_nonce]
      rw [h.cov_forms, inner_sub_left, Party.inner_ext_ext, P.inner_key_ext, P.inner_kc_liftT hP,
        P.inner_noiseCov, P.cov_symm hP, P.cov_sv hP]
      ring
    have e : (fun ω => P.padded (g ω) - P.trueScore (P.nonce (g ω) (n ω))) =
        (· + (P.shiftSq / 2 - P.len ^ 2 / 2)) ∘ fun ω => ⟪Party.ext (P.liftT P.sv) - P.key, g ω⟫ + ⟪P.sv, n ω⟫ := by
      funext ω; exact P.diff_eq _ _
    rw [e]
    exact hind0.comp (measurable_add_const _) measurable_id
  · -- the difference is `N(-D²/2, D²)`
    have e := h.map_form (Party.ext (P.liftT P.sv) - P.key) P.sv (P.shiftSq / 2 - P.len ^ 2 / 2)
    simp only [← P.diff_eq] at e
    rw [e]
    congr 1
    · rw [Party.gap]; ring
    · congr 1
      rw [inner_sub_left, inner_sub_right, inner_sub_right, Party.inner_ext_ext, P.inner_key_ext,
        real_inner_comm P.key (Party.ext (P.liftT P.sv)), P.inner_key_ext, real_inner_self_eq_norm_sq P.key,
        P.norm_key_sq hP,
        P.inner_kc_liftT hP, P.inner_noiseCov, P.cov_symm hP, P.cov_sv hP, Party.gap, P.shiftSq_eq,
        real_inner_comm P.sv P.shift]
      ring

theorem ditherLink : DitherLink := by
  intro d m P D0 Ω _ pr _ g n hP hD0 hkey hg hn hind hlg hln
  have hgap : D0 ^ 2 ≤ P.gap := by unfold Party.gap; linarith
  refine ⟨√P.gap, Real.le_sqrt_of_sq_le hgap, ?_⟩
  rw [(latentLaw d m P Ω pr g n hP hg hn hind hlg hln).2.2.2, dither,
    Real.sq_sqrt ((sq_nonneg D0).trans hgap)]

end Glaze
