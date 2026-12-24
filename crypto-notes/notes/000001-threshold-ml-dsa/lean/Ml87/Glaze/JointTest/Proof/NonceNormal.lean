import Ml87.Glaze.JointTest.Statement.Nonce
import Glaze.Proof.Tilt
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintThetaN
-- A copy of `JointTest.Proof.NonceNormal`, cut to what is used here, with no constant changed.
/-! # Normal densities: mixtures over a standard normal vector, and the padded score given the nonce -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory ProbabilityTheory Real Matrix Glaze Glaze.Proof
open Common hiding Vec
open Common.Lattice (form)
open Rime.Lemmas.GaussianHints (pdfM rhoM N_eq_pdf)
open scoped ENNReal RealInnerProductSpace
variable {d n m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}

theorem normal_eq (S : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : normal S x = pdfM S x := by
  have e : √((2 * π) ^ d) = √(2 * π) ^ d := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, mul_self_sqrt (by positivity)]
  rw [normal, pdfM, rhoM, Fintype.card_fin, sqrt_mul (by positivity), e]; rfl

theorem scale_pos (hS : S.PosDef) : 0 < √((2 * π) ^ d * S.det) := sqrt_pos.2 (mul_pos (by positivity) hS.det_pos)
theorem normal_pos (hS : S.PosDef) (x : Fin d → ℝ) : 0 < normal S x := div_pos (exp_pos _) (scale_pos hS)
theorem normal_nonneg (S : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : 0 ≤ normal S x :=
  div_nonneg (exp_pos _).le (sqrt_nonneg _)
theorem continuous_form (S : Matrix (Fin d) (Fin d) ℝ) : Continuous (form S) := by
  unfold form dotProduct mulVec dotProduct; fun_prop
theorem continuous_normal (S : Matrix (Fin d) (Fin d) ℝ) : Continuous (normal S) :=
  (continuous_exp.comp ((continuous_form _).neg.div_const 2)).div_const _

theorem lintegral_normal (hS : S.PosDef) (u : Vec d) : ∫⁻ x : Vec d, .ofReal (normal S (x - u).ofLp) = 1 := by
  have h := congrArg (fun μ : Measure (Vec d) => μ Set.univ) (N_eq_pdf u hS)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  simp only [normal_eq]; exact h.symm

/-- A standard normal vector, weighted by an exponential, is shifted. -/
theorem shift_std (a : Vec n) {F : Vec n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, .ofReal (exp (-⟪g, a⟫ - ‖a‖ ^ 2 / 2)) * F g ∂stdGaussian (Vec n) = ∫⁻ g, F (g - a) ∂stdGaussian (Vec n) := by
  rw [← lintegral_map hF (by fun_prop), ← std_tilt, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]; rfl

theorem symm_of (hS : S.PosDef) : Sᵀ = S := by simpa using hS.isHermitian.eq

theorem form_sub (hS : S.PosDef) (w v : Fin d → ℝ) :
    form S⁻¹ (S *ᵥ w - v) = w ⬝ᵥ S *ᵥ w - 2 * (w ⬝ᵥ v) + form S⁻¹ v := by
  have u : IsUnit S.det := hS.det_pos.ne'.isUnit
  have a : S⁻¹ *ᵥ S *ᵥ w = w := by rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
  have b : (S *ᵥ w) ⬝ᵥ S⁻¹ *ᵥ v = w ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, symm_of hS, a]
  simp only [form, mulVec_sub, sub_dotProduct, dotProduct_sub, a, b, dotProduct_comm (S *ᵥ w) w, dotProduct_comm v w]
  ring

theorem posDef_add (hS : S.PosDef) (L : Matrix (Fin d) (Fin n) ℝ) : (S + L * Lᵀ).PosDef :=
  hS.add_posSemidef (by simpa using posSemidef_self_mul_conjTranspose L)

theorem measurable_normal_sub (S : Matrix (Fin d) (Fin d) ℝ) (L : Matrix (Fin d) (Fin n) ℝ) :
    Measurable fun p : (Fin d → ℝ) × Vec n => ENNReal.ofReal (normal S (p.1 - L *ᵥ p.2.ofLp)) :=
  ((continuous_normal S).comp (by unfold mulVec dotProduct; fun_prop)).measurable.ennreal_ofReal

/-- The mixture of `φ_S` over the centres `L g` is `φ_(S + L Lᵀ)`, at each point. -/
theorem normal_mix (hS : S.PosDef) (L : Matrix (Fin d) (Fin n) ℝ) (z : Fin d → ℝ) :
    ∫⁻ g, .ofReal (normal S (z - L *ᵥ g.ofLp)) ∂stdGaussian (Vec n) = .ofReal (normal (S + L * Lᵀ) z) := by
  set T := S + L * Lᵀ with hT
  have pT : T.PosDef := posDef_add hS L
  have mF := measurable_normal_sub S L
  set K := ∫⁻ g, .ofReal (normal S (0 - L *ᵥ g.ofLp)) ∂stdGaussian (Vec n)
  have key : ∀ z, ∫⁻ g, .ofReal (normal S (z - L *ᵥ g.ofLp)) ∂stdGaussian (Vec n) = .ofReal (exp (-form T⁻¹ z / 2)) * K := by
    intro z
    set w := T⁻¹ *ᵥ z with hw
    have hz : z = S *ᵥ w + L *ᵥ Lᵀ *ᵥ w := by
      rw [mulVec_mulVec w L, ← add_mulVec, ← hT, hw, mulVec_mulVec, mul_nonsing_inv _ pT.det_pos.ne'.isUnit, one_mulVec]
    set a : Vec n := WithLp.toLp 2 (Lᵀ *ᵥ w)
    have s := shift_std a (F := fun g => .ofReal (normal S (z - L *ᵥ (g + a).ofLp)))
      (mF.comp (f := fun g : Vec n => (z, g + a)) (by fun_prop))
    simp only [sub_add_cancel] at s
    rw [← s, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun g => ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, normal, normal, ← mul_div_assoc,
      ← mul_div_assoc, ← exp_add, ← exp_add]
    congr 3
    have e1 : z - L *ᵥ (g + a).ofLp = S *ᵥ w - L *ᵥ g.ofLp := by
      rw [WithLp.ofLp_add, mulVec_add]; nth_rewrite 1 [hz]; abel
    have e2 : ⟪g, a⟫ = w ⬝ᵥ L *ᵥ g.ofLp := by
      rw [inner_vec, dotProduct_mulVec w, ← mulVec_transpose, dotProduct_comm]
    have e3 : ‖a‖ ^ 2 = w ⬝ᵥ L *ᵥ Lᵀ *ᵥ w := by
      rw [← real_inner_self_eq_norm_sq, inner_vec, dotProduct_mulVec w, ← mulVec_transpose]
    have e4 : form T⁻¹ z = w ⬝ᵥ S *ᵥ w + w ⬝ᵥ L *ᵥ Lᵀ *ᵥ w := by
      rw [form, ← hw, dotProduct_comm, ← dotProduct_add, ← hz]
    have e5 : form S⁻¹ (0 - L *ᵥ g.ofLp) = form S⁻¹ (L *ᵥ g.ofLp) := by simp [form, mulVec_neg]
    rw [e1, e2, e3, e4, e5, form_sub hS]; ring
  have mE : Measurable fun x : Vec d => ENNReal.ofReal (exp (-form T⁻¹ x.ofLp / 2)) :=
    (continuous_exp.comp (((continuous_form _).comp (by fun_prop)).neg.div_const 2)).measurable.ennreal_ofReal
  have one : (∫⁻ x : Vec d, .ofReal (exp (-form T⁻¹ x.ofLp / 2))) * K = 1 := by
    rw [← lintegral_mul_const _ mE]
    simp only [← key]
    rw [lintegral_lintegral_swap (f := fun (x : Vec d) (g : Vec n) => ENNReal.ofReal (normal S (x.ofLp - L *ᵥ g.ofLp)))
      (mF.comp (f := fun p : Vec d × Vec n => (p.1.ofLp, p.2)) (by fun_prop)).aemeasurable]
    have : ∀ g : Vec n, ∫⁻ x : Vec d, .ofReal (normal S (x.ofLp - L *ᵥ g.ofLp)) = 1 := fun g =>
      lintegral_normal hS (WithLp.toLp 2 (L *ᵥ g.ofLp))
    simp [this]
  have c := scale_pos pT
  have split : ∀ x, ENNReal.ofReal (normal T x) = .ofReal (exp (-form T⁻¹ x / 2)) * .ofReal (√((2 * π) ^ d * T.det))⁻¹ :=
    fun x => by rw [normal, div_eq_mul_inv, ENNReal.ofReal_mul (exp_pos _).le]
  have one' := lintegral_normal pT 0
  simp only [sub_zero, split] at one'
  rw [lintegral_mul_const _ mE] at one'
  rw [key, split, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans one),
    ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans one')]

/-! ## The padded latent -/
variable (P : Party d m)

/-- `X κ⁻¹` with a zero column for the last coordinate of the latent. -/
def wide : Matrix (Fin d) (Fin (m + 1)) ℝ := Matrix.of fun i => Fin.snoc (α := fun _ => ℝ) (P.lift i) 0

theorem wide_mulVec (g : Vec (m + 1)) : wide P *ᵥ g.ofLp = P.lift *ᵥ (Party.head g).ofLp := by
  funext i
  simp [wide, mulVec, dotProduct, Fin.sum_univ_castSucc, Party.head]
theorem wide_mul : wide P * (wide P)ᵀ = P.lift * P.liftᵀ := by
  ext i j
  simp [wide, mul_apply, Fin.sum_univ_castSucc]
theorem noise_add : noise P + wide P * (wide P)ᵀ = P.cov := by rw [wide_mul, noise, sub_add_cancel]
theorem wide_key (h : P.Ok) : wide P *ᵥ P.key.ofLp = P.shift.ofLp := by
  rw [wide_mulVec, ← P.lift_kc h, toEuclideanLin_vec]
  congr 2
  ext i; simp [Party.head, Party.key]

theorem gap_nonneg (h : P.Ok) : 0 ≤ P.gap := by
  have a := h.2.2.2.dotProduct_mulVec_nonneg P.sv.ofLp
  rw [star_trivial, ← toEuclideanLin_vec, ← inner_vec, P.inner_noiseCov, P.cov_sv h, real_inner_self_eq_norm_sq,
    real_inner_comm, ← P.shiftSq_eq] at a
  have b : P.shiftSq ≤ ‖P.kc‖ * ‖P.liftT P.sv‖ := by
    rw [P.shiftSq_eq, ← P.inner_kc_liftT h]; exact real_inner_le_norm _ _
  have c := h.2.2.1
  have := norm_nonneg P.kc; have := norm_nonneg (P.liftT P.sv)
  rw [Party.gap]
  nlinarith [sq_nonneg (‖P.kc‖ - ‖P.liftT P.sv‖)]

theorem normal_shift (h : P.Ok) (y : Fin d → ℝ) (t : ℝ) : normal P.cov (y + t • P.shift.ofLp) =
    normal P.cov y * exp (t * P.trueScore (WithLp.toLp 2 y) + (t - t ^ 2) * P.shiftSq / 2) := by
  have s : ∀ u v : Fin d → ℝ, u ⬝ᵥ P.cov⁻¹ *ᵥ v = v ⬝ᵥ P.cov⁻¹ *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, symm_of h.1, dotProduct_comm]
  rw [normal, normal, div_mul_eq_mul_div, ← exp_add]
  congr 2
  simp only [form, Party.trueScore, Party.shiftSq, inner_vec, toEuclideanLin_vec, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, s P.shift.ofLp y]
  ring

theorem measurable_density (y : Fin d → ℝ) :
    Measurable fun g : Vec (m + 1) => ENNReal.ofReal (normal (noise P) (y - wide P *ᵥ g.ofLp)) :=
  (measurable_normal_sub _ _).comp (f := fun g : Vec (m + 1) => (y, g)) (by fun_prop)

/-- The moments of the padded score at a fixed nonce. -/
theorem lintegral_exp_padded (h : P.Ok) (hn : (noise P).PosDef) (y : Fin d → ℝ) (t : ℝ) :
    ∫⁻ g, .ofReal (normal (noise P) (y - wide P *ᵥ g.ofLp)) * .ofReal (exp (t * P.padded g)) ∂stdGaussian (Vec (m + 1)) =
      .ofReal (exp ((t ^ 2 - t) * P.len ^ 2 / 2) * normal P.cov (y + t • P.shift.ofLp)) := by
  have s := shift_std (t • P.key) (measurable_density P y)
  have e : ∀ g : Vec (m + 1), y - wide P *ᵥ (g - t • P.key).ofLp = y + t • P.shift.ofLp - wide P *ᵥ g.ofLp := fun g => by
    rw [WithLp.ofLp_sub, WithLp.ofLp_smul, mulVec_sub, mulVec_smul, wide_key P h]; abel
  simp only [e] at s
  rw [normal_mix hn, noise_add] at s
  rw [ENNReal.ofReal_mul (exp_pos _).le, ← s, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun g => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, mul_comm, norm_smul, mul_pow, P.norm_key_sq h,
    Real.norm_eq_abs, sq_abs, inner_smul_right, Party.padded, real_inner_comm]
  congr 3; ring

/-- The padded score at a fixed nonce is normal around the true log-ratio. -/
theorem lintegral_padded (h : P.Ok) (hn : (noise P).PosDef) (y : Fin d → ℝ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, .ofReal (normal (noise P) (y - wide P *ᵥ g.ofLp)) * ψ (P.padded g) ∂stdGaussian (Vec (m + 1)) =
      .ofReal (normal P.cov y) *
        ∫⁻ s, ψ (P.trueScore (WithLp.toLp 2 y) + s) ∂gaussianReal (-P.gap / 2) P.gap.toNNReal := by
  have mp : Measurable P.padded := by unfold Party.padded; fun_prop
  set c := normal P.cov y
  have c0 : 0 < c := normal_pos h.1 y
  set θ := P.trueScore (WithLp.toLp 2 y)
  set μ := ((ENNReal.ofReal c)⁻¹ • (stdGaussian (Vec (m + 1))).withDensity fun g =>
    .ofReal (normal (noise P) (y - wide P *ᵥ g.ofLp))).map P.padded with hμ
  have lin : ∀ {F : ℝ → ℝ≥0∞}, Measurable F → ∫⁻ x, F x ∂μ = (ENNReal.ofReal c)⁻¹ *
      ∫⁻ g, .ofReal (normal (noise P) (y - wide P *ᵥ g.ofLp)) * F (P.padded g) ∂stdGaussian (Vec (m + 1)) := fun {F} hF => by
    rw [hμ, lintegral_map hF mp, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
      (measurable_density P y) (g := fun g => F (P.padded g)) (hF.comp mp)]; rfl
  have mom : ∀ t, ∫⁻ x, .ofReal (exp (t * x)) ∂μ = .ofReal (exp ((θ + -P.gap / 2) * t + P.gap * t ^ 2 / 2)) := fun t => by
    rw [lin (by fun_prop), lintegral_exp_padded P h hn, normal_shift P h, mul_left_comm, ENNReal.ofReal_mul c0.le,
      ← mul_assoc, ENNReal.inv_mul_cancel (by simpa using c0) ENNReal.ofReal_ne_top, one_mul, ← exp_add, Party.gap]
    congr 2; ring
  haveI : IsProbabilityMeasure μ := ⟨by simpa using mom 0⟩
  have eq : gaussianReal (θ + -P.gap / 2) P.gap.toNNReal = μ := by
    have g : mgf id (gaussianReal (θ + -P.gap / 2) P.gap.toNNReal) = mgf id μ := by
      rw [mgf_id_gaussianReal]
      funext t
      rw [mgf, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) (by fun_prop)]
      simp only [id, mom, ENNReal.toReal_ofReal (exp_pos _).le, Real.coe_toNNReal _ (gap_nonneg P h)]
    exact Measure.ext_of_complexMGF_id_eq (funext fun z => eqOn_complexMGF_of_mgf g (by simp))
  rw [← lintegral_map hψ (measurable_const_add θ), gaussianReal_map_const_add, add_comm (-P.gap / 2), eq, lin hψ,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simpa using c0) ENNReal.ofReal_ne_top, one_mul]

end JointTest.Proof
