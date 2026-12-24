import Whiteout.Hints.Defs
/-! # Linear images of independent Gaussians -/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq α] [DecidableEq β]

omit [DecidableEq ι] in
lemma inner_eq_dot (x y : E ι) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp

lemma inner_mv (M : Matrix κ ι ℝ) (x : E ι) (t : E κ) : ⟪mv M x, t⟫ = ⟪x, mv Mᵀ t⟫ := by
  rw [inner_eq_dot, inner_eq_dot, mv_ofLp, mv_ofLp, dotProduct_comm, dotProduct_mulVec,
    dotProduct_comm, mulVec_transpose]

lemma psd_conj {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (A : Matrix α ι ℝ) :
    (A * S * Aᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same A

lemma quad_mv (S : Matrix ι ι ℝ) (A : Matrix α ι ℝ) (C : Matrix β ι ℝ) (t : α → ℝ) (r : β → ℝ) :
    (Aᵀ *ᵥ t) ⬝ᵥ S *ᵥ (Cᵀ *ᵥ r) = t ⬝ᵥ (A * S * Cᵀ) *ᵥ r := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t A, ← mulVec_transpose]

theorem gauss_pair_map {μ₁ : E ι} {μ₂ : E κ} {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef)
    (A : Matrix α ι ℝ) (B : Matrix α κ ℝ) (C : Matrix β ι ℝ) (D : Matrix β κ ℝ)
    (hx : A * S₁ * Cᵀ + B * S₂ * Dᵀ = 0) :
    ((N μ₁ S₁).prod (N μ₂ S₂)).map
        (fun p => (mv A p.1 + mv B p.2, mv C p.1 + mv D p.2)) =
      (N (mv A μ₁ + mv B μ₂) (A * S₁ * Aᵀ + B * S₂ * Bᵀ)).prod
        (N (mv C μ₁ + mv D μ₂) (C * S₁ * Cᵀ + D * S₂ * Dᵀ)) := by
  have hf : Measurable (fun p : E ι × E κ => (mv A p.1 + mv B p.2, mv C p.1 + mv D p.2)) := by
    fun_prop
  have hP1 := (psd_conj h₁ A).add (psd_conj h₂ B)
  have hP2 := (psd_conj h₁ C).add (psd_conj h₂ D)
  have : IsProbabilityMeasure (((N μ₁ S₁).prod (N μ₂ S₂)).map
      (fun p => (mv A p.1 + mv B p.2, mv C p.1 + mv D p.2))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [← charFun_eq_prod_iff]
  intro t
  have hL : Measurable (toLp 2 : E α × E β → WithLp 2 (E α × E β)) :=
    (MeasurableEquiv.toLp 2 (E α × E β)).measurable
  have hc : Continuous (fun x : WithLp 2 (E α × E β) =>
      Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  rw [Measure.map_map hL hf, charFun_apply,
    integral_map (hL.comp hf).aemeasurable hc.aestronglyMeasurable]
  have key : ∀ p : E ι × E κ,
      Complex.exp ((⟪((toLp 2) ∘ fun p : E ι × E κ =>
          (mv A p.1 + mv B p.2, mv C p.1 + mv D p.2)) p, t⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪p.1, mv Aᵀ (ofLp t).1 + mv Cᵀ (ofLp t).2⟫ : ℝ) * Complex.I) *
      Complex.exp ((⟪p.2, mv Bᵀ (ofLp t).1 + mv Dᵀ (ofLp t).2⟫ : ℝ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [Function.comp, WithLp.prod_inner_apply, inner_add_left, inner_add_right, inner_mv]
    simp
    ring
  simp_rw [key]
  rw [integral_prod_mul (fun x : E ι => Complex.exp
      ((⟪x, mv Aᵀ (ofLp t).1 + mv Cᵀ (ofLp t).2⟫ : ℝ) * Complex.I))
    (fun y : E κ => Complex.exp ((⟪y, mv Bᵀ (ofLp t).1 + mv Dᵀ (ofLp t).2⟫ : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian h₁,
    charFun_multivariateGaussian h₂, charFun_multivariateGaussian hP1,
    charFun_multivariateGaussian hP2, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hx' : C * S₁ * Aᵀ + D * S₂ * Bᵀ = 0 := by
    have := congrArg transpose hx
    have e1 : S₁ᵀ = S₁ := by simpa using h₁.isHermitian.eq
    have e2 : S₂ᵀ = S₂ := by simpa using h₂.isHermitian.eq
    simpa [transpose_add, transpose_mul, e1, e2, Matrix.mul_assoc] using this
  have q1 := congrArg (fun M => (ofLp t).1.ofLp ⬝ᵥ M *ᵥ (ofLp t).2.ofLp) hx
  have q2 := congrArg (fun M => (ofLp t).2.ofLp ⬝ᵥ M *ᵥ (ofLp t).1.ofLp) hx'
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero] at q1 q2
  have m1 : ⟪mv Aᵀ (ofLp t).1 + mv Cᵀ (ofLp t).2, μ₁⟫ + ⟪mv Bᵀ (ofLp t).1 + mv Dᵀ (ofLp t).2, μ₂⟫
      = ⟪(ofLp t).1, mv A μ₁ + mv B μ₂⟫ + ⟪(ofLp t).2, mv C μ₁ + mv D μ₂⟫ := by
    simp only [inner_add_left, inner_add_right, inner_mv, transpose_transpose]
    ring
  have m2 : (mv Aᵀ (ofLp t).1 + mv Cᵀ (ofLp t).2).ofLp ⬝ᵥ
        S₁ *ᵥ (mv Aᵀ (ofLp t).1 + mv Cᵀ (ofLp t).2).ofLp
      + (mv Bᵀ (ofLp t).1 + mv Dᵀ (ofLp t).2).ofLp ⬝ᵥ
        S₂ *ᵥ (mv Bᵀ (ofLp t).1 + mv Dᵀ (ofLp t).2).ofLp
      = (ofLp t).1.ofLp ⬝ᵥ (A * S₁ * Aᵀ + B * S₂ * Bᵀ) *ᵥ (ofLp t).1.ofLp
      + (ofLp t).2.ofLp ⬝ᵥ (C * S₁ * Cᵀ + D * S₂ * Dᵀ) *ᵥ (ofLp t).2.ofLp := by
    simp only [ofLp_add, mv_ofLp, mulVec_add, add_dotProduct, dotProduct_add, add_mulVec, quad_mv]
    linarith
  have m1c := congrArg (fun r : ℝ => (r : ℂ)) m1
  have m2c := congrArg (fun r : ℝ => (r : ℂ)) m2
  simp only [Complex.ofReal_add] at m1c m2c
  linear_combination (Complex.I) * m1c - (1 / 2 : ℂ) * m2c

lemma N_map_add (μ v : E ι) (S : Matrix ι ι ℝ) : (N μ S).map (fun x => v + x) = N (v + μ) S := by
  simp only [N, multivariateGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext1 x; simp [add_assoc]

theorem gauss_sum_map {μ₁ : E ι} {μ₂ : E κ} {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) (A : Matrix α ι ℝ) (B : Matrix α κ ℝ) :
    ((N μ₁ S₁).prod (N μ₂ S₂)).map (fun p => mv A p.1 + mv B p.2) =
      N (mv A μ₁ + mv B μ₂) (A * S₁ * Aᵀ + B * S₂ * Bᵀ) := by
  have h := gauss_pair_map (μ₁ := μ₁) (μ₂ := μ₂) h₁ h₂ A B (0 : Matrix α ι ℝ) (0 : Matrix α κ ℝ)
    (by simp)
  have := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod] at this
  simpa [Function.comp_def] using this

lemma mv_mul (A : Matrix α κ ℝ) (B : Matrix κ ι ℝ) (x : E ι) : mv (A * B) x = mv A (mv B x) := by
  ext i; simp [← mulVec_mulVec]

@[simp] lemma mv_one (x : E ι) : mv (1 : Matrix ι ι ℝ) x = x := by
  ext i; simp

@[simp] lemma mv_zero (x : E ι) : mv (0 : Matrix α ι ℝ) x = 0 := by
  ext i; simp

lemma mv_sub (A B : Matrix α ι ℝ) (x : E ι) : mv (A - B) x = mv A x - mv B x := by
  ext i; simp [sub_mulVec]

lemma mv_neg (A : Matrix α ι ℝ) (x : E ι) : mv (-A) x = - mv A x := by
  ext i; simp [neg_mulVec]

theorem gauss_map {μ : E ι} {S : Matrix ι ι ℝ} (h : S.PosSemidef) (A : Matrix α ι ℝ) :
    (N μ S).map (mv A) = N (mv A μ) (A * S * Aᵀ) := by
  have h0 := gauss_sum_map (μ₁ := μ) (μ₂ := μ) h h A (0 : Matrix α ι ℝ)
  have e : (fun p : E ι × E ι => mv A p.1 + mv (0 : Matrix α ι ℝ) p.2) = (mv A) ∘ Prod.fst := by
    ext1 p; simp
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_fst_prod] at h0
  simpa using h0

end AdaptiveHints.Proof
