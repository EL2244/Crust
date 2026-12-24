import Common.Tools.GaussHintOne
import Common.Tools.GaussMeasure
import Common.HintMlwe.Proof.Mix

/-! # One step of the bridge: a hint's continuous part and the state that is left are independent -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Complex
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

set_option linter.unusedSectionVars false

open Common
namespace Flurry.Bridged
open Common.Gauss

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The product of a matrix with a point. -/
abbrev app (M : Matrix κ ι ℝ) (x : E ι) : E κ := WithLp.toLp 2 (M *ᵥ x.ofLp)

lemma continuous_app (M : Matrix κ ι ℝ) : Continuous (app M) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))

lemma char_app (M : Matrix κ ι ℝ) (μ : E ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (t : E κ) :
    ∫ x, cexp (⟪app M x, t⟫_ℝ * I) ∂N μ S =
      cexp ((t.ofLp ⬝ᵥ M *ᵥ μ.ofLp : ℝ) * I - (t.ofLp ⬝ᵥ (M * S * Mᵀ) *ᵥ t.ofLp : ℝ) / 2) := by
  have h1 : ∀ x : E ι, ⟪app M x, t⟫_ℝ = ⟪x, WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp)⟫_ℝ := fun x => inner_mulVec M x.ofLp t
  simp_rw [h1]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  have a : ⟪(WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp) : E ι), μ⟫_ℝ = t.ofLp ⬝ᵥ M *ᵥ μ.ofLp := by
    rw [real_inner_comm, ← h1, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have b : (Mᵀ *ᵥ t.ofLp) ⬝ᵥ S *ᵥ (Mᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (M * S * Mᵀ) *ᵥ t.ofLp := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t.ofLp M, mulVec_transpose]
  rw [a, b]

lemma psd_conj (M : Matrix κ ι ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa using hS.mul_mul_conjTranspose_same M

/-- A linear map of two independent Gaussian points is Gaussian. -/
theorem map_two (M M' : Matrix κ ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef) :
    ((N μ S).prod (N μ' S')).map (fun p => app M p.1 + app M' p.2) =
      N (app M μ + app M' μ') (M * S * Mᵀ + M' * S' * M'ᵀ) := by
  have hΦ : Continuous fun p : E ι × E ι => app M p.1 + app M' p.2 :=
    ((continuous_app M).comp continuous_fst).add ((continuous_app M').comp continuous_snd)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hΦ.measurable.aemeasurable (by fun_prop)]
  have hsplit : ∀ p : E ι × E ι, cexp (⟪app M p.1 + app M' p.2, t⟫_ℝ * I) =
      cexp (⟪app M p.1, t⟫_ℝ * I) * cexp (⟪app M' p.2, t⟫_ℝ * I) := by
    intro p
    rw [inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [integral_prod_mul (fun y : E ι => cexp (⟪app M y, t⟫_ℝ * I)) (fun x : E ι => cexp (⟪app M' x, t⟫_ℝ * I)),
    char_app M μ hS, char_app M' μ' hS', charFun_multivariateGaussian ((psd_conj M hS).add (psd_conj M' hS')),
    ← Complex.exp_add]
  congr 1
  have a : ⟪t, app M μ + app M' μ'⟫_ℝ = t.ofLp ⬝ᵥ M *ᵥ μ.ofLp + t.ofLp ⬝ᵥ M' *ᵥ μ'.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm, dotProduct_add]
  rw [a, add_mulVec, dotProduct_add]
  push_cast
  ring

lemma lintegral_shift (μ : E ι) (S : Matrix ι ι ℝ) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂N μ S = ∫⁻ u, F (μ + u) ∂N 0 S := by
  rw [lintegral_N _ _ hF, lintegral_N 0 _ (F := fun u => F (μ + u)) (hF.comp (by fun_prop))]
  simp only [zero_add]

/-- The covariance of the draw is positive semidefinite while the precision left is. -/
theorem cov_psd {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hb' : (b - Cᵀ * diagonal v⁻¹ * C).PosSemidef) : (diagonal v - C * b⁻¹ * Cᵀ).PosSemidef := by
  have hD : (diagonal v).PosDef := PosDef.diagonal hv
  have := hb.isUnit.invertible
  have := hD.isUnit.invertible
  have e : (diagonal v)⁻¹ = diagonal v⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hv i).ne'
  have h2 := (PosDef.fromBlocks₂₂ b Cᵀ hD).2 (by simpa [e] using hb')
  simpa using (PosDef.fromBlocks₁₁ Cᵀ (diagonal v) hb).1 h2

def halves (x : E (ι ⊕ ι)) : E ι × E ι :=
  (WithLp.toLp 2 fun i => x (.inl i), WithLp.toLp 2 fun i => x (.inr i))

lemma measurable_halves : Measurable (halves (ι := ι)) := by
  unfold halves; fun_prop

lemma halves_app (A B A' B' : Matrix ι ι ℝ) (x y : E ι) :
    halves (app (fromRows A B) x + app (fromRows A' B') y) = (app A x + app A' y, app B x + app B' y) := by
  unfold halves
  refine Prod.ext ?_ ?_ <;> ext i <;> simp [fromRows_mulVec]

theorem lintegral_two (A B A' B' : Matrix ι ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS' : S'.PosSemidef) {F : E ι × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ y, F (app A x + app A' y, app B x + app B' y) ∂N μ' S' ∂N μ S =
      ∫⁻ z, F (halves z) ∂N (app (fromRows A B) μ + app (fromRows A' B') μ')
        (fromRows A B * S * (fromRows A B)ᵀ + fromRows A' B' * S' * (fromRows A' B')ᵀ) := by
  have hΦ : Continuous fun p : E ι × E ι => app (fromRows A B) p.1 + app (fromRows A' B') p.2 :=
    ((continuous_app _).comp continuous_fst).add ((continuous_app _).comp continuous_snd)
  rw [← map_two _ _ _ _ hS hS', lintegral_map (f := fun z => F (halves z)) (hF.comp measurable_halves) hΦ.measurable,
    lintegral_prod (fun p : E ι × E ι => F (halves (app (fromRows A B) p.1 + app (fromRows A' B') p.2)))
      ((hF.comp measurable_halves).comp hΦ.measurable).aemeasurable]
  simp only [halves_app]

lemma rows_conj (A B S : Matrix ι ι ℝ) : fromRows A B * S * (fromRows A B)ᵀ =
    fromBlocks (A * S * Aᵀ) (A * S * Bᵀ) (B * S * Aᵀ) (B * S * Bᵀ) := by
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols]

/-- For V around b s with covariance b, the draw u and the new state are distributed as independent points around C s and
around b' s. -/
theorem step {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hb' : (b - Cᵀ * diagonal v⁻¹ * C).PosSemidef) (s : E ι) {F : E ι × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, ∫⁻ u, F (u, V - app (Cᵀ * diagonal v⁻¹) u) ∂N (app (C * b⁻¹) V) (diagonal v - C * b⁻¹ * Cᵀ) ∂N (app b s) b =
      ∫⁻ u, ∫⁻ V, F (u, V) ∂N (app (b - Cᵀ * diagonal v⁻¹ * C) s) (b - Cᵀ * diagonal v⁻¹ * C)
        ∂N (app C s) (diagonal v) := by
  have hcov := cov_psd hb C hv hb'
  have hD : (diagonal v).PosSemidef := (PosDef.diagonal hv).posSemidef
  set L : Matrix ι ι ℝ := diagonal v⁻¹ with hL
  set Δ : Matrix ι ι ℝ := diagonal v with hΔ
  have hu := (Matrix.isUnit_iff_isUnit_det b).1 hb.isUnit
  have e1 : b⁻¹ * b = 1 := nonsing_inv_mul _ hu
  have e2 : b * b⁻¹ = 1 := mul_nonsing_inv _ hu
  have e3 : L * Δ = 1 := by
    rw [hL, hΔ, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hv i).ne'
  have e4 : Δ * L = 1 := by
    rw [hL, hΔ, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hv i).ne'
  have tb : bᵀ = b := by simpa using hb.isHermitian.eq
  have tbi : b⁻¹ᵀ = b⁻¹ := by rw [transpose_nonsing_inv, tb]
  have tL : Lᵀ = L := diagonal_transpose _
  have c1 : ∀ X : Matrix ι ι ℝ, b⁻¹ * (b * X) = X := fun X => by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  have c2 : ∀ X : Matrix ι ι ℝ, b * (b⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have c3 : ∀ X : Matrix ι ι ℝ, L * (Δ * X) = X := fun X => by rw [← Matrix.mul_assoc, e3, Matrix.one_mul]
  have c4 : ∀ X : Matrix ι ι ℝ, Δ * (L * X) = X := fun X => by rw [← Matrix.mul_assoc, e4, Matrix.one_mul]
  have left : ∀ V, ∫⁻ u, F (u, V - app (Cᵀ * L) u) ∂N (app (C * b⁻¹) V) (Δ - C * b⁻¹ * Cᵀ) =
      ∫⁻ y, F (app (C * b⁻¹) V + app 1 y, app (1 - Cᵀ * L * (C * b⁻¹)) V + app (-(Cᵀ * L)) y)
        ∂N 0 (Δ - C * b⁻¹ * Cᵀ) := fun V => by
    rw [lintegral_shift _ _ (F := fun u => F (u, V - app (Cᵀ * L) u))
      (hF.comp (measurable_id.prodMk (measurable_const.sub (continuous_app _).measurable)))]
    refine lintegral_congr fun y => congrArg F (Prod.ext (by simp [app]) ?_)
    ext i
    simp [mulVec_add, sub_mulVec, neg_mulVec, mulVec_mulVec]
    ring
  have right := lintegral_two 1 0 0 1 (app C s) (app (b - Cᵀ * L * C) s) hD hb' hF
  simp only [app, one_mulVec, zero_mulVec, WithLp.toLp_zero, add_zero, zero_add, WithLp.toLp_ofLp] at right
  simp_rw [left]
  rw [lintegral_two _ _ _ _ _ _ hb.posSemidef hcov hF]
  refine Eq.trans ?_ right.symm
  congr 2
  · ext i
    rcases i with i | i <;> simp [fromRows_mulVec, mulVec_mulVec, Matrix.mul_assoc, e1, Matrix.sub_mul]
  · simp only [rows_conj, fromBlocks_add, transpose_mul, transpose_sub,
      transpose_neg, transpose_one, transpose_transpose, transpose_zero, tbi, tL]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.zero_mul, Matrix.mul_zero, c1, c2, c3, c4, e1, e2, e3, e4]
    congr 1 <;> abel

end Flurry.Bridged
