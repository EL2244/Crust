import LowerBounds.FewVectors.Statement
import Mathlib.Analysis.InnerProductSpace.Positive
/-! # Entropy of a positive operator, and Klein's inequality with a support -/
noncomputable section
namespace LowerBounds.FewVectors
open Finset Module RCLike
open scoped InnerProductSpace

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The value of the quadratic form of `ρ` at `u`. -/
def form (ρ : E →ₗ[𝕜] E) (u : E) : ℝ := re ⟪u, ρ u⟫_𝕜

/-- The real part of the trace. -/
def tr (ρ : E →ₗ[𝕜] E) : ℝ := re (ρ.trace 𝕜 E)

/-- `b` is a basis of eigenvectors of `ρ`, with the eigenvalues `μ`. -/
def Eigen (ρ : E →ₗ[𝕜] E) (b : OrthonormalBasis ι 𝕜 E) (μ : ι → ℝ) : Prop := ∀ k, ρ (b k) = (μ k : 𝕜) • b k

theorem tr_eq (ρ : E →ₗ[𝕜] E) (b : OrthonormalBasis ι 𝕜 E) : tr ρ = ∑ k, form ρ (b k) := by
  rw [tr, LinearMap.trace_eq_sum_inner _ b, map_sum]; rfl

theorem form_sum {α : Type} (s : Finset α) (ρ : α → E →ₗ[𝕜] E) (u : E) : form (∑ a ∈ s, ρ a) u = ∑ a ∈ s, form (ρ a) u := by
  simp [form, LinearMap.sum_apply, inner_sum]

theorem tr_sum {α : Type} (s : Finset α) (ρ : α → E →ₗ[𝕜] E) : tr (∑ a ∈ s, ρ a) = ∑ a ∈ s, tr (ρ a) := by
  simp [tr]

theorem form_nonneg {ρ : E →ₗ[𝕜] E} (h : ρ.IsPositive) (u : E) : 0 ≤ form ρ u := h.re_inner_nonneg_right u

theorem form_proj (P : Submodule 𝕜 E) [P.HasOrthogonalProjection] (u : E) :
    form (P.starProjection : E →ₗ[𝕜] E) u = ‖P.starProjection u‖ ^ 2 := by
  have h := P.re_inner_starProjection_eq_normSq u
  rw [form, ContinuousLinearMap.coe_coe, ← P.inner_starProjection_left_eq_right, h]; rfl

theorem Eigen.form_self {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ) (k : ι) :
    form ρ (b k) = μ k := by
  simp [form, h k, inner_smul_right]

theorem Eigen.form_eq {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ) (u : E) :
    form ρ u = ∑ k, μ k * ‖⟪b k, u⟫_𝕜‖ ^ 2 := by
  have e : ρ u = ∑ k, ⟪b k, u⟫_𝕜 • (μ k : 𝕜) • b k := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, h k]
  rw [form, e, inner_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_right, inner_smul_right, ← inner_conj_symm u (b k), mul_left_comm, mul_conj, ← ofReal_pow, ← ofReal_mul,
    ofReal_re]

theorem Eigen.tr_mul {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ) (A : E →ₗ[𝕜] E) :
    tr (A * ρ) = ∑ k, μ k * form A (b k) := by
  rw [tr_eq _ b]
  refine sum_congr rfl fun k _ => ?_
  rw [form, form, Module.End.mul_apply, h k, map_smul, inner_smul_right, re_ofReal_mul]

theorem Eigen.nonneg {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ) (hρ : ρ.IsPositive) (k : ι) :
    0 ≤ μ k := h.form_self k ▸ form_nonneg hρ _

theorem Eigen.mem {ρ : E →ₗ[𝕜] E} {b : OrthonormalBasis ι 𝕜 E} {μ : ι → ℝ} (h : Eigen ρ b μ) {Q : Submodule 𝕜 E}
    (hQ : ∀ u, ρ u ∈ Q) {k : ι} (hk : μ k ≠ 0) : b k ∈ Q := by
  have := hQ (b k)
  rw [h k] at this
  exact (Q.smul_mem_iff (by exact_mod_cast hk)).1 this

variable [FiniteDimensional 𝕜 E]

theorem exists_eigen {ρ : E →ₗ[𝕜] E} (h : ρ.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (μ : Fin (finrank 𝕜 E) → ℝ), Eigen ρ b μ :=
  ⟨h.eigenvectorBasis rfl, h.eigenvalues rfl, h.apply_eigenvectorBasis rfl⟩

/-- The entropy `-tr ρ ln ρ` is at least `β`. -/
def Ent (ρ : E →ₗ[𝕜] E) (β : ℝ) : Prop :=
  ∃ (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) (μ : Fin (finrank 𝕜 E) → ℝ), Eigen ρ b μ ∧ β ≤ -∑ k, μ k * Real.log (μ k)

theorem tangent {x y a s : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hs : 0 < s) (h0 : y = 0 → a = 0) :
    -(x * Real.log x) * a + x * (Real.log s + 1) * a - s * (y * a) ≤ -(x * a * Real.log y) := by
  rcases hy.eq_or_lt with h | h
  · simp [h0 h.symm]
  have e := Real.log_le_sub_one_of_pos (div_pos (mul_pos hs h) hx)
  rw [Real.log_div (mul_pos hs h).ne' hx.ne', Real.log_mul hs.ne' h.ne'] at e
  have e2 := mul_le_mul_of_nonneg_left e (mul_nonneg hx.le ha)
  have e3 : x * a * (s * y / x - 1) = s * (y * a) - x * a := by field_simp
  nlinarith

/-- Klein's inequality in tangent form. The operator `ρ` maps into `Q`, and is compared with the operator that has the
eigenvalues `ν` on the basis `w`. -/
theorem klein {ρ : E →ₗ[𝕜] E} (hρ : ρ.IsPositive) {β : ℝ} (hβ : Ent ρ β) (Q : Submodule 𝕜 E) (hQ : ∀ u, ρ u ∈ Q)
    (w : OrthonormalBasis κ 𝕜 E) (ν : κ → ℝ) (hν : ∀ l, 0 ≤ ν l) (h0 : ∀ l, ν l = 0 → form ρ (w l) = 0) {s : ℝ}
    (hs : 0 < s) :
    β + tr ρ * (Real.log s + 1) - s * ∑ l, ν l * ‖Q.starProjection (w l)‖ ^ 2 ≤ -∑ l, form ρ (w l) * Real.log (ν l) := by
  classical
  obtain ⟨b, μ, hb, hβ⟩ := hβ
  set a : Fin (finrank 𝕜 E) → κ → ℝ := fun k l => ‖⟪b k, w l⟫_𝕜‖ ^ 2 with ha
  have row (k) : ∑ l, a k l = 1 := by simp [ha, w.sum_sq_norm_inner_left]
  have col (l) : ∑ k with μ k ≠ 0, a k l ≤ ‖Q.starProjection (w l)‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right]
    calc _ = ∑ k with μ k ≠ 0, ‖⟪b k, Q.starProjection (w l)⟫_𝕜‖ ^ 2 := sum_congr rfl fun k hk => by
          rw [← Q.inner_starProjection_left_eq_right, Q.starProjection_eq_self_iff.2 (hb.mem hQ (mem_filter.1 hk).2)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have term (k l) : -(μ k * Real.log (μ k)) * a k l + μ k * (Real.log s + 1) * a k l -
      s * (ν l * if μ k ≠ 0 then a k l else 0) ≤ -(μ k * a k l * Real.log (ν l)) := by
    by_cases hk : μ k = 0
    · simp [hk]
    have hp : 0 < μ k := (hb.nonneg hρ k).lt_of_ne' hk
    rw [if_pos hk]
    refine tangent hp (hν l) (by positivity) hs fun h => ?_
    have := h0 l h
    rw [hb.form_eq] at this
    have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hb.nonneg hρ k) (by positivity)).1 this k (mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left hk
  have total := sum_le_sum fun k (_ : k ∈ univ) => sum_le_sum fun l (_ : l ∈ univ) => term k l
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, row, mul_one, sum_neg_distrib] at total
  have e1 : tr ρ * (Real.log s + 1) = ∑ k, μ k * (Real.log s + 1) := by
    rw [tr_eq _ b, sum_mul]; simp only [hb.form_self]
  have e2 : ∑ l, form ρ (w l) * Real.log (ν l) = ∑ k, ∑ l, μ k * a k l * Real.log (ν l) := by
    rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [hb.form_eq, sum_mul]
  have e3 : ∑ k, ∑ l, (ν l * if μ k ≠ 0 then a k l else 0) ≤ ∑ l, ν l * ‖Q.starProjection (w l)‖ ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun l _ => ?_
    rw [← mul_sum, ← sum_filter]
    exact mul_le_mul_of_nonneg_left (col l) (hν l)
  have e4 := mul_le_mul_of_nonneg_left e3 hs.le
  rw [e1, e2]
  linarith

end LowerBounds.FewVectors
