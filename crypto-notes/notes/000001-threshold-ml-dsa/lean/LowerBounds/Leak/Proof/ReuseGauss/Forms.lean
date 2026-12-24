import LowerBounds.Leak.Statement.ReuseGauss
/-! Quadratic forms of symmetric matrices, null level sets of linear forms, and the covariance of the two nonces. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory Real

section Forms
variable {μ : Type} [Fintype μ]

theorem dot_symm {M : Matrix μ μ ℝ} (hM : Mᵀ = M) (u v : μ → ℝ) : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

theorem quad_add {M : Matrix μ μ ℝ} (hM : Mᵀ = M) (x v : μ → ℝ) :
    (x + v) ⬝ᵥ M *ᵥ (x + v) = x ⬝ᵥ M *ᵥ x + 2 * (x ⬝ᵥ M *ᵥ v) + v ⬝ᵥ M *ᵥ v := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dot_symm hM x v]
  ring

theorem quad_sub {M : Matrix μ μ ℝ} (hM : Mᵀ = M) (x v : μ → ℝ) :
    (x - v) ⬝ᵥ M *ᵥ (x - v) = x ⬝ᵥ M *ᵥ x - 2 * (x ⬝ᵥ M *ᵥ v) + v ⬝ᵥ M *ᵥ v := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, dot_symm hM x v]
  ring

theorem sq_add (x v : μ → ℝ) : (x + v) ⬝ᵥ (x + v) = x ⬝ᵥ x + 2 * (x ⬝ᵥ v) + v ⬝ᵥ v := by
  rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm v x]
  ring

theorem sq_sub (x v : μ → ℝ) : (x - v) ⬝ᵥ (x - v) = x ⬝ᵥ x - 2 * (x ⬝ᵥ v) + v ⬝ᵥ v := by
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm v x]
  ring

theorem sq_nonneg' (x : μ → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_pos' {x : μ → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  (sq_nonneg' x).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)

/-- A level set of a nonzero linear form has volume zero. -/
theorem null_level (a : μ → ℝ) (ha : a ≠ 0) (b : ℝ) : volume {z : μ → ℝ | z ⬝ᵥ a = b} = 0 := by
  let L : (μ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z ⬝ᵥ a
      map_add' := fun x y => add_dotProduct x y a
      map_smul' := fun c x => by simp [smul_dotProduct] }
  have hS : LinearMap.ker L ≠ ⊤ := by
    intro h
    have h1 : a ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    have h0 : a ⬝ᵥ a = 0 := h1
    exact ha (dotProduct_self_eq_zero.1 h0)
  by_cases hne : ∃ z₀ : μ → ℝ, z₀ ⬝ᵥ a = b
  · obtain ⟨z₀, hz₀⟩ := hne
    have hset : {z : μ → ℝ | z ⬝ᵥ a = b} = (fun z => z + -z₀) ⁻¹' (LinearMap.ker L : Set (μ → ℝ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
      show z ⬝ᵥ a = b ↔ (z + -z₀) ⬝ᵥ a = 0
      rw [add_dotProduct, neg_dotProduct, hz₀]
      constructor <;> intro h <;> linarith
    rw [hset, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ hS
  · have hset : {z : μ → ℝ | z ⬝ᵥ a = b} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨z, h⟩
    rw [hset, measure_empty]

theorem measurable_dot {α : Type} [MeasurableSpace α] {f g : α → μ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x ⬝ᵥ g x :=
  Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

theorem measurable_mulVec {ν : Type} (A : Matrix ν μ ℝ) : Measurable fun x : μ → ℝ => A *ᵥ x :=
  Measurable.of_eval fun i => measurable_dot (f := fun _ => A i) measurable_const measurable_id

end Forms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The covariance of the two nonces. -/
def cov (K : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 K Kᵀ 1

/-- A pair of vectors as one vector. -/
def join (z : (ι → ℝ) × (ι → ℝ)) : ι ⊕ ι → ℝ := Sum.elim z.1 z.2

theorem join_sub (z w : (ι → ℝ) × (ι → ℝ)) : join (z.1 - w.1, z.2 - w.2) = join z - join w := by
  funext i; cases i <;> rfl

theorem join_dot (z w : (ι → ℝ) × (ι → ℝ)) : join z ⬝ᵥ join w = z.1 ⬝ᵥ w.1 + z.2 ⬝ᵥ w.2 :=
  sumElim_dotProduct_sumElim _ _ _ _

theorem measurable_join : Measurable (join (ι := ι)) :=
  Measurable.of_eval fun i => by
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

theorem cov_join (K : Matrix ι ι ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    cov K *ᵥ join z = join (z.1 + K *ᵥ z.2, Kᵀ *ᵥ z.1 + z.2) := by
  simp [cov, join, fromBlocks_mulVec]

theorem dot_transpose (K : Matrix ι ι ℝ) (x y : ι → ℝ) : y ⬝ᵥ Kᵀ *ᵥ x = x ⬝ᵥ K *ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem cov_quad (K : Matrix ι ι ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    join z ⬝ᵥ cov K *ᵥ join z = z.1 ⬝ᵥ z.1 + 2 * (z.1 ⬝ᵥ K *ᵥ z.2) + z.2 ⬝ᵥ z.2 := by
  rw [cov_join, join_dot, dotProduct_add, dotProduct_add, dot_transpose]
  ring

theorem cov_transpose (K : Matrix ι ι ℝ) : (cov K)ᵀ = cov K := by
  simp [cov, fromBlocks_transpose]

theorem covInv_transpose (K : Matrix ι ι ℝ) : ((cov K)⁻¹)ᵀ = (cov K)⁻¹ := by
  rw [transpose_nonsing_inv, cov_transpose]

theorem Contracts.le {K : Matrix ι ι ℝ} (hK : Contracts K) (x : ι → ℝ) : (K *ᵥ x) ⬝ᵥ (K *ᵥ x) ≤ x ⬝ᵥ x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hK x hx).le

theorem Contracts.posDef {K : Matrix ι ι ℝ} (hK : Contracts K) : (cov K).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, cov_transpose]
  · obtain ⟨z, rfl⟩ : ∃ z, x = join z := ⟨(x ∘ Sum.inl, x ∘ Sum.inr), (Sum.elim_comp_inl_inr x).symm⟩
    rw [star_trivial, cov_quad]
    have h1 := sq_add z.1 (K *ᵥ z.2)
    have h2 := sq_nonneg' (z.1 + K *ᵥ z.2)
    by_cases h : z.2 = 0
    · have h3 : z.1 ≠ 0 := fun h' => hx (by funext i; cases i <;> simp [join, h, h'])
      simpa [h] using sq_pos' h3
    · have := hK _ h
      linarith

theorem Contracts.cross {K : Matrix ι ι ℝ} (hK : Contracts K) {x y : ι → ℝ} {b : ℝ} (hx : x ⬝ᵥ x ≤ b)
    (hy : y ⬝ᵥ y ≤ b) : x ⬝ᵥ K *ᵥ y ≤ b := by
  have h1 := sq_sub x (K *ᵥ y)
  have h2 := sq_nonneg' (x - K *ᵥ y)
  have h3 := hK.le y
  linarith

/-- The matrix of the quadratic form in the exponent of the ratio of densities. -/
def gap (K : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (cov K)⁻¹ - 1

theorem gap_transpose (K : Matrix ι ι ℝ) : (gap K)ᵀ = gap K := by
  rw [gap, transpose_sub, covInv_transpose, transpose_one]

theorem gap_quad (K : Matrix ι ι ℝ) (y : ι ⊕ ι → ℝ) : y ⬝ᵥ gap K *ᵥ y = y ⬝ᵥ (cov K)⁻¹ *ᵥ y - y ⬝ᵥ y := by
  rw [gap, sub_mulVec, one_mulVec, dotProduct_sub]

/-- If the form of the ratio does not see a shift, the correlation hides it. -/
theorem hidden_of_gap {K : Matrix ι ι ℝ} (hK : Contracts K) (w : (ι → ℝ) × (ι → ℝ)) (h : gap K *ᵥ join w = 0) :
    K *ᵥ w.2 = 0 ∧ Kᵀ *ᵥ w.1 = 0 := by
  have hu : IsUnit (cov K).det := isUnit_iff_ne_zero.2 hK.posDef.det_pos.ne'
  rw [gap, sub_mulVec, one_mulVec, sub_eq_zero] at h
  have hS : cov K *ᵥ join w = join w := by
    conv_lhs => rw [← h]
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rw [cov_join] at hS
  exact ⟨funext fun i => by simpa [join] using congrFun hS (Sum.inl i),
    funext fun i => by simpa [join] using congrFun hS (Sum.inr i)⟩

/-- The exponent of a Gaussian density that both tests tilt: its peak moves to `u - S u`. -/
theorem tilt_exponent {K : Matrix ι ι ℝ} (hK : Contracts K) (z u : (ι → ℝ) × (ι → ℝ)) :
    (join z - join u) ⬝ᵥ (cov K)⁻¹ *ᵥ (join z - join u) + join z ⬝ᵥ join z - (join z - join u) ⬝ᵥ (join z - join u) =
      (join z - join (-(K *ᵥ u.2), -(Kᵀ *ᵥ u.1))) ⬝ᵥ (cov K)⁻¹ *ᵥ (join z - join (-(K *ᵥ u.2), -(Kᵀ *ᵥ u.1))) -
        2 * (u.1 ⬝ᵥ K *ᵥ u.2) := by
  have hu : IsUnit (cov K).det := isUnit_iff_ne_zero.2 hK.posDef.det_pos.ne'
  have hm : join z - join (-(K *ᵥ u.2), -(Kᵀ *ᵥ u.1)) = (join z - join u) + cov K *ᵥ join u := by
    rw [cov_join]
    funext i
    cases i <;> simp [join] <;> ring
  have hi : (cov K)⁻¹ *ᵥ (cov K *ᵥ join u) = join u := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hq := cov_quad K u
  have hj := join_dot u u
  rw [hm, quad_add (covInv_transpose K), hi, sq_sub, sub_dotProduct (join z) (join u) (join u),
    dotProduct_comm (cov K *ᵥ join u), hq, hj]
  ring

end LowerBounds.Leak.Gauss
