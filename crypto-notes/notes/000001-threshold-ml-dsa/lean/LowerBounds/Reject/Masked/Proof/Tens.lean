import LowerBounds.Reject.Masked.Proof.Frame
/-! # Columns, matrices and standard units -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset Matrix
open scoped ENNReal NNReal InnerProductSpace

section
variable {κ σ α β : Type}

theorem slice_apply (c : σ) (g : Euc (κ × σ)) (k : κ) : slice c g k = g (k, c) := rfl

theorem mem_tens {W : Submodule ℝ (Euc κ)} {g : Euc (κ × σ)} : g ∈ tens σ W ↔ ∀ c, slice c g ∈ W := by
  simp [tens, Submodule.mem_iInf]

theorem inner_slices [Fintype κ] [Fintype σ] (g g' : Euc (κ × σ)) : ⟪g, g'⟫_ℝ = ∑ c, ⟪slice c g, slice c g'⟫_ℝ := by
  simp only [PiLp.inner_apply, slice_apply]
  rw [Fintype.sum_prod_type_right]

theorem norm_sq_slices [Fintype κ] [Fintype σ] (g : Euc (κ × σ)) : ‖g‖ ^ 2 = ∑ c, ‖slice c g‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_slices]

theorem tens_orthogonal [Fintype κ] [Fintype σ] (W : Submodule ℝ (Euc κ)) : (tens σ W)ᗮ = tens σ Wᗮ := by
  classical
  ext g
  simp only [mem_tens, Submodule.mem_orthogonal]
  refine ⟨fun h c u hu => ?_, fun h u hu => ?_⟩
  · let v : Euc (κ × σ) := WithLp.toLp 2 fun p => if p.2 = c then u p.1 else 0
    have e : ∀ c', slice c' v = if c' = c then u else 0 := fun c' => by
      ext k; by_cases hc : c' = c <;> simp [slice_apply, v, hc]
    have := h v fun c' => by rw [e]; split_ifs; exacts [hu, W.zero_mem]
    rw [inner_slices, Finset.sum_eq_single c (fun c' _ hc => by rw [e, if_neg hc, inner_zero_left]) (by simp), e,
      if_pos rfl] at this
    exact this
  · rw [inner_slices]; exact Finset.sum_eq_zero fun c _ => h c _ (hu c)

theorem slice_proj [Fintype κ] [Fintype σ] (W : Submodule ℝ (Euc κ)) (g : Euc (κ × σ)) (c : σ) :
    slice c ((tens σ W).starProjection g) = W.starProjection (slice c g) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal (mem_tens.1 (Submodule.starProjection_apply_mem _ g) c) ?_).symm
  rw [← map_sub]
  exact mem_tens.1 (tens_orthogonal (σ := σ) W ▸ Submodule.sub_starProjection_mem_orthogonal g) c

theorem asMap_apply [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (z : Euc β) (p : α) :
    asMap A z p = ∑ q, A p q * z q := rfl

theorem asMap_adjoint [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) :
    (asMap A).adjoint = asMap Aᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [PiLp.inner_apply, asMap_apply, transpose_apply, RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Scaled coordinates of a normal vector, picked by an injective map and grouped in rows, are independent normals. -/
theorem map_rows {ι : Type} [Fintype α] [Fintype ι] [Fintype σ] (e : ι × σ → α) (he : Function.Injective e) (s : σ → ℝ) :
    (normal α).map (fun g (i : ι) (c : σ) => s c * g (e (i, c))) =
      Measure.pi fun _ : ι => Measure.pi fun c => gaussianReal 0 (s c ^ 2).toNNReal := by
  classical
  have h1 := map_inners (fun p : ι × σ => s p.2 • EuclideanSpace.single (e p) (1 : ℝ)) fun p q hpq => by
    simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, (he.ne hpq)]
  simp only [real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, one_mul, norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs] at h1
  have h2 : (Measure.pi fun p : ι × σ => gaussianReal 0 (s p.2 ^ 2).toNNReal).map (MeasurableEquiv.curry ι σ ℝ) =
      Measure.pi fun _ : ι => Measure.pi fun c => gaussianReal 0 (s c ^ 2).toNNReal := by
    have := Measure.infinitePi_map_curry (fun (_ : ι) (c : σ) => gaussianReal 0 (s c ^ 2).toNNReal)
    simpa only [Measure.infinitePi_eq_pi] using this
  rw [← h2, ← h1, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

end

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Model.preserving_hiddenOf (S : Model T R n M D) :
    MeasurePreserving (S.hiddenOf (ι := ι)) (normal _) S.hidden :=
  ⟨by unfold Model.hiddenOf; fun_prop, map_rows (fun p : Fin M × (Fin R × Fin n) => ((Sum.inl p.1 : Fin M ⊕ ι), p.2))
    (Sum.inl_injective.prodMap Function.injective_id) fun c => S.spread c.1⟩

theorem Model.preserving_piecesOf (S : Model T R n M D) : MeasurePreserving S.piecesOf (normal _) S.pieces := by
  refine ⟨by unfold Model.piecesOf; fun_prop, (map_rows id Function.injective_id fun c : Fin R × Fin n =>
    S.width c.1 / √T).trans ?_⟩
  simp only [div_pow, sq_sqrt (Nat.cast_nonneg T), Model.pieces]

/-- The matrix of the map `B`. -/
def Model.matrix (S : Model T R n M D) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D) :
    Matrix ((Fin M ⊕ ι) × (Fin R × Fin n)) (Fin T × (Fin R × Fin n)) ℝ := fun p q =>
  if p.2.1 = q.2.1 then S.spread p.2.1 * √T / S.width p.2.1 * Ξ q.1 p.1 * S.chal d q.2.2 p.2.2 else 0

theorem frame_B (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D) :
    (frame S X Ξ).B d = asMap (S.matrix Ξ d) := rfl

/-- A column of `B z` is a combination of the shifts. -/
theorem slice_B (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D)
    (z : Euc (Fin T × (Fin R × Fin n))) (c : Fin R × Fin n) : slice c ((frame S X Ξ).B d z) =
      ∑ h, (S.spread c.1 * √T / S.width c.1 * ∑ a, S.chal d a c.2 * z (h, (c.1, a))) • Ξ h := by
  ext k
  simp only [slice_apply, frame_B, asMap_apply, Model.matrix, Fintype.sum_prod_type, ite_mul, zero_mul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]; ring

/-- The shift of signer `h`'s piece in standard units. -/
theorem adjoint_B (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (d : D)
    (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) (h : Fin T) (c : Fin R × Fin n) : ((frame S X Ξ).B d).adjoint g (h, c) =
      S.spread c.1 * √T / S.width c.1 * ∑ b, S.chal d c.2 b * ⟪Ξ h, slice (c.1, b) g⟫_ℝ := by
  simp only [frame_B, asMap_adjoint, asMap_apply, transpose_apply, Model.matrix, Fintype.sum_prod_type, ite_mul, zero_mul, PiLp.inner_apply,
    slice_apply, RCLike.inner_apply, conj_trivial, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_ite_eq', if_pos (mem_univ _)]; ring

theorem measurable_asMap {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : D → Matrix α β ℝ}
    (h : ∀ p q, Measurable fun d => A d p q) : Measurable fun x : D × Euc β => asMap (A x.1) x.2 := by
  have : Measurable fun (x : D × Euc β) p => ∑ q, A x.1 p q * x.2 q :=
    measurable_pi_iff.2 fun p => Finset.measurable_sum _ fun q _ => ((h p q).comp measurable_fst).mul (by fun_prop)
  exact (WithLp.measurable_toLp 2 _).comp this

theorem measurable_B (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι))
    (h : ∀ a b, Measurable fun d => S.chal d a b) :
    Measurable (fun p : D × Euc (Fin T × (Fin R × Fin n)) => (frame S X Ξ).B p.1 p.2) ∧
      Measurable fun p : D × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) => ((frame S X Ξ).B p.1).adjoint p.2 := by
  have hm : ∀ p q, Measurable fun d => S.matrix Ξ d p q := fun p q => by
    unfold Model.matrix; split_ifs; exacts [(h _ _).const_mul _, measurable_const]
  simp only [frame_B, asMap_adjoint]
  exact ⟨measurable_asMap hm, measurable_asMap (A := fun d => (S.matrix Ξ d)ᵀ) fun p q => hm q p⟩

end LowerBounds.Reject.Masked
