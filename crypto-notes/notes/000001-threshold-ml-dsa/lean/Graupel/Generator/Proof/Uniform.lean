import Graupel.Generator.Statement
/-! Facts on uniform distributions: images under bijections, products, fresh draws inside a fibre, and the action of
invertible matrices on nonzero vectors. -/
noncomputable section
namespace Graupel.Generator
open Common Classical Matrix
open scoped ENNReal
variable {α β γ : Type}

theorem unif_apply [Fintype α] [Nonempty α] (a : α) : unif α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.uniformOfFintype_apply a

theorem map_apply_fin [Fintype α] (μ : PMF α) (g : α → β) (b : β) :
    μ.map g b = ∑ a, if b = g a then μ a else 0 := by
  rw [PMF.map_apply, tsum_fintype]

theorem bind_apply_fin [Fintype α] (μ : PMF α) (g : α → PMF β) (b : β) :
    μ.bind g b = ∑ a, μ a * g a b := by
  rw [PMF.bind_apply, tsum_fintype]

theorem unif_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  ext b
  rw [map_apply_fin, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ h
    rw [if_neg]; rintro rfl; simp at h
  · simp

theorem unif_bind_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (g : β → PMF γ) :
    (unif α).bind (fun a => g (e a)) = (unif β).bind g := by
  rw [← unif_map_equiv e, PMF.bind_map]; rfl

theorem unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α × β → PMF γ) :
    (unif (α × β)).bind g = (unif α).bind fun a => (unif β).bind fun b => g (a, b) := by
  ext c
  simp only [bind_apply_fin, unif_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]

/-- A distribution on a finite type with equal masses is uniform. -/
theorem eq_unif_of_const [Fintype α] [Nonempty α] (μ : PMF α) (h : ∀ a b, μ a = μ b) : μ = unif α := by
  ext a
  have h1 : ∑ b, μ b = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional α)]; exact μ.tsum_coe
  have h2 : ∑ b, μ b = Fintype.card α * μ a := by
    rw [Finset.sum_congr rfl fun b _ => h b a]; simp
  rw [unif_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← h2, h1])

/-- Drawing the second coordinate again inside its fibre keeps the uniform distribution. -/
theorem unif_sigma {k : ℕ} (len : Fin k → ℕ) [Nonempty ((c : Fin k) × Fin (len c))] (hl : ∀ c, NeZero (len c))
    (g : (c : Fin k) × Fin (len c) → PMF γ) :
    (unif ((c : Fin k) × Fin (len c))).bind (fun x => (unif (Fin (len x.1))).bind fun i => g ⟨x.1, i⟩) =
      (unif _).bind g := by
  ext y
  simp only [bind_apply_fin, unif_apply, Fintype.sum_sigma, Fintype.card_fin]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h0 : (len c : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hl c).ne
  simp only [← Finset.mul_sum]
  have hc (t : ℝ≥0∞) : ∑ _i : Fin (len c), t = len c * t := by simp
  change _ * (_ * ∑ _i : Fin (len c), ∑ j : Fin (len c), g ⟨c, j⟩ y) = _
  rw [hc, ← mul_assoc (len c : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel h0 (by simp), one_mul]

/-- A fresh value at one place of a uniform function leaves it uniform. -/
theorem unif_update {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (h : ι) (g : (ι → α) → PMF γ) :
    (unif (ι → α)).bind (fun k => (unif α).bind fun x => g (Function.update k h x)) = (unif _).bind g := by
  let e : (ι → α) × α ≃ (ι → α) × α := Function.Involutive.toPerm (fun y => (Function.update y.1 h y.2, y.1 h))
    (fun y => by simp)
  have := unif_bind_equiv e (fun y => g y.1)
  rw [unif_prod, unif_prod] at this
  simp only [PMF.bind_const] at this
  exact this

variable {F : Type} [Field F] [Fintype F] {N : ℕ}

omit [Fintype F] in
theorem exists_gl {x y : Fin N → F} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ P : GL (Fin N) F, P.val *ᵥ x = y := by
  have li (v : Fin N → F) (hv : v ≠ 0) : LinearIndepOn F id ({v} : Set _) := LinearIndepOn.singleton hv
  let bx := Module.Basis.extend (li x hx)
  let by' := Module.Basis.extend (li y hy)
  let ix : (li x hx).extend (Set.subset_univ _) := ⟨x, (li x hx).subset_extend _ rfl⟩
  let iy : (li y hy).extend (Set.subset_univ _) := ⟨y, (li y hy).subset_extend _ rfl⟩
  let e0 := bx.indexEquiv by'
  let e := e0.trans (Equiv.swap (e0 ix) iy)
  let L := bx.equiv by' e
  have hL : L x = y := by
    have h1 : bx ix = x := Module.Basis.extend_apply_self _ _
    have h2 : by' iy = y := Module.Basis.extend_apply_self _ _
    rw [← h1, ← h2]; simp [L, e]
  refine ⟨⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · simpa [← Matrix.toLin'_apply] using hL

omit [Fintype F] in
theorem gl_ne_zero (P : GL (Fin N) F) {x : Fin N → F} (hx : x ≠ 0) : P.val *ᵥ x ≠ 0 := by
  intro h
  apply hx
  have : (P⁻¹).val *ᵥ (P.val *ᵥ x) = x := by rw [Matrix.mulVec_mulVec]; simp
  rw [← this, h, Matrix.mulVec_zero]

/-- A uniform invertible matrix sends a nonzero vector to a uniform nonzero vector. -/
theorem gl_uniform [Nonempty {k : Fin N → F // k ≠ 0}] {x : Fin N → F} (hx : x ≠ 0) :
    (unif (GL (Fin N) F)).map (fun P => (⟨P.val *ᵥ x, gl_ne_zero P hx⟩ : {k : Fin N → F // k ≠ 0})) = unif _ := by
  refine eq_unif_of_const _ fun a b => ?_
  obtain ⟨M, hM⟩ := exists_gl a.2 b.2
  simp only [map_apply_fin, unif_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft M) _ _ fun P => ?_
  congr 1
  simp only [Subtype.ext_iff, Equiv.coe_mulLeft, Units.val_mul, ← Matrix.mulVec_mulVec, ← hM]
  refine propext ⟨fun h => by rw [← h], fun h => ?_⟩
  have := congrArg ((M⁻¹).val *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using this
end Graupel.Generator
