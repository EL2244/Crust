import LowerBounds.Reject.Masked.Proof.Chain
import LowerBounds.Reject.Masked.Proof.Tens
/-! # The geometry of the later levels in standard units -/
noncomputable section
namespace LowerBounds.Reject.Masked
open Real Finset
open scoped InnerProductSpace

namespace Shape
variable {T M L : ℕ} {ι κ σ : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}

theorem ext_slices {g g' : Euc (κ × σ)} (h : ∀ c, slice c g = slice c g') : g = g' := by
  ext ⟨k, c⟩
  exact congrArg (fun v : Euc κ => v k) (h c)

theorem norm_padded (hX : X.Ok a) (J : ι) : ‖X.padded J‖ ^ 2 ≤ 1 + X.pad J := by
  have h := hX.1 J
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  refine add_le_add (le_of_eq_of_le ?_ h.2.2.2.1) (le_of_eq ?_)
  · simp [Chain.padded, dotProduct, sq]
  · simp [Chain.padded, sq_sqrt h.2.2.2.2]

/-- The coordinates at the pads give the coefficients of a vector of the span. -/
theorem expand (hp : ∀ J, 0 < X.pad J) (r : Fin (L + 1)) {y : Euc (Fin M ⊕ ι)} (hy : y ∈ X.span (r + 1)) :
    ∑ J with X.level J ≤ r, (y (Sum.inr J) / √(X.pad J)) • X.padded J = y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨J, hJ, rfl⟩ := hy
    rw [sum_eq_single J (fun J' _ h => by simp [Chain.padded, h]) fun h => absurd (mem_filter.2 ⟨mem_univ J,
      (Nat.lt_succ_iff.1 hJ : X.level J ≤ r)⟩) h]
    have : X.padded J (Sum.inr J) = √(X.pad J) := by simp [Chain.padded]
    rw [this, div_self (sqrt_pos.2 (hp J)).ne', one_smul]
  | zero => simp
  | add y z _ _ hy hz => simp only [PiLp.add_apply, add_div, add_smul, sum_add_distrib, hy, hz]
  | smul c y _ hy =>
    simp only [PiLp.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul]
    rw [← smul_sum, hy]

end Shape

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

theorem Shape.slice_term (S : Model T R n M D) (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) (J : ι)
    (x : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) (c : Fin R × Fin n) :
    slice c ((frame S X Ξ).term J x) = (x (Sum.inr J, c) / √(X.pad J)) • X.padded J := by
  ext k
  refine (asMap_apply _ x (k, c)).trans ?_
  rw [sum_eq_single (Sum.inr J, c) (fun q _ h => by simp [h]) fun h => absurd (mem_univ _) h]
  simp only [if_true, PiLp.smul_apply, smul_eq_mul]
  ring

theorem frameShape_holds : FrameShape := by
  intro T R n M L D ι _ _ _ S X Ξ hX hp h
  refine ⟨fun r r' hr g hg => mem_tens.2 fun c => Chain.flat_antitone hX hr (mem_tens.1 hg c), fun d r z hz => ?_,
    fun J r hr => Submodule.isOrtho_iff_inner_eq.2 fun u hu v hv => ?_, fun J => by have := hp J; change 0 < 1 + 1 / X.pad J; positivity,
    fun J x => mem_tens.2 fun c => ?_, fun r x hx => ⟨Shape.ext_slices fun c => ?_, ?_⟩⟩
  · refine Shape.ext_slices fun c => ?_
    have hz' : z ∈ tens _ (X.flat r)ᗮ := (tens_orthogonal (σ := Fin R × Fin n) (X.flat r)).le hz
    have hu : (S.spread c.1 * √T / S.width c.1) • ∑ b, S.chal d b c.2 • slice (c.1, b) z ∈ (X.flat r)ᗮ :=
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (mem_tens.1 hz' _))
    change slice c ((tens _ (X.fresh r)).starProjection ((frame S X Ξ).B d z)) = _
    rw [slice_proj, slice_B, map_zero, ← Chain.shift_blind hX h hu]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
    rfl
  · rw [inner_slices]
    refine sum_eq_zero fun c _ => Submodule.isOrtho_iff_inner_eq.1 (X.span_orthogonal (s := X.level J + 1) hr) _ ?_ _
      (mem_tens.1 hv c)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 (X.padded_mem (Nat.lt_succ_self _)) (mem_tens.1 hu c)
  · rw [Shape.slice_term]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [map_sum]
    simp_rw [Shape.slice_term]
    exact Shape.expand hp r (mem_tens.1 hx c).1
  · have one : ∀ J, ‖(frame S X Ξ).term J x‖ ^ 2 / (frame S X Ξ).cost J ≤ ∑ c, x (Sum.inr J, c) ^ 2 := fun J => by
      have hJ := hp J
      change _ / (1 + 1 / X.pad J) ≤ _
      rw [div_le_iff₀ (by positivity), norm_sq_slices, sum_mul]
      refine sum_le_sum fun c _ => ?_
      rw [Shape.slice_term, norm_smul, mul_pow, norm_eq_abs, sq_abs, div_pow, sq_sqrt hJ.le]
      refine (mul_le_mul_of_nonneg_left (Shape.norm_padded hX J) (by positivity)).trans_eq ?_
      field_simp
      ring
    refine (sum_le_sum fun J _ => one J).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun J _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans ?_)
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end LowerBounds.Reject.Masked
