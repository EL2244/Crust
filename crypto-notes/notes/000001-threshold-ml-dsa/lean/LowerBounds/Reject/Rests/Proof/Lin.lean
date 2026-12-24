import LowerBounds.Reject.Rests.Proof.Fourth
/-! # The model with rests in standard units -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

section
variable {T R n m : ℕ} {κ σ : Type}

theorem proj_rows [Fintype σ] (A : Finset (Fin T)) (z : Euc (Fin T × σ)) (q : Fin T × σ) :
    (rows σ A).starProjection z q = if q.1 ∈ A then z q else 0 := by
  have : (rows σ A).starProjection z = WithLp.toLp 2 fun q => if q.1 ∈ A then z q else 0 := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (fun q hq => if_neg hq) fun u hu => ?_
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun q _ => ?_
    by_cases hq : q.1 ∈ A
    · simp [hq]
    · simp [hu q hq]
  rw [this]

theorem norm_sq_rows [Fintype σ] (z : Euc (Fin T × σ)) : ‖z‖ ^ 2 = ∑ h, ‖row h z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, row]

theorem inner_rows [Fintype σ] (z z' : Euc (Fin T × σ)) : ⟪z, z'⟫_ℝ = ∑ h, ⟪row h z, row h z'⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, row]

variable [Fintype κ]

/-- The combination `x` of the hidden vectors, scaled by `s` on each polynomial and multiplied by `C`. -/
def lin (s : Fin R → ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (x : Euc κ) : Euc (κ × (Fin R × Fin n)) →L[ℝ] Euc (Fin R × Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun g := WithLp.toLp 2 fun c => s c.1 * ∑ b, C c.2 b * ⟪x, slice (c.1, b) g⟫_ℝ
      map_add' g g' := by ext c; simp only [_root_.map_add, inner_add_right, mul_add, sum_add_distrib, PiLp.add_apply]
      map_smul' t g := by
        ext c
        simp only [map_smul, real_inner_smul_right, mul_left_comm _ t, ← mul_sum, RingHom.id_apply, PiLp.smul_apply,
          smul_eq_mul] }

variable {s : Fin R → ℝ} {C : Matrix (Fin m) (Fin n) ℝ}

theorem lin_apply (x : Euc κ) (g : Euc (κ × (Fin R × Fin n))) (c : Fin R × Fin m) :
    lin s C x g c = s c.1 * ∑ b, C c.2 b * ⟪x, slice (c.1, b) g⟫_ℝ := rfl

theorem lin_add (x x' : Euc κ) (g : Euc (κ × (Fin R × Fin n))) : lin s C (x + x') g = lin s C x g + lin s C x' g := by
  ext c; simp only [lin_apply, PiLp.add_apply, inner_add_left, mul_add, sum_add_distrib]

theorem lin_smul (t : ℝ) (x : Euc κ) (g : Euc (κ × (Fin R × Fin n))) : lin s C (t • x) g = t • lin s C x g := by
  ext c; simp only [lin_apply, PiLp.smul_apply, real_inner_smul_left, smul_eq_mul, mul_left_comm _ t, ← mul_sum]

theorem lin_sum {ι : Type} (A : Finset ι) (x : ι → Euc κ) (g : Euc (κ × (Fin R × Fin n))) :
    lin s C (∑ i ∈ A, x i) g = ∑ i ∈ A, lin s C (x i) g := by
  ext c
  simp only [lin_apply, sum_inner, mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_comm

theorem app_lin (x : Euc κ) (g : Euc (κ × (Fin R × Fin n))) : app C (lin s (1 : Matrix (Fin n) (Fin n) ℝ) x g) = lin s C x g := by
  ext c
  simp only [app, lin_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- Resampling the hidden values along `W` redraws the part of `x` in `W`. -/
theorem lin_mix (W : Submodule ℝ (Euc κ)) (x : Euc κ) (g y : Euc (κ × (Fin R × Fin n))) :
    lin s C x (mix (tens _ W) g y) = lin s C (x - W.starProjection x) g + lin s C (W.starProjection x) y := by
  ext c
  have e : ∀ b, slice b (mix (tens _ W) g y) = mix W (slice b g) (slice b y) := fun b => by
    simp only [mix, _root_.map_add, map_sub, slice_proj]
  simp only [lin_apply, PiLp.add_apply, e, real_inner_comm _ x, inner_mix, mul_add, sum_add_distrib,
    real_inner_comm (Masked.slice _ _)]

theorem frob_lin (x : Euc κ) : frob (lin s C x) = (∑ r, s r ^ 2) * (∑ a, ∑ b, C a b ^ 2) * ‖x‖ ^ 2 := by
  classical
  have e : ∀ p : κ × (Fin R × Fin n), ‖lin s C x (EuclideanSpace.basisFun _ ℝ p)‖ ^ 2 =
      s p.2.1 ^ 2 * (∑ a, C a p.2.2 ^ 2) * x p.1 ^ 2 := fun p => by
    have e1 : ∀ c, ⟪x, slice c (EuclideanSpace.basisFun _ ℝ p)⟫_ℝ = if c = p.2 then x p.1 else 0 := fun c => by
      simp only [PiLp.inner_apply, slice_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply, Prod.ext_iff (x := (_, c))]
      split_ifs with h <;> simp [h]
    simp only [EuclideanSpace.real_norm_sq_eq, lin_apply, e1, Fintype.sum_prod_type, Prod.ext_iff]
    rw [sum_eq_single p.2.1 (fun r _ hr => by simp [hr]) (by simp), mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by simp; ring
  simp only [frob, e, Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq x, ← sum_mul, ← mul_sum]
  rw [sum_comm]

theorem lin_le {t l : ℝ} (ht : 0 ≤ t) (hC : ∀ v : Fin n → ℝ, ∑ a, (∑ b, C a b * v b) ^ 2 ≤ t * ∑ b, v b ^ 2)
    (hs : ∀ r, s r ^ 2 ≤ l) (hl : 0 ≤ l) (x : Euc κ) (g : Euc (κ × (Fin R × Fin n))) :
    ‖lin s C x g‖ ^ 2 ≤ l * t * ‖x‖ ^ 2 * ‖g‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, norm_sq_slices g, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun r _ => ?_
  simp only [lin_apply, mul_pow, ← mul_sum]
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul (hs r) ((hC _).trans (mul_le_mul_of_nonneg_left ?_ ht)) (by positivity) hl
  rw [mul_sum]
  exact sum_le_sum fun b _ => by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- A matrix stretches no more than its transpose. -/
theorem stretch_of {C : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hC : ∀ v : Fin n → ℝ, ∑ b, (∑ a, C a b * v a) ^ 2 ≤ t * ∑ a, v a ^ 2) (v : Fin n → ℝ) :
    ∑ a, (∑ b, C a b * v b) ^ 2 ≤ t * ∑ b, v b ^ 2 := by
  have := adjoint_le (L := asMap C.transpose) ht (fun x => by
    simpa only [EuclideanSpace.real_norm_sq_eq, asMap_apply, Matrix.transpose_apply] using hC x) (WithLp.toLp 2 v)
  simpa only [asMap_adjoint, Matrix.transpose_transpose, EuclideanSpace.real_norm_sq_eq, asMap_apply] using this

end

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- A vector with no part on the pads. -/
def lift (T : ℕ) (x : Fin M → ℝ) : Euc (Fin M ⊕ Fin T) := WithLp.toLp 2 (Sum.elim x 0)

theorem inner_lift (x y : Fin M → ℝ) : ⟪lift T x, lift T y⟫_ℝ = x ⬝ᵥ y := by
  simp [lift, PiLp.inner_apply, Fintype.sum_sum_type, dotProduct, mul_comm]

theorem norm_lift (x : Fin M → ℝ) : ‖lift T x‖ ^ 2 = x ⬝ᵥ x := by rw [← real_inner_self_eq_norm_sq, inner_lift]

/-- The coalitions that miss one signer each, as a chain with no pads. -/
def chain (ψ : Fin T → Fin M → ℝ) : Masked.Chain T M 0 (Fin T) where
  miss h := {h}
  lack := ψ
  block _ h := h
  level _ := 0
  first := id
  pad _ := 0

theorem padded_chain (ψ : Fin T → Fin M → ℝ) (h : Fin T) : (chain ψ).padded h = lift T (ψ h) := by
  ext (k | k) <;> simp [Masked.Chain.padded, chain, lift]

/-- The model in standard units, with the pieces shifted by the rests. -/
abbrev fr (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) := frame S (chain ψ) fun h => lift T (v h)

/-- The deviation of a hidden vector in deviations of a piece. -/
def scale (S : Model T R n M D) (r : Fin R) : ℝ := S.spread r * √T / S.width r

theorem row_shift (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) (d : D) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))
    (h : Fin T) : row h (((fr S ψ v).B d).adjoint g) = lin (scale S) (S.chal d) (lift T (v h)) g := by
  ext c; rw [lin_apply]; exact adjoint_B S _ _ d g h c

theorem sum_scale (S : Model T R n M D) (τ : ℝ) : (∑ r, scale S r ^ 2) * (n * τ) = T * S.base τ := by
  simp only [scale, Model.base, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg T), sum_mul, mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem scale_le {S : Model T R n M D} {τ w : ℝ} (hτ : 0 < τ) (hb : 0 < S.base τ) (hw : ∀ r, S.weight τ r ≤ w) (r : Fin R) :
    0 < (n : ℝ) ∧ scale S r ^ 2 ≤ w * ∑ r, scale S r ^ 2 := by
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [Model.base] at hb
    · exact_mod_cast h
  refine ⟨hn, le_of_mul_le_mul_right ?_ (mul_pos hn hτ)⟩
  have := (div_le_iff₀ hb).1 (hw r)
  rw [mul_assoc, sum_scale, scale, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg T)]
  refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left this (Nat.cast_nonneg T)).trans_eq (by ring))

/-- Off a rare set of hidden values, resampling single pieces moves the root of the density on a pass little. -/
def Energy : Prop :=
  ∀ (T R n M : ℕ) (D : Type) [MeasurableSpace D] (S : Model T R n M D) (ψ v : Fin T → Fin M → ℝ) (k : Kind) (τ ε w θ : ℝ),
    InClass S ψ v k τ ε w → 1 < θ → ∃ good : Set (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))), MeasurableSet good ∧
      (∀ d, normal _ {g | (d, g) ∉ good} ≤ ENNReal.ofReal (rare k T n w (τ * w / n) θ)) ∧
      ∫⁻ d, ∫⁻ g, good.indicator (fun p => ∑ h, moved (rows _ {h}) fun z => √((fr S ψ v).dens p.1 z p.2)) (d, g)
        ∂normal _ ∂S.data ≤ ENNReal.ofReal (2 * (gap k T (factor v) w (τ * w / n) θ * ε)) * S.pass

end LowerBounds.Reject.Rests
