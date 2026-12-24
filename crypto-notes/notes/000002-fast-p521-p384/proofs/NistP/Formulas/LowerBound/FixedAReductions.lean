import NistP.Formulas.LowerBound.FixedA

/-!
# A fixed coefficient `a`: at least five reductions

In the model of `NistP.Formulas.LowerBound.Sums` (a step is a sum of products under one reduction) let `a` be fixed and
`b` free, so that `X, N, Z` are free variables and `L = 3 X² + a Z⁴`. At scale `1` the targets `X', N', L', N Z` need five
steps, even if all polynomials in `X` and `Z` (such as `L`, `Z²`, `a Z⁴`) are given as inputs (a product with one of
them still costs a step). With so much given five are enough. From
`X, N, L, Z` alone six are needed if `a ≠ 0` (`NistP.Formulas.LowerBound.FixedCurve`).

**The proof.** At `Z = 0` the target `N Z` vanishes, which saves a step. One step gives polynomials of degree at most two
in `N` with a constant at `N²`, and no combination of `X', N', L'` is one. Each further step adds one dimension.

**Not covered.** Other scales, a fixed `b` (one curve), states with further values that involve `N`, unreduced factors,
values handed on unreduced, division.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : XNZ _)
local notation "n" => (X 1 : XNZ _)
local notation "z" => (X 2 : XNZ _)
local notation "T" => (Polynomial.X : Polynomial (Polynomial K))
local notation "t" => (Polynomial.X : Polynomial K)
local notation "κ" => Polynomial.C

/-- All `p(X, Z) + c N`. -/
noncomputable def freeXZ (K : Type*) [Field K] : Submodule K (XNZ K) :=
  LinearMap.range (aeval ![x, z] : MvPolynomial (Fin 2) K →ₐ[K] XNZ K).toLinearMap ⊔ Submodule.span K {n}

theorem nz_notMem_freeXZ : n * z ∉ freeXZ K := fun h => by
  obtain ⟨c, _, ⟨p, rfl⟩, e⟩ := mem_step.1 h
  have key : ∀ r s : K, r * s = c * r + aeval ![0, s] p := fun r s => by
    have := congrArg (aeval ![0, r, s]) e
    rw [AlgHom.toLinearMap_apply, map_add, map_smul, map_mul, ← AlgHom.comp_apply _ _ p, comp_aeval] at this
    convert this using 4
    · simp
    · simp
    · simp
    · ext i; fin_cases i <;> simp
  exact one_ne_zero (by linear_combination key 1 1 - key 0 1 - key 1 0 + key 0 0 : (1 : K) = 0)

/-- All `p(X) + c N`, as polynomials in `N`. -/
private noncomputable def cuspFree (K : Type*) [Field K] : Submodule K (Polynomial (Polynomial K)) :=
  LinearMap.range (Polynomial.CAlgHom : Polynomial K →ₐ[K] _).toLinearMap ⊔ Submodule.span K {Polynomial.X}

private theorem one_step {V : Submodule K (Polynomial (Polynomial K))} (h : ReachSum (cuspFree K) 1 V) :
    ∀ q ∈ V, q.coeff 4 = 0 ∧ ∃ c : K, q.coeff 2 = κ c := by
  obtain ⟨W, w, hW, hw, rfl⟩ := h.succ_inv
  obtain rfl := hW.zero_inv
  have form : ∀ f ∈ cuspFree K, ∃ (p : Polynomial K) (c : K), f = κ (κ c) * T + κ p := fun f hf => by
    obtain ⟨c, _, ⟨p, rfl⟩, rfl⟩ := mem_step.1 hf
    exact ⟨p, c, by simp [Algebra.smul_def]⟩
  have hw' : w.coeff 4 = 0 ∧ ∃ c : K, w.coeff 2 = κ c := by
    refine Submodule.mul_induction_on hw (fun f hf g hg => ?_) ?_
    · obtain ⟨p, c, rfl⟩ := form f hf
      obtain ⟨p', c', rfl⟩ := form g hg
      have e : (κ (κ c) * T + κ p) * (κ (κ c') * T + κ p')
          = κ (κ (c * c')) * T ^ 2 + κ (κ c * p' + κ c' * p) * T ^ 1 + κ (p * p') * T ^ 0 := by
        simp only [map_add, map_mul]; ring
      rw [e]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      exact ⟨by simp, c * c', by simp⟩
    · rintro f g ⟨f₄, c, f₂⟩ ⟨g₄, d, g₂⟩
      exact ⟨by simp [f₄, g₄], c + d, by simp [f₂, g₂]⟩
  intro q hq
  obtain ⟨s, v, hv, rfl⟩ := mem_step.1 hq
  obtain ⟨p, c, rfl⟩ := form v hv
  obtain ⟨w₄, d, w₂⟩ := hw'
  exact ⟨by simp [w₄], s * d,
    by simp [w₂, Polynomial.smul_eq_C_mul]⟩

/-- STATUS: Over any field of characteristic not 2 or 3 and for any fixed `a`, with `X, N, Z` free and
`L = 3 X² + a Z⁴`, the values `X', N', L', ± N Z` of the double at scale 1 need at least five reductions, however many
products are added up before each of them, and even if all polynomials in `X` and `Z` are given as inputs. -/
theorem five_reductions_le_of_fixed_a (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a : K) {l : XNZ K}
    (hl : l = 3 * x ^ 2 + C a * z ^ 4) {V₀ W : Submodule K (XNZ K)} (h₀ : V₀ ≤ freeXZ K) {k : ℕ}
    (h : ReachSum V₀ k W) (hX : dblX x n l ∈ W) (hN : dblN x n l ∈ W) (hL : dblL x n l ∈ W)
    (hZ : n * z ∈ W) : 5 ≤ k := by
  let φ : XNZ K →ₐ[K] Polynomial (Polynomial K) := aeval ![κ t, T, 0]
  have φx : φ x = κ t := by simp [φ]
  have φn : φ n = T := by simp [φ]
  have φz : φ z = 0 := by simp [φ]
  have φl : φ l = κ (3 * t ^ 2) := by simp [hl, φx, φz, map_ofNat]
  obtain ⟨j, V, rfl, hV, hm⟩ := h.map_save φ.toRingHom id (W₀ := cuspFree K) (fun c y => by simp)
    (fun y hy => by
      obtain ⟨c, _, ⟨p, rfl⟩, rfl⟩ := mem_step.1 (h₀ hy)
      refine mem_step.2 ⟨c, φ (aeval ![x, z] p), ⟨aeval ![t, 0] p, ?_⟩, by simp [φn]⟩
      rw [AlgHom.toLinearMap_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
      congr 2
      ext1 i
      fin_cases i <;> simp [φx, φz])
    hZ (fun h => nz_notMem_freeXZ (h₀ h)) (by simp [φz])
  by_contra hk
  obtain ⟨V', hV', le⟩ := hV.pad (j := 1 + 2) (by omega)
  obtain ⟨V₁, h₁, h'⟩ := hV'.split
  obtain ⟨c, hc, hr⟩ := h'.exists_relation (m := 3) (by omega)
    ![φ (dblX x n l), φ (dblN x n l), φ (dblL x n l)] fun i => by
      fin_cases i
      exacts [le (hm _ hX), le (hm _ hN), le (hm _ hL)]
  have e : ∑ i, c i • ![φ (dblX x n l), φ (dblN x n l), φ (dblL x n l)] i
      = κ (κ (c 1) + κ (12 * c 2) * t ^ 2) * T ^ 4
        + κ (κ (-2 * c 0) * t ^ 1 + κ (-18 * c 1) * t ^ 3 + κ (-108 * c 2) * t ^ 5) * T ^ 2
        + κ (κ (9 * c 0) * t ^ 4 + κ (54 * c 1) * t ^ 6 + κ (243 * c 2) * t ^ 8) * T ^ 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dblX, dblN,
      dblL, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, φx, φn, φl, Algebra.smul_def,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  obtain ⟨e₄, d, e₂⟩ := one_step h₁ _ hr
  rw [e] at e₄ e₂
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] at e₄ e₂
  norm_num at e₄ e₂
  have c₁ := congrArg (fun p => p.coeff 0) e₄
  have c₂ := congrArg (fun p => p.coeff 2) e₄
  have c₀ := congrArg (fun p => p.coeff 1) e₂
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  simp [← map_mul, Polynomial.coeff_C, h12, h2] at c₀ c₁ c₂
  exact hc (funext fun i => by fin_cases i <;> assumption)

/-- STATUS: With all polynomials in `X` and `Z` given as inputs, five reductions are enough at scale 1 (`N²`, `N² X`,
`N'`, `L'`, `N Z`; `L²` is given), so this argument cannot give six. -/
theorem five_reductions_of_freeXZ (a : K) {l : XNZ K} (hl : l = 3 * x ^ 2 + C a * z ^ 4) :
    ∃ W, ReachSum (freeXZ K) 5 W ∧ dblX x n l ∈ W ∧ dblN x n l ∈ W ∧ dblL x n l ∈ W ∧ n * z ∈ W := by
  have p : ∀ q : MvPolynomial (Fin 2) K, aeval ![x, z] q ∈ freeXZ K := fun q =>
    Submodule.mem_sup_left ⟨q, rfl⟩
  have old : ∀ {V : Submodule K (XNZ K)} {w v : XNZ K}, v ∈ V → v ∈ V ⊔ Submodule.span K {w} :=
    fun h => Submodule.mem_sup_left h
  have hx : x ∈ freeXZ K := by simpa using p (X 0)
  have hz : z ∈ freeXZ K := by simpa using p (X 1)
  have hn : n ∈ freeXZ K := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hL : l ∈ freeXZ K := by
    convert p (3 * X 0 ^ 2 + C a * X 1 ^ 4) using 1
    simp only [hl, map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, algebraMap_eq]; rfl
  have hLL : l ^ 2 ∈ freeXZ K := by
    convert p ((3 * X 0 ^ 2 + C a * X 1 ^ 4) ^ 2) using 1
    simp only [hl, map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, algebraMap_eq]; rfl
  have s₁ := ReachSum.base.step (Submodule.mul_mem_mul hn hn)
  have s₂ := s₁.step (Submodule.mul_mem_mul (new_mem _ _) (old hx))
  have d : ∀ c : K, l ^ 2 - c • (n * n * x) ∈ freeXZ K ⊔ Submodule.span K {n * n} ⊔ Submodule.span K {n * n * x} :=
    fun c => sub_mem (old (old hLL)) (Submodule.smul_mem _ c (new_mem _ _))
  have s₃ := s₂.step (w := dblN x n l) (by
    convert add_mem (Submodule.smul_mem _ (2 : K) (Submodule.mul_mem_mul (old (old hL)) (d 3)))
      (Submodule.mul_mem_mul (old (new_mem _ _)) (old (new_mem _ _))) using 1
    simp only [dblN, smul_eq_C_mul, map_ofNat]; ring)
  have s₄ := s₃.step (w := dblL x n l) (by
    convert add_mem (Submodule.mul_mem_mul (old (d 3)) (old (d 3)))
      (Submodule.mul_mem_mul (old (old (old hL))) (new_mem _ _)) using 1
    simp only [dblL, smul_eq_C_mul, map_ofNat]; ring)
  refine ⟨_, s₄.step (Submodule.mul_mem_mul (s₄.base_le hn) (s₄.base_le hz)), ?_,
    old (old (new_mem _ _)), old (new_mem _ _), new_mem _ _⟩
  convert old (old (old (d 2))) using 1
  simp only [dblX, smul_eq_C_mul, map_ofNat]; ring

/-- The state `X, N, L, Z` is among the free values. -/
example (a : K) : Submodule.span K {1, x, n, 3 * x ^ 2 + C a * z ^ 4, z} ≤ freeXZ K := by
  have p : ∀ q : MvPolynomial (Fin 2) K, aeval ![x, z] q ∈ freeXZ K := fun q =>
    Submodule.mem_sup_left ⟨q, rfl⟩
  rw [Submodule.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl)
  · simpa using p 1
  · simpa using p (X 0)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · convert p (3 * X 0 ^ 2 + C a * X 1 ^ 4) using 1
    simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, algebraMap_eq]; rfl
  · simpa using p (X 1)

end NistP.LowerBound
