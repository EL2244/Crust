import NistP.Formulas.LowerBound.Forms
import NistP.Formulas.LowerBound.Programs

/-!
# Programs in `X, N, L`

The substitution `X, N, L ↦ T X, T N, T L` turns homogeneous parts into coefficients of powers of
`T`. With it the theorems on forms become statements on programs of three and four products.
-/
namespace NistP.LowerBound

open MvPolynomial

section Targets
variable {R : Type*} [CommRing R]

/-- `X` of the double. -/
def dblX (x n l : R) : R := l ^ 2 - 2 * n ^ 2 * x
/-- `N = 2 Y` of the double (for the denominator `-N Z`). -/
def dblN (x n l : R) : R := 2 * l ^ 3 - 6 * l * n ^ 2 * x + n ^ 4
/-- The tangent's numerator `L = 3 X² + a Z⁴` of the double. -/
def dblL (x n l : R) : R := (l ^ 2 - 3 * n ^ 2 * x) ^ 2 + l * dblN x n l

end Targets

variable {K : Type*} [Field K]

/-- What is free: linear combinations of `1` and the variables. -/
noncomputable def inputs (K : Type*) [Field K] (σ : Type*) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K (insert 1 (Set.range X))

theorem one_mem_inputs {σ : Type*} : (1 : MvPolynomial σ K) ∈ inputs K σ :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem X_mem_inputs {σ : Type*} (i : σ) : (X i : MvPolynomial σ K) ∈ inputs K σ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem C_mem_inputs {σ : Type*} (c : K) : (C c : MvPolynomial σ K) ∈ inputs K σ := by
  simpa [smul_eq_C_mul] using (inputs K σ).smul_mem c one_mem_inputs

local notation "x" => (X 0 : A _)
local notation "n" => (X 1 : A _)
local notation "l" => (X 2 : A _)
local notation "T" => (Polynomial.X : Polynomial (A _))
local notation "κ" => Polynomial.C

/-- The grading by total degree, as a homomorphism to polynomials in `T`. -/
noncomputable def gr : A K →+* Polynomial (A K) :=
  eval₂Hom (Polynomial.C.comp C) fun i => κ (X i) * T

@[simp] theorem gr_C (c : K) : gr (C c) = κ (C c) := by simp [gr]
@[simp] theorem gr_X (i : Fin 3) : gr (X i : A K) = κ (X i) * T := by simp [gr]

theorem gr_smul (c : K) (f : A K) : gr (c • f) = κ (C c) * gr f := by
  rw [smul_eq_C_mul, map_mul, gr_C]

theorem eval_one_gr (f : A K) : (gr f).eval 1 = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem gr_ne_zero {f : A K} (h : f ≠ 0) : gr f ≠ 0 := fun h0 =>
  h (by rw [← eval_one_gr f, h0, Polynomial.eval_zero])

theorem gr_low (f : A K) : (∃ c : K, (gr f).coeff 0 = C c) ∧ IsLin ((gr f).coeff 1) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨⟨c, by simp⟩, by simpa [Polynomial.coeff_C] using IsLin.zero⟩
  | add f g hf hg =>
    obtain ⟨⟨c, hc⟩, hf⟩ := hf
    obtain ⟨⟨d, hd⟩, hg⟩ := hg
    exact ⟨⟨c + d, by simp [hc, hd]⟩, by simpa using hf.add hg⟩
  | mul_X f i hf =>
    obtain ⟨⟨c, hc⟩, -⟩ := hf
    rw [map_mul, gr_X, ← mul_assoc]
    refine ⟨⟨0, by simp⟩, ?_⟩
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hc]
    exact (IsLin.X i).C_mul c

theorem gr_inputs {f : A K} (h : f ∈ inputs K (Fin 3)) :
    ∃ c r, IsLin r ∧ gr f = κ (C c) + κ r * T := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨i, rfl⟩
    · exact ⟨1, 0, .zero, by simp⟩
    · exact ⟨0, X i, .X i, by simp⟩
  | zero => exact ⟨0, 0, .zero, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, r, hr, e⟩ := hf
    obtain ⟨c', r', hr', e'⟩ := hg
    exact ⟨c + c', r + r', hr.add hr', by simp only [map_add, e, e']; ring⟩
  | smul a f _ hf =>
    obtain ⟨c, r, hr, e⟩ := hf
    exact ⟨a * c, C a * r, hr.C_mul a, by simp only [gr_smul, map_mul, e]; ring⟩

/-- The element with the homogeneous parts that `e` lists. -/
noncomputable def El.poly (S : Shape K) (e : El K) : Polynomial (A K) :=
  κ e.a₀ + κ e.a₁ * T + κ (e.a₂ S) * T ^ 2 + κ (e.a₃ S) * T ^ 3 + κ (e.a₄ S) * T ^ 4

/-- Every space reached by two products has a shape. -/
theorem exists_shape {V : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) 2 V) :
    ∃ S : Shape K, ∀ f ∈ V, ∃ e : El K, e.ν = 0 ∧ gr f = e.poly S := by
  obtain ⟨V₁, f, g, h₁, hf, hg, rfl⟩ := h.succ_inv
  obtain ⟨V₀, f₀, g₀, h₀, hf₀, hg₀, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  obtain ⟨c₁, l₁, hl₁, e₁⟩ := gr_inputs hf₀
  obtain ⟨c₂, l₂, hl₂, e₂⟩ := gr_inputs hg₀
  have one : ∀ y ∈ inputs K (Fin 3) ⊔ Submodule.span K {f₀ * g₀},
      ∃ c r a, IsLin r ∧ gr y = κ (C c) + κ r * T + κ (C a * (l₁ * l₂)) * T ^ 2 := by
    intro y hy
    obtain ⟨a, v, hv, rfl⟩ := mem_step.1 hy
    obtain ⟨c, r, hr, e⟩ := gr_inputs hv
    refine ⟨c + a * c₁ * c₂, r + (C (a * c₁) * l₂ + C (a * c₂) * l₁), a,
      hr.add ((hl₂.C_mul _).add (hl₁.C_mul _)), ?_⟩
    simp only [map_add, gr_smul, map_mul, e, e₁, e₂]; ring
  obtain ⟨c, r, a, hr, ef⟩ := one f hf
  obtain ⟨c', r', a', hr', eg⟩ := one g hg
  refine ⟨⟨l₁, l₂, C a' * r + C a * r', r * r', a * a', hl₁, hl₂, (hr.C_mul _).add (hr'.C_mul _),
    hr.homogeneous.mul hr'.homogeneous, fun h0 hs hev => ?_⟩, fun y hy => ?_⟩
  · rcases mul_eq_zero.1 h0 with rfl | rfl
    · have ha : a' ≠ 0 := by rintro rfl; simp at hs
      simp only [map_zero, zero_mul, add_zero, map_mul, ev_C] at hev
      rw [map_mul, (mul_eq_zero.1 hev).resolve_left ha, zero_mul]
    · have ha : a ≠ 0 := by rintro rfl; simp at hs
      simp only [map_zero, zero_mul, zero_add, map_mul, ev_C] at hev
      rw [map_mul, (mul_eq_zero.1 hev).resolve_left ha, mul_zero]
  · obtain ⟨μ, v, hv, rfl⟩ := mem_step.1 hy
    obtain ⟨d, t, b, ht, e⟩ := one v hv
    refine ⟨⟨d + μ * c * c', t + (C (μ * c) * r' + C (μ * c') * r),
      ht.add ((hr'.C_mul _).add (hr.C_mul _)), b + μ * (c * a' + c' * a), μ, 0⟩, rfl, ?_⟩
    simp only [El.poly, El.a₀, El.a₂, El.a₃, El.a₄, Shape.q, map_add, map_sub, gr_smul, map_mul,
      map_pow, map_zero, map_ofNat, e, ef, eg]
    ring

theorem gr_dblX : gr (dblX x n l : A K) = κ (l ^ 2) * T ^ 2 + κ (-2 * n ^ 2 * x) * T ^ 3 := by
  simp only [dblX, map_sub, map_mul, map_pow, map_neg, map_ofNat, gr_X]; ring

theorem gr_dblN : gr (dblN x n l : A K)
    = κ (2 * l ^ 3) * T ^ 3 + κ (n ^ 2 * (n ^ 2 - 6 * l * x)) * T ^ 4 := by
  simp only [dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, gr_X]; ring

theorem gr_dblL : gr (dblL x n l : A K) = κ (3 * l ^ 4) * T ^ 4
    + κ (l * n ^ 4 - 12 * l ^ 2 * n ^ 2 * x) * T ^ 5 + κ (9 * n ^ 4 * x ^ 2) * T ^ 6 := by
  simp only [dblL, dblN, map_add, map_sub, map_mul, map_pow, map_ofNat, gr_X]; ring

theorem shape_with_X {V : Submodule K (A K)} {S : Shape K}
    (h : ∀ f ∈ V, ∃ e : El K, e.ν = 0 ∧ gr f = e.poly S) :
    ∀ f ∈ V ⊔ Submodule.span K {dblX x n l}, ∃ e : El K, gr f = e.poly S := by
  intro f hf
  obtain ⟨ν, v, hv, rfl⟩ := mem_step.1 hf
  obtain ⟨e, h0, he⟩ := h v hv
  refine ⟨{ e with ν := ν }, ?_⟩
  simp only [El.poly, El.a₀, El.a₂, El.a₃, El.a₄, map_add, map_sub, gr_smul, gr_dblX, map_mul,
    map_pow, map_neg, map_zero, map_ofNat, he, h0]
  ring

/-- The coefficients of `a b + v`. -/
theorem coeff_mul_add (S : Shape K) (a b v : El K) {t : Polynomial (A K)}
    (h : a.poly S * b.poly S + v.poly S = t) :
    t.natDegree ≤ 8 ∧ a.a₄ S * b.a₄ S = t.coeff 8 ∧
    a.a₄ S * b.a₃ S + a.a₃ S * b.a₄ S = t.coeff 7 ∧
    a.a₄ S * b.a₂ S + a.a₃ S * b.a₃ S + a.a₂ S * b.a₄ S = t.coeff 6 ∧
    a.a₄ S * b.a₁ + a.a₃ S * b.a₂ S + a.a₂ S * b.a₃ S + a.a₁ * b.a₄ S = t.coeff 5 ∧
    a.a₄ S * b.a₀ + a.a₃ S * b.a₁ + a.a₂ S * b.a₂ S + a.a₁ * b.a₃ S + a.a₀ * b.a₄ S + v.a₄ S
      = t.coeff 4 ∧
    a.a₃ S * b.a₀ + a.a₂ S * b.a₁ + a.a₁ * b.a₂ S + a.a₀ * b.a₃ S + v.a₃ S = t.coeff 3 := by
  simp only [El.poly] at h
  generalize a.a₀ = a0, a.a₁ = a1, a.a₂ S = a2, a.a₃ S = a3, a.a₄ S = a4, b.a₀ = b0, b.a₁ = b1,
    b.a₂ S = b2, b.a₃ S = b3, b.a₄ S = b4, v.a₀ = v0, v.a₁ = v1, v.a₂ S = v2, v.a₃ S = v3,
    v.a₄ S = v4 at h ⊢
  have e : t = κ (a0 * b0 + v0) * T ^ 0 + κ (a1 * b0 + a0 * b1 + v1) * T ^ 1
      + κ (a2 * b0 + a1 * b1 + a0 * b2 + v2) * T ^ 2
      + κ (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3 + v3) * T ^ 3
      + κ (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3 + a0 * b4 + v4) * T ^ 4
      + κ (a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4) * T ^ 5
      + κ (a4 * b2 + a3 * b3 + a2 * b4) * T ^ 6 + κ (a4 * b3 + a3 * b4) * T ^ 7
      + κ (a4 * b4) * T ^ 8 := by
    rw [← h]; simp only [map_add, map_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [e]; compute_degree
  · rw [e]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

/-- Two products, `X'` for free and one more product give neither `N'` nor `L'` nor a
combination of them. -/
theorem not_N_L {V : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) 2 V) {f g v : A K}
    (hf : f ∈ V ⊔ Submodule.span K {dblX x n l}) (hg : g ∈ V ⊔ Submodule.span K {dblX x n l})
    (hv : v ∈ V ⊔ Submodule.span K {dblX x n l}) {c α β γ : K}
    (e : γ • dblX x n l + α • dblN x n l + β • dblL x n l = c • (f * g) + v) : α = 0 ∧ β = 0 := by
  obtain ⟨S, hS⟩ := exists_shape h
  have hW := shape_with_X hS
  have hX : dblX x n l ∈ V ⊔ Submodule.span K {(dblX x n l : A K)} :=
    mem_step.2 ⟨1, 0, V.zero_mem, by simp⟩
  obtain ⟨b, hb⟩ := hW g hg
  have scale : ∀ k : K, ∃ a w : El K, a.poly S * b.poly S + w.poly S
      = gr ((k * α) • dblN x n l + (k * β) • dblL x n l) := fun k => by
    obtain ⟨a, ha⟩ := hW _ (Submodule.smul_mem _ (k * c) hf)
    obtain ⟨w, hw⟩ := hW _ (Submodule.smul_mem _ k
      (Submodule.sub_mem _ hv (Submodule.smul_mem _ γ hX)))
    refine ⟨a, w, ?_⟩
    rw [← ha, ← hb, ← hw, ← map_mul, ← map_add]
    congr 1
    simp only [smul_eq_C_mul, map_mul] at e ⊢
    linear_combination -C k * e
  have hβ : β = 0 := by
    by_contra hβ
    obtain ⟨a, w, e'⟩ := scale β⁻¹
    rw [inv_mul_cancel₀ hβ, one_smul, map_add, gr_smul, gr_dblN, gr_dblL] at e'
    obtain ⟨-, e8, e7, e6, e5, -, -⟩ := coeff_mul_add S a b w e'
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at e8 e7 e6 e5
    norm_num at e8 e7 e6 e5
    exact no_L h2 h3 S a b (mul_eq_zero.2 e8) e7 e6 e5
  refine ⟨?_, hβ⟩
  by_contra hα
  obtain ⟨a, w, e'⟩ := scale α⁻¹
  rw [inv_mul_cancel₀ hα, one_smul, hβ, mul_zero, zero_smul, add_zero, gr_dblN] at e'
  obtain ⟨-, e8, e7, e6, e5, e4, e3⟩ := coeff_mul_add S a b w e'
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    at e8 e7 e6 e5 e4 e3
  norm_num at e8 e7 e6 e5 e4 e3
  exact no_N h2 h3 S a b w (mul_eq_zero.2 e8) e7 e6 e5 e4 e3

omit h3 in
theorem not_X {V : Submodule K (A K)} (h : Reach (inputs K (Fin 3)) 2 V) : dblX x n l ∉ V := by
  intro hX
  obtain ⟨S, hS⟩ := exists_shape h
  obtain ⟨e, h0, he⟩ := hS _ hX
  rw [gr_dblX, El.poly] at he
  have e4 := congrArg (fun p => p.coeff 4) he
  have e3 := congrArg (fun p => p.coeff 3) he
  have e2 := congrArg (fun p => p.coeff 2) he
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X] at e4 e3 e2
  norm_num at e4 e3 e2
  exact no_X h2 S e h0 e4.symm (by linear_combination -e3) e2.symm

end NistP.LowerBound
