import NistP.Formulas.LowerBound.FixedA

/-!
# Top forms for the weights of `X, N, Z`

The substitution `X, N, Z ↦ T², u T³, ζ T` turns the part of weight `d` of a polynomial, for the weights 2, 3, 1, into the
coefficient of `T ^ d`, a polynomial in `u` over `K[ζ]`. At `ζ = 0` (the map `ρ`) most top forms become monomials in `u`.
The results are in `NistP.Formulas.LowerBound.FixedASeven`.
-/
namespace NistP.LowerBound.TopForms

open Polynomial

variable {K : Type*} [Field K]

/-- Forms: polynomials in `u` over `K[ζ]`. -/
abbrev S (K : Type*) [Field K] := K[X][X]

/-- `X, N, Z ↦ T², u T³, ζ T`. -/
noncomputable def G : XNZ K →ₐ[K] (S K)[X] := 
  MvPolynomial.aeval (![X ^ 2, C X * X ^ 3, C (C X) * X] : Fin 3 → (S K)[X])

/-- `ζ ↦ 0`. -/
noncomputable def ρ : S K →+* K[X] := mapRingHom (evalRingHom 0)

theorem ρ_coeff (s : S K) (j : ℕ) : (ρ s).coeff j = (s.coeff j).eval 0 := by simp [ρ]

theorem ρ_smul (c : K) (s : S K) : ρ (c • s) = C c * ρ s := by
  ext j; simp [ρ_coeff]

/-- What the coefficients of an image under `G` look like. -/
def Good (f : (S K)[X]) : Prop :=
  (∀ d j, d < 3 * j → (f.coeff d).coeff j = 0) ∧ (∀ d j, j % 2 ≠ d % 2 → (ρ (f.coeff d)).coeff j = 0) ∧
    ∃ c : K, f.coeff 0 = C (C c)

theorem good_G (r : XNZ K) : Good (G r) := by
  induction r using MvPolynomial.induction_on' with
  | monomial m c =>
    have e : G (MvPolynomial.monomial m c)
        = C (C (C c * X ^ m 2) * X ^ m 1) * X ^ (2 * m 0 + 3 * m 1 + m 2) := by
      rw [G, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]
      ring
    rw [e]
    refine ⟨fun d j h => ?_, fun d j h => ?_, ?_⟩
    · rw [coeff_C_mul_X_pow]
      split_ifs with hd
      · rw [coeff_C_mul_X_pow, if_neg (by omega)]
      · simp
    · rw [coeff_C_mul_X_pow]
      split_ifs with hd
      · rw [ρ_coeff, coeff_C_mul_X_pow]
        split_ifs with hj
        · have : m 2 ≠ 0 := by omega
          simp [this]
        · simp
      · simp
    · rw [coeff_C_mul_X_pow]
      split_ifs with hd
      · have h1 : m 1 = 0 := by omega
        have h2 : m 2 = 0 := by omega
        exact ⟨c, by simp [h1, h2]⟩
      · exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp.2.2
    obtain ⟨c', hc'⟩ := hq.2.2
    rw [map_add]
    exact ⟨fun d j h => by simp [hp.1 d j h, hq.1 d j h], fun d j h => by simp [hp.2.1 d j h, hq.2.1 d j h],
      c + c', by simp [hc, hc']⟩

/-- The images under `G`. -/
noncomputable def Im (K : Type*) [Field K] : Subalgebra K (S K)[X] := (G (K := K)).range

theorem good {f : (S K)[X]} (h : f ∈ Im K) : Good f := by
  obtain ⟨r, rfl⟩ := h; exact good_G r

/-- The images of weight at most four. -/
noncomputable def Low (K : Type*) [Field K] : Submodule K (S K)[X] where
  carrier := {f | f ∈ Im K ∧ f.natDegree ≤ 4}
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, (natDegree_add_le _ _).trans (max_le h.2 h'.2)⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun c _ h => ⟨Subalgebra.smul_mem _ h.1 c, (natDegree_smul_le c _).trans h.2⟩

theorem one_mem_Low : (1 : (S K)[X]) ∈ Low K := ⟨one_mem _, by simp⟩

theorem natDegree_coeff {f : (S K)[X]} (h : f ∈ Im K) (d : ℕ) : 3 * (f.coeff d).natDegree ≤ d := by
  by_cases h0 : f.coeff d = 0
  · simp [h0]
  · by_contra hd
    exact (leadingCoeff_ne_zero.2 h0) ((good h).1 d _ (by omega))

/-- A monomial in `u`. -/
def Mono (r : K[X]) : Prop := ∃ c j, r = monomial j c

theorem Mono.zero : Mono (0 : K[X]) := ⟨0, 0, by simp⟩

theorem Mono.C (c : K) : Mono (C c) := ⟨c, 0, by simp⟩

theorem Mono.mul {r s : K[X]} (hr : Mono r) (hs : Mono s) : Mono (r * s) := by
  obtain ⟨c, j, rfl⟩ := hr
  obtain ⟨c', j', rfl⟩ := hs
  exact ⟨_, _, monomial_mul_monomial ..⟩

theorem ρ_eq {f : (S K)[X]} (h : f ∈ Im K) {d : ℕ} (hd : d ≤ 5 ∨ d = 7) :
    ∃ c, ρ (f.coeff d) = monomial (d % 2) c := by
  refine ⟨(ρ (f.coeff d)).coeff (d % 2), ?_⟩
  ext j
  rw [coeff_monomial]
  split_ifs with hj
  · rw [hj]
  · by_cases hp : j % 2 = d % 2
    · rw [ρ_coeff, (good h).1 d j (by omega), eval_zero]
    · exact (good h).2.1 d j hp

theorem mono_of_le {f : (S K)[X]} (h : f ∈ Im K) {d : ℕ} (hd : d ≤ 5 ∨ d = 7) : Mono (ρ (f.coeff d)) := by
  obtain ⟨c, e⟩ := ρ_eq h hd; exact ⟨c, _, e⟩

theorem ρ_even {f : (S K)[X]} (h : f ∈ Im K) {d : ℕ} (hd : d = 0 ∨ d = 2 ∨ d = 4) :
    ∃ c, ρ (f.coeff d) = C c := by
  obtain ⟨c, e⟩ := ρ_eq h (d := d) (by omega)
  exact ⟨c, by rw [e, show d % 2 = 0 by omega, monomial_zero_left]⟩

theorem ρ_one {f : (S K)[X]} (h : f ∈ Im K) : ρ (f.coeff 1) = 0 := by
  ext j
  by_cases hp : j % 2 = 1 % 2
  · rw [ρ_coeff, (good h).1 1 j (by omega), eval_zero, coeff_zero]
  · exact (good h).2.1 1 j hp

theorem Low.mono {f : (S K)[X]} (h : f ∈ Low K) : Mono (ρ f.leadingCoeff) :=
  mono_of_le h.1 (.inl (h.2.trans (by norm_num)))

/-- If the top forms of the factors are monomials at `ζ = 0`, so is every coefficient of the product from its degree on. -/
theorem mono_mul {f g : (S K)[X]} (hf : Mono (ρ f.leadingCoeff)) (hg : Mono (ρ g.leadingCoeff)) {d : ℕ}
    (hd : (f * g).natDegree ≤ d) : Mono (ρ ((f * g).coeff d)) := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [coeff_natDegree, leadingCoeff_mul, map_mul]; exact hf.mul hg
  · rw [coeff_eq_zero_of_natDegree_lt hd, map_zero]; exact .zero

/-- A polynomial with terms at `1, u², u⁴`. -/
def Three (r : K[X]) : Prop := r.coeff 0 ≠ 0 ∧ r.coeff 2 ≠ 0 ∧ r.coeff 4 ≠ 0

theorem Three.not_add {r s : K[X]} (hr : Mono r) (hs : Mono s) : ¬Three (r + s) := by
  obtain ⟨c, j, rfl⟩ := hr
  obtain ⟨c', j', rfl⟩ := hs
  rintro ⟨h₀, h₂, h₄⟩
  simp only [coeff_add, coeff_monomial] at h₀ h₂ h₄
  split_ifs at h₀ h₂ h₄ <;> first | omega | simp_all

theorem Three.not_mono {r : K[X]} (hr : Mono r) : ¬Three r := by
  simpa using Three.not_add hr .zero

/-- Sums of products of two values of weight at most four have these properties. -/
noncomputable def Quad (K : Type*) [Field K] : Submodule K (S K)[X] where
  carrier := {f | f.natDegree ≤ 8 ∧ ∃ c, ρ (f.coeff 8) = C c}
  add_mem' := fun ⟨h, c, e⟩ ⟨h', c', e'⟩ =>
    ⟨(natDegree_add_le _ _).trans (max_le h h'), c + c', by simp [e, e']⟩
  zero_mem' := ⟨by simp, 0, by simp⟩
  smul_mem' := fun s _ ⟨h, c, e⟩ => ⟨(natDegree_smul_le s _).trans h, s * c, by simp [ρ_smul, e]⟩

theorem coeff_eight {f g : (S K)[X]} (hf : f ∈ Low K) (hg : g ∈ Low K) :
    (f * g).coeff 8 = f.coeff 4 * g.coeff 4 := coeff_mul_add_eq_of_natDegree_le hf.2 hg.2

theorem mul_mem_Quad {f g : (S K)[X]} (hf : f ∈ Low K) (hg : g ∈ Low K) : f * g ∈ Quad K := by
  obtain ⟨c, e⟩ := ρ_even hf.1 (d := 4) (by omega)
  obtain ⟨c', e'⟩ := ρ_even hg.1 (d := 4) (by omega)
  exact ⟨natDegree_mul_le.trans (add_le_add hf.2 hg.2), c * c', by rw [coeff_eight hf hg, map_mul, e, e', C_mul]⟩

theorem Low.quad {f : (S K)[X]} (hf : f ∈ Low K) : f ∈ Quad K := by
  simpa using mul_mem_Quad hf one_mem_Low

theorem coeff_six {f g : (S K)[X]} (hf : f ∈ Low K) (hg : g ∈ Low K) (f₄ : ρ (f.coeff 4) = 0)
    (g₄ : ρ (g.coeff 4) = 0) : ∃ c, ρ ((f * g).coeff 6) = monomial 2 c := by
  obtain ⟨c, e⟩ := ρ_eq hf.1 (d := 3) (by omega)
  obtain ⟨c', e'⟩ := ρ_eq hg.1 (d := 3) (by omega)
  have z : ∀ {f : (S K)[X]}, f ∈ Low K → ∀ d, 4 < d → f.coeff d = 0 := fun h d hd =>
    coeff_eq_zero_of_natDegree_lt (h.2.trans_lt hd)
  refine ⟨c * c', ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, z hf 5, z hf 6, z hg 5, z hg 6, f₄, g₄, e, e', monomial_mul_monomial]

/-- A member of a step is a product of two values of positive weight, or zero, and an older value. -/
theorem step_form {V : Submodule K (S K)[X]} (hV : ∀ y ∈ V, y ∈ Im K) {f g y : (S K)[X]} (hf : f ∈ V) (hg : g ∈ V)
    (hy : y ∈ V ⊔ Submodule.span K {f * g}) : ∃ f' ∈ V, ∃ g' ∈ V, ∃ w ∈ V, y = f' * g' + w ∧
      (f' * g' = 0 ∨ 1 ≤ f'.natDegree ∧ 1 ≤ g'.natDegree ∧ (f' * g').natDegree = f'.natDegree + g'.natDegree) := by
  obtain ⟨c, v, hv, rfl⟩ := (mem_step (K := K) (A := (S K)[X])).1 hy
  have const : ∀ {f g : (S K)[X]}, f ∈ V → g ∈ V → f.natDegree = 0 → f * g ∈ V := fun {f g} hf hg h => by
    obtain ⟨s, hs⟩ := (good (hV f hf)).2.2
    rw [eq_C_of_natDegree_eq_zero h, hs]
    convert V.smul_mem s hg using 1
    rw [Algebra.smul_def]; rfl
  by_cases h : c = 0 ∨ f.natDegree = 0 ∨ g.natDegree = 0
  · refine ⟨0, zero_mem _, 0, zero_mem _, c • (f * g) + v, add_mem ?_ hv, by simp, .inl (by simp)⟩
    rcases h with rfl | h | h
    · simp
    · exact V.smul_mem c (const hf hg h)
    · exact V.smul_mem c (mul_comm g f ▸ const hg hf h)
  · push Not at h
    have e : (c • f).natDegree = f.natDegree := natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero h.1)
    have f0 : c • f ≠ 0 := fun h0 => h.2.1 (by rw [← e, h0, natDegree_zero])
    have g0 : g ≠ 0 := fun h0 => h.2.2 (by rw [h0, natDegree_zero])
    exact ⟨c • f, V.smul_mem c hf, g, hg, v, hv, by rw [smul_mul_assoc],
      .inr ⟨by omega, by omega, natDegree_mul f0 g0⟩⟩

/-! ## The top forms of the targets -/

/-- `L = 3 X² + a Z⁴` as a form. -/
noncomputable def fL (a : K) : S K := C (3 + C a * X ^ 4)
/-- `X'` as a form. -/
noncomputable def fX (a : K) : S K := dblX 1 X (fL a)
/-- `N'` as a form. -/
noncomputable def fN (a : K) : S K := dblN 1 X (fL a)
/-- `L'` as a form. -/
noncomputable def fL' (a : K) : S K := dblL 1 X (fL a)

theorem ρ_fL (a : K) : ρ (fL a) = 3 := by simp [ρ, fL, map_ofNat]
theorem ρ_X : ρ (X : S K) = X := by simp [ρ]

theorem ρ_fX (a : K) : ρ (fX a) = C 9 + C (-2) * X ^ 2 := by
  simp only [fX, dblX, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, ρ_fL, ρ_X]; ring

theorem ρ_fN (a : K) : ρ (fN a) = C 54 + C (-18) * X ^ 2 + C 1 * X ^ 4 := by
  simp only [fN, dblN, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, ρ_fL, ρ_X]; ring

theorem ρ_fL' (a : K) : ρ (fL' a) = C 243 + C (-108) * X ^ 2 + C 12 * X ^ 4 := by
  simp only [fL', dblL, dblN, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, ρ_fL, ρ_X]; ring

theorem fL'_eq (a : K) : fL' a = 3 * fX a ^ 2 + C (C a * X ^ 4) * X ^ 4 := by
  simp only [fL', fX, fL, dblL, dblN, dblX, map_add, map_ofNat]; ring

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a : K}
include h2 h3

theorem ne_zero_of_eq {c : K} (i j : ℕ) (h : c = 2 ^ i * 3 ^ j) : c ≠ 0 :=
  h ▸ mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)

theorem three_fN {β : K} (hβ : β ≠ 0) : Three (ρ (β • fN a)) := by
  have := ne_zero_of_eq h2 h3 (c := 54) 1 3 (by norm_num)
  have := ne_zero_of_eq h2 h3 (c := 18) 1 2 (by norm_num)
  simp [Three, ρ_smul, ρ_fN, coeff_X_pow, coeff_C, *]

theorem three_fL' {β : K} (hβ : β ≠ 0) : Three (ρ (β • fL' a)) := by
  have := ne_zero_of_eq h2 h3 (c := 243) 0 5 (by norm_num)
  have := ne_zero_of_eq h2 h3 (c := 108) 2 3 (by norm_num)
  have := ne_zero_of_eq h2 h3 (c := 12) 2 1 (by norm_num)
  simp [Three, ρ_smul, ρ_fL', coeff_X_pow, coeff_C, *]

theorem not_mono_fX {s : K} (hs : s ≠ 0) : ¬Mono (ρ (s • fX a)) := by
  have := ne_zero_of_eq h2 h3 (c := 9) 0 2 (by norm_num)
  rintro ⟨c, j, e⟩
  have e₀ := congrArg (·.coeff 0) e
  have e₂ := congrArg (·.coeff 2) e
  simp only [ρ_smul, ρ_fX, coeff_C_mul, coeff_add, coeff_X_pow, coeff_C, coeff_monomial] at e₀ e₂
  split_ifs at e₀ e₂ <;> first | omega | simp_all

omit h2 h3 in
theorem eq_quadratic {R : Type*} [CommRing R] {t : R[X]} (h : t.natDegree ≤ 2) :
    t = C (t.coeff 2) * X ^ 2 + C (t.coeff 1) * X + C (t.coeff 0) := by
  conv_lhs => rw [t.as_sum_range' 3 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]; ring

omit h2 h3 in
theorem quartic_eq {R : Type*} [CommRing R] {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : R}
    (h : C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4
      = C b₀ + C b₁ * X + C b₂ * X ^ 2 + C b₃ * X ^ 3 + C b₄ * X ^ 4) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have e := fun i => congrArg (·.coeff i) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at e
  exact ⟨by simpa using e 0, by simpa using e 1, by simpa using e 2, by simpa using e 3, by simpa using e 4⟩

theorem not_square (ha : a ≠ 0) {β : K} (hβ : β ≠ 0) (r : K[X]) :
    r ^ 2 ≠ C (4 * β ^ 2) * ((3 + C a * X ^ 4) ^ 2 * (3 - 2 * (C a * X ^ 4))) := fun h => by
  have h' : r * r = C (108 * β ^ 2) + C (-36 * β ^ 2 * a ^ 2) * X ^ 8 + C (-8 * β ^ 2 * a ^ 3) * X ^ 12 := by
    rw [← sq, h]; simp only [map_mul, map_pow, map_neg, map_ofNat]; ring
  have top : -8 * β ^ 2 * a ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero
    (neg_ne_zero.2 (ne_zero_of_eq h2 h3 3 0 (by norm_num))) (pow_ne_zero _ hβ)) (pow_ne_zero _ ha)
  have d : (r * r).natDegree = 12 := by rw [h']; compute_degree!; exact ⟨⟨ne_zero_of_eq h2 h3 3 0 (by norm_num), hβ⟩, ha⟩
  have r0 : r ≠ 0 := by rintro rfl; simp at d
  rw [natDegree_mul r0 r0] at d
  have z : ∀ i, 6 < i → r.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)
  have e := fun i => congrArg (·.coeff i) h'
  have e₀ := e 0; have e₁ := e 1; have e₂ := e 2; have e₃ := e 3; have e₄ := e 4; have e₅ := e 5; have e₆ := e 6
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero] at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  norm_num at e₀ e₁ e₂ e₃ e₄ e₅ e₆
  have c₀ : 2 * r.coeff 0 ≠ 0 := mul_ne_zero h2 fun h0 => mul_ne_zero
    (ne_zero_of_eq h2 h3 (c := 108) 2 3 (by norm_num)) (pow_ne_zero 2 hβ) (by rw [← e₀, h0, mul_zero])
  have c₁ : r.coeff 1 = 0 := mul_left_cancel₀ c₀ (by linear_combination e₁)
  have c₂ : r.coeff 2 = 0 := mul_left_cancel₀ c₀ (by rw [c₁] at e₂; linear_combination e₂)
  have c₃ : r.coeff 3 = 0 := mul_left_cancel₀ c₀ (by rw [c₁, c₂] at e₃; linear_combination e₃)
  have c₄ : r.coeff 4 = 0 := mul_left_cancel₀ c₀ (by rw [c₁, c₂] at e₄; linear_combination e₄)
  have c₅ : r.coeff 5 = 0 := mul_left_cancel₀ c₀ (by rw [c₁, c₂] at e₅; linear_combination e₅)
  have c₆ : r.coeff 6 = 0 := mul_left_cancel₀ c₀ (by rw [c₁, c₂, c₃] at e₆; linear_combination e₆)
  exact leadingCoeff_ne_zero.2 r0 (by rw [leadingCoeff, show r.natDegree = 6 by omega, c₆])

/-- `N'` is no product of two forms of positive weight. -/
theorem fN_ne_mul (ha : a ≠ 0) {β : K} (hβ : β ≠ 0) {f g : (S K)[X]} (hf : f ∈ Im K) (hg : g ∈ Im K)
    (f₁ : 1 ≤ f.natDegree) (g₁ : 1 ≤ g.natDegree) (hd : f.natDegree + g.natDegree = 12) :
    f.leadingCoeff * g.leadingCoeff ≠ β • fN a := fun h => by
  obtain ⟨L, hL⟩ : ∃ L : K[X], L = 3 + C a * X ^ 4 := ⟨_, rfl⟩
  have eN : β • fN a = C (C β * (2 * L ^ 3)) + C 0 * X + C (C β * (-6 * L)) * X ^ 2 + C 0 * X ^ 3
      + C (C β) * X ^ 4 := by
    rw [Algebra.smul_def, fN, fL, ← hL, dblN]
    simp only [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, map_neg,
      map_ofNat, map_zero]
    ring
  have d₄ : (β • fN a).natDegree = 4 := by rw [eN]; compute_degree!
  have ne : f.leadingCoeff * g.leadingCoeff ≠ 0 := by rw [h]; intro h0; simp [h0] at d₄
  rw [← h, natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at d₄
  have df := natDegree_coeff hf f.natDegree
  have dg := natDegree_coeff hg g.natDegree
  rw [coeff_natDegree] at df dg
  have odd : ∀ {f g : (S K)[X]}, f ∈ Im K → f.natDegree = 3 → f.leadingCoeff * g.leadingCoeff ≠ β • fN a :=
    fun {f g} hf d h => by
      obtain ⟨c, e⟩ := ρ_eq hf (d := 3) (by omega)
      refine (three_fN h2 h3 (a := a) hβ).1 ?_
      rw [← h, map_mul, leadingCoeff, d, e]; simp
  by_cases h₃ : f.natDegree = 3
  · exact odd hf h₃ h
  by_cases h₉ : g.natDegree = 3
  · exact odd hg h₉ (mul_comm f.leadingCoeff _ ▸ h)
  have p₁ : (f.leadingCoeff.coeff 1).eval 0 = 0 := by
    rw [← ρ_coeff]; exact (good hf).2.1 _ 1 (by omega)
  rw [eq_quadratic (t := f.leadingCoeff) (by omega), eq_quadratic (t := g.leadingCoeff) (by omega), eN] at h
  generalize f.leadingCoeff.coeff 0 = t₀, f.leadingCoeff.coeff 1 = t₁, f.leadingCoeff.coeff 2 = t₂,
    g.leadingCoeff.coeff 0 = s₀, g.leadingCoeff.coeff 1 = s₁, g.leadingCoeff.coeff 2 = s₂ at h p₁
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := quartic_eq (a₀ := t₀ * s₀) (a₁ := t₁ * s₀ + t₀ * s₁)
    (a₂ := t₂ * s₀ + t₁ * s₁ + t₀ * s₂) (a₃ := t₂ * s₁ + t₁ * s₂) (a₄ := t₂ * s₂)
    (Eq.trans (by simp only [map_add, map_mul]; ring) h)
  have k : t₁ * s₂ * (s₀ * t₂ - t₀ * s₂) = 0 := by linear_combination t₂ * s₂ * e₁ - t₀ * s₂ * e₃
  have sum : C β * (t₀ * s₂ + s₀ * t₂) - (t₁ * s₂) ^ 2 = C β * (C β * (-6 * L)) := by
    linear_combination C β * e₂ - t₁ * s₂ * e₃ + t₁ * s₁ * e₄
  have prod : t₀ * s₂ * (s₀ * t₂) = C β * (C β * (2 * L ^ 3)) := by
    linear_combination t₂ * s₂ * e₀ + C β * (2 * L ^ 3) * e₄
  rcases mul_eq_zero.1 k with k | k
  · rw [k] at sum
    have s' : t₀ * s₂ + s₀ * t₂ = C β * (-6 * L) :=
      mul_left_cancel₀ (C_ne_zero.2 hβ) (by linear_combination sum)
    refine not_square h2 h3 ha hβ (t₀ * s₂ - s₀ * t₂) ?_
    have : (3 : K[X]) - 2 * (C a * X ^ 4) = 9 - 2 * L := by rw [hL]; ring
    rw [this, ← hL]
    simp only [map_mul, map_pow, map_ofNat]
    linear_combination (t₀ * s₂ + s₀ * t₂ + C β * (-6 * L)) * s' - 4 * prod
  · rw [sub_eq_zero.1 k] at sum prod
    have L₀ : L.eval 0 = 3 := by simp [hL]
    have s₀' := congrArg (eval 0) sum
    have p₀ := congrArg (eval 0) prod
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_neg, eval_ofNat, p₁, L₀] at s₀' p₀
    generalize eval 0 t₀ * eval 0 s₂ = A at s₀' p₀
    have hA : A = -9 * β := mul_left_cancel₀ (mul_ne_zero h2 hβ) (by linear_combination s₀')
    exact mul_ne_zero (ne_zero_of_eq h2 h3 (c := 27) 0 3 (by norm_num)) (pow_ne_zero 2 hβ)
      (by rw [hA] at p₀; linear_combination p₀)

/-- If `L'` is a product of two combinations of `X'` and a form `h`, then `h` is `N²` times a form in `X, Z`. -/
theorem fL'_eq_mul (ha : a ≠ 0) {γ α β α' β' : K} (hγ : γ ≠ 0) {h : S K} (hd : h.natDegree ≤ 2)
    (hm : Mono (ρ h)) (e : (α • fX a + β • h) * (α' • fX a + β' • h) = γ • fL' a) :
    ρ h = 0 ∧ h ≠ 0 ∧ h.coeff 0 = 0 ∧ h.coeff 1 = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : K[X], L = 3 + C a * X ^ 4 := ⟨_, rfl⟩
  have L₀ : L.eval 0 = 3 := by simp [hL]
  have eX : fX a = C (L ^ 2) - 2 * X ^ 2 := by simp [fX, fL, dblX, hL]
  have sm : ∀ (c : K) (s : S K), c • s = C (C c) * s := fun c s => by rw [Algebra.smul_def]; rfl
  have hρ : ∀ j, (h.coeff j).eval 0 = (ρ h).coeff j := fun j => (ρ_coeff h j).symm
  have hq := eq_quadratic hd
  rw [fL'_eq, eX, hq, sm, sm, sm, sm, sm] at e
  generalize hh₀ : h.coeff 0 = h₀ at e
  generalize hh₁ : h.coeff 1 = h₁ at e
  generalize hh₂ : h.coeff 2 = h₂ at e
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = α * α' - 3 * γ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = α * β' + α' * β := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * β' := ⟨_, rfl⟩
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := quartic_eq (a₀ := C κ * L ^ 4 + C σ * L ^ 2 * h₀ + C τ * h₀ ^ 2)
    (a₁ := C σ * L ^ 2 * h₁ + 2 * C τ * h₀ * h₁)
    (a₂ := -4 * C κ * L ^ 2 + C σ * (L ^ 2 * h₂ - 2 * h₀) + C τ * (h₁ ^ 2 + 2 * h₀ * h₂))
    (a₃ := -2 * C σ * h₁ + 2 * C τ * h₁ * h₂) (a₄ := 4 * C κ - 2 * C σ * h₂ + C τ * h₂ ^ 2)
    (b₀ := 0) (b₁ := 0) (b₂ := 0) (b₃ := 0) (b₄ := C γ * (C a * X ^ 4)) (by
      simp only [hκ, hσ, hτ, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at e ⊢
      linear_combination e)
  have top : C γ * (C a * X ^ 4) ≠ (0 : K[X]) :=
    mul_ne_zero (C_ne_zero.2 hγ) (mul_ne_zero (C_ne_zero.2 ha) (pow_ne_zero _ X_ne_zero))
  have v₀ := congrArg (eval 0) e₀
  have v₁ := congrArg (eval 0) e₁
  have v₂ := congrArg (eval 0) e₂
  have v₄ := congrArg (eval 0) e₄
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_neg, eval_ofNat, eval_X, eval_zero, L₀]
    at v₀ v₁ v₂ v₄
  have n₄ := ne_zero_of_eq h2 h3 (c := 4) 2 0 (by norm_num)
  have n₉ := ne_zero_of_eq h2 h3 (c := 9) 0 2 (by norm_num)
  have n₈₁ := ne_zero_of_eq h2 h3 (c := 81) 0 4 (by norm_num)
  obtain ⟨c, j, hc⟩ := hm
  have m₀ := hρ 0; have m₁ := hρ 1; have m₂ := hρ 2
  rw [hc, coeff_monomial] at m₀ m₁ m₂
  rw [hh₀] at m₀; rw [hh₁] at m₁; rw [hh₂] at m₂
  have all : κ = 0 → σ = 0 → τ = 0 → False := fun k s t => top (by rw [← e₄, k, s, t]; simp)
  have hc0 : ρ h = 0 := by
    by_contra hne
    have c0 : c ≠ 0 := fun h0 => hne (by rw [hc, h0, monomial_zero_right])
    have hj : j ≤ 2 := by
      by_contra hj
      have := hρ j
      rw [coeff_eq_zero_of_natDegree_lt (by omega), hc, coeff_monomial_same, eval_zero] at this
      exact c0 this.symm
    interval_cases j <;> norm_num at m₀ m₁ m₂ <;> simp only [m₀, m₁, m₂] at v₀ v₁ v₂ v₄
    · have k : κ = 0 := mul_left_cancel₀ n₄ (by linear_combination v₄)
      have s : σ = 0 := mul_left_cancel₀ (mul_ne_zero h2 c0) (by rw [k] at v₂; linear_combination -v₂)
      exact all k s (mul_left_cancel₀ (pow_ne_zero 2 c0) (by rw [k, s] at v₀; linear_combination v₀))
    · have k : κ = 0 := mul_left_cancel₀ n₄ (by linear_combination v₄)
      have s : σ = 0 := mul_left_cancel₀ (mul_ne_zero n₉ c0) (by linear_combination v₁)
      exact all k s (mul_left_cancel₀ (pow_ne_zero 2 c0) (by rw [k] at v₂; linear_combination v₂))
    · have k : κ = 0 := mul_left_cancel₀ n₈₁ (by linear_combination v₀)
      have s : σ = 0 := mul_left_cancel₀ (mul_ne_zero n₉ c0) (by rw [k] at v₂; linear_combination v₂)
      exact all k s (mul_left_cancel₀ (pow_ne_zero 2 c0) (by rw [k, s] at v₄; linear_combination v₄))
  have z₂ : h₂.eval 0 = 0 := by rw [← hh₂, hρ, hc0, coeff_zero]
  have k : κ = 0 := mul_left_cancel₀ n₄ (by rw [z₂] at v₄; linear_combination v₄)
  rw [k, map_zero] at e₀ e₂ e₄
  have p : h₂ * (C τ * h₂ - 2 * C σ) ≠ 0 := fun h0 => top (by linear_combination h0 - e₄)
  have q₁ : h₁ * (C τ * h₂ - C σ) = 0 := mul_left_cancel₀ (C_ne_zero.2 h2) (by
    rw [map_ofNat]; linear_combination e₃)
  have q₀ : h₀ * (C σ * L ^ 2 + C τ * h₀) = 0 := by linear_combination e₀
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 => h3 (by rw [← L₀, h0, eval_zero])
  have z₀ : h₀.eval 0 = 0 := by rw [← hh₀, hρ, hc0, coeff_zero]
  have s : σ = 0 := by
    by_contra s
    have a₁ : h₁ = 0 := (mul_eq_zero.1 q₁).resolve_right fun h0 => s (by
      have := congrArg (eval 0) h0
      simpa [z₂] using this)
    have a₀ : h₀ = 0 := (mul_eq_zero.1 q₀).resolve_right fun h0 => mul_ne_zero s n₉ (by
      have := congrArg (eval 0) h0
      simp only [eval_add, eval_mul, eval_pow, eval_C, L₀, z₀, eval_zero] at this
      linear_combination this)
    rw [a₀, a₁] at e₂
    exact mul_ne_zero (C_ne_zero.2 s) (mul_ne_zero hL2 (left_ne_zero_of_mul p)) (by linear_combination e₂)
  rw [s, map_zero] at p q₀ q₁
  have t₂ : C τ * h₂ ≠ 0 := by simpa using right_ne_zero_of_mul p
  refine ⟨hc0, fun h0 => left_ne_zero_of_mul p (by rw [← hh₂, h0, coeff_zero]), ?_,
    (mul_eq_zero.1 q₁).resolve_right (by simpa using t₂)⟩
  have : C τ * h₀ ^ 2 = 0 := by linear_combination q₀
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul t₂))

end NistP.LowerBound.TopForms
