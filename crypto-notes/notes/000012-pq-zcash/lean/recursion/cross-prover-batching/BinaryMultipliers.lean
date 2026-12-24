import Mathlib
/-! Binary multipliers, the norm step and the interpolation step.
k = F2 (any field), B/k finite, T = X^μ, F ∋ t any extension of k. -/
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Polynomial Finset
namespace RowLeaf
variable {k B F : Type*} [Field k] [Field B] [Algebra k B] [Field F] [Algebra k F]

/-- g(T) ↦ g(X^μ) ∈ B[X]. -/
noncomputable def io (B : Type*) [Field B] [Algebra k B] (μ : ℕ) : k[X] →ₐ[k] B[X] := aeval (X ^ μ)

/-- component of a row: coefficient j is lam(coefficient of X^(μ j + p)).
lam = coordinate u gives component c=(p,u); lam = Tr, p = μ-1 gives rd. -/
noncomputable def comp (μ : ℕ) (lam : B →ₗ[k] k) (p : ℕ) (f : B[X]) : k[X] :=
  ∑ j ∈ range (f.natDegree + 1), monomial j (lam (f.coeff (μ * j + p)))

variable {μ : ℕ}

lemma coeff_comp (hμ : 0 < μ) (lam : B →ₗ[k] k) (p : ℕ) (f : B[X]) (j : ℕ) :
    (comp μ lam p f).coeff j = lam (f.coeff (μ * j + p)) := by
  simp only [comp, finset_sum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt, map_zero]
    nlinarith

lemma comp_add (hμ : 0 < μ) (lam : B →ₗ[k] k) (p : ℕ) (f g : B[X]) :
    comp μ lam p (f + g) = comp μ lam p f + comp μ lam p g := by
  ext j; simp [coeff_comp hμ]

lemma comp_sum (hμ : 0 < μ) (lam : B →ₗ[k] k) (p : ℕ) {I : Type*} (s : Finset I) (f : I → B[X]) :
    comp μ lam p (∑ i ∈ s, f i) = ∑ i ∈ s, comp μ lam p (f i) := by
  ext j; simp [coeff_comp hμ]

/-- k[T] acts componentwise. -/
theorem comp_io_mul {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (g : k[X]) (f : B[X]) :
    comp μ lam p (io B μ g * f) = g * comp μ lam p f := by
  have hμ : 0 < μ := by omega
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, add_mul, comp_add hμ, ha, hb, add_mul]
  | monomial n a =>
    ext j
    have h1 : io B μ (monomial n a) * f = a • (X ^ (μ * n) * f) := by
      simp [io, aeval_monomial, pow_mul, Algebra.smul_def, mul_assoc]
    rw [h1, coeff_comp hμ, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      coeff_smul, coeff_X_pow_mul', map_smul, smul_eq_mul]
    congr 1
    by_cases h : n ≤ j
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [if_pos (by nlinarith), if_pos h, coeff_comp hμ]
      congr 2
      rw [Nat.add_sub_cancel_left, mul_add]; omega
    · rw [if_neg (by push Not at h ⊢; nlinarith), if_neg h, map_zero]

/-- rd(X^(μ-1-p) e f) is the component of f at p under lam(e ·). -/
theorem comp_shift {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (e : B) (f : B[X]) :
    comp μ lam (μ - 1) (X ^ (μ - 1 - p) * C e * f)
      = comp μ (lam ∘ₗ LinearMap.mulLeft k e) p f := by
  have hμ : 0 < μ := by omega
  ext j
  rw [coeff_comp hμ, coeff_comp hμ, mul_assoc, coeff_X_pow_mul', if_pos (by omega), coeff_C_mul]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  congr 3; omega

/-- the components are the coordinates in the basis e_u X^p over k[T]. -/
theorem reconstruct (hμ : 0 < μ) {U : Type*} [Fintype U] (e : Module.Basis U k B) (f : B[X]) :
    f = ∑ p ∈ range μ, ∑ u, C (e u) * X ^ p * io B μ (comp μ (e.coord u) p f) := by
  classical
  have key : ∀ g h : B[X], (∀ u, ∀ p < μ, comp μ (e.coord u) p g = comp μ (e.coord u) p h) → g = h := by
    intro g h H
    ext n
    apply e.ext_elem; intro u
    have := congrArg (fun q => q.coeff (n / μ)) (H u (n % μ) (Nat.mod_lt _ hμ))
    simpa [coeff_comp hμ, Nat.div_add_mod] using this
  apply key
  intro u p hp
  have h1 : ∀ u' , ∀ p' < μ, comp μ (e.coord u) p (C (e u') * X ^ p')
      = if p' = p ∧ u' = u then 1 else 0 := by
    intro u' p' hp'
    ext j
    rw [coeff_comp hμ, coeff_C_mul, coeff_X_pow]
    rcases j with _ | j
    · by_cases h : p' = p
      · by_cases h2 : u' = u <;> simp [h, h2, eq_comm]
      · simp [h, Ne.symm h]
    · rw [if_neg (by nlinarith)]; split_ifs <;> simp [coeff_one]
  simp only [comp_sum hμ]
  rw [sum_eq_single p, sum_eq_single u]
  · rw [mul_comm, comp_io_mul hp, h1 _ _ hp]; simp
  · intro u' _ h; rw [mul_comm, comp_io_mul hp, h1 _ _ hp]; simp [h]
  · simp
  · intro p' hp' h
    apply sum_eq_zero; intro u' _
    rw [mul_comm, comp_io_mul hp, h1 _ _ (mem_range.1 hp')]; simp [h]
  · simp [hp]

lemma comp_degree (hμ : 0 < μ) (lam : B →ₗ[k] k) (p : ℕ) (f : B[X]) (n : ℕ)
    (h : f.natDegree < μ * (n + 1)) : (comp μ lam p f).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_comp hμ, coeff_eq_zero_of_natDegree_lt, map_zero]
  nlinarith

lemma io_eq (g : k[X]) : io B μ g = expand B μ (g.map (algebraMap k B)) := by
  simp [io, expand_eq_comp_X_pow, Polynomial.comp, eval₂_map, aeval_def]; rfl

lemma io_natDegree (g : k[X]) : (io B μ g).natDegree = μ * g.natDegree := by
  rw [io_eq, natDegree_expand, natDegree_map, mul_comm]

lemma io_ne_zero (hμ : 0 < μ) {g : k[X]} (hg : g ≠ 0) : io B μ g ≠ 0 := by
  rw [io_eq, Ne, expand_eq_zero hμ]; exact Polynomial.map_ne_zero hg

lemma dvd_X_pow_cut {D g : B[X]} (hD : D ≠ 0) {r n : ℕ} (hr : ¬ X ^ (r + 1) ∣ D)
    (h : D ∣ X ^ n * g) : D ∣ X ^ r * g := by
  obtain ⟨D0, h0, h1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD 0
  simp only [map_zero, sub_zero] at h0 h1
  set e := rootMultiplicity 0 D
  have he : e ≤ r := by
    by_contra hc
    exact hr ((pow_dvd_pow X (by omega)).trans (Dvd.intro _ h0.symm))
  have hc : IsCoprime D0 (X ^ n : B[X]) :=
    ((irreducible_X.coprime_iff_not_dvd.2 h1).symm).pow_right
  have : D0 ∣ g := hc.dvd_of_dvd_mul_left ((Dvd.intro_left _ h0.symm).trans h)
  rw [h0]
  exact mul_dvd_mul (pow_dvd_pow _ he) this

lemma not_X_pow_dvd {D : B[X]} (hD : D ≠ 0) {r : ℕ} (hr : D.natDegree ≤ r) : ¬ X ^ (r + 1) ∣ D := fun h => by
  have := natDegree_le_of_dvd h hD
  rw [natDegree_X_pow] at this; omega

theorem norm_clear' [FiniteDimensional k B] (hμ : 0 < μ) {D : B[X]} (hD : D ≠ 0) {r r' : ℕ}
    (hr : D.natDegree ≤ r') (hX0 : ¬ X ^ (r + 1) ∣ D) :
    ∃ ν : k[X], ν ≠ 0 ∧ ν.natDegree ≤ Module.finrank k B * r' ∧ D ∣ io B μ ν ∧ ¬ X ^ (r + 1) ∣ ν := by
  haveI : Module.Finite B (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
  haveI : Module.Finite k (AdjoinRoot D) := Module.Finite.trans B _
  let x : AdjoinRoot D := AdjoinRoot.root D ^ μ
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hev : ∀ g : k[X], aeval x g = 0 ↔ D ∣ io B μ g := by
    intro g
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    have := aeval_algHom_apply ((aeval (AdjoinRoot.root D) : B[X] →ₐ[B] _).restrictScalars k) (X ^ μ) g
    simp only [AlgHom.coe_restrictScalars', map_pow, aeval_X] at this
    rw [io, ← this]
  refine ⟨minpoly k x, minpoly.ne_zero hx, ?_, (hev _).1 (minpoly.aeval k x), ?_⟩
  · refine (minpoly.natDegree_le x).trans ?_
    rw [← Module.finrank_mul_finrank k B (AdjoinRoot D), (AdjoinRoot.powerBasis hD).finrank,
      AdjoinRoot.powerBasis_dim]
    gcongr
  · rintro ⟨g, hg⟩
    have h1 := (hev _).1 (minpoly.aeval k x)
    have hX : io B μ (X : k[X]) = X ^ μ := by simp [io]
    rw [hg, map_mul, map_pow, hX, ← pow_mul] at h1
    have h2 : D ∣ io B μ (X ^ r * g) := by
      rw [map_mul, map_pow, hX, ← pow_mul]
      exact dvd_X_pow_cut hD (fun h => hX0 ((pow_dvd_pow X (by nlinarith)).trans h)) h1
    have hg0 : g ≠ 0 := by rintro rfl; exact minpoly.ne_zero hx (by simpa using hg)
    have h3 := natDegree_le_of_dvd (minpoly.dvd k x ((hev _).2 h2)) (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg0)
    rw [hg, natDegree_X_pow_mul _ hg0, natDegree_X_pow_mul _ hg0] at h3
    omega

/-- **Norm step.** D ≠ 0 of degree ≤ r divides ν(X^μ), ν ∈ k[T] nonzero of degree ≤ [B:k] r = R,
and ν vanishes at T=0 to order ≤ r. -/
theorem norm_clear [FiniteDimensional k B] (hμ : 0 < μ) {D : B[X]} (hD : D ≠ 0) {r : ℕ}
    (hr : D.natDegree ≤ r) :
    ∃ ν : k[X], ν ≠ 0 ∧ ν.natDegree ≤ Module.finrank k B * r ∧ D ∣ io B μ ν ∧ ¬ X ^ (r + 1) ∣ ν :=
  norm_clear' hμ hD hr (not_X_pow_dvd hD hr)

/-! ### components of fractions -/
section frac
variable [FiniteDimensional k B]
local notation "↟" f:max => algebraMap (Polynomial _) (RatFunc _) f

def Clears (μ : ℕ) (φ : RatFunc B) (q : k[X] × B[X]) : Prop := q.1 ≠ 0 ∧ φ * ↟(io B μ q.1) = ↟q.2

lemma exists_clears (hμ : 0 < μ) (φ : RatFunc B) : ∃ q : k[X] × B[X], Clears μ φ q := by
  obtain ⟨ν, h0, -, ⟨D', hD⟩, -⟩ := norm_clear (k := k) hμ φ.denom_ne_zero le_rfl
  refine ⟨(ν, φ.num * D'), h0, ?_⟩
  have h : φ * ↟φ.denom = ↟φ.num := by
    have := (div_eq_iff (RatFunc.algebraMap_ne_zero φ.denom_ne_zero)).1 φ.num_div_denom
    exact this.symm
  simp only [hD, map_mul, ← mul_assoc, h]

/-- component φ_c ∈ k(T) of φ ∈ B(X): comp(f)/ν for φ = f/ν(X^μ) (any such form: compR_spec). -/
noncomputable def compR (μ : ℕ) (lam : B →ₗ[k] k) (p : ℕ) (φ : RatFunc B) : RatFunc k :=
  ↟(comp μ lam p (Classical.epsilon (Clears (k := k) μ φ)).2) / ↟(Classical.epsilon (Clears (k := k) μ φ)).1

theorem compR_spec {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) {φ : RatFunc B} {ν : k[X]} {f : B[X]}
    (h : φ * ↟(io B μ ν) = ↟f) : compR μ lam p φ * ↟ν = ↟(comp μ lam p f) := by
  obtain ⟨h0, h1⟩ := Classical.epsilon_spec (exists_clears (k := k) (μ := μ) (by omega) φ)
  unfold compR
  set q := Classical.epsilon (Clears (k := k) μ φ)
  have h2 : io B μ ν * q.2 = io B μ q.1 * f := by
    apply RatFunc.algebraMap_injective
    rw [map_mul, map_mul, ← h, ← h1]; ring
  have h3 := congrArg (comp μ lam p) h2
  rw [comp_io_mul hp, comp_io_mul hp] at h3
  rw [div_mul_eq_mul_div, div_eq_iff (RatFunc.algebraMap_ne_zero h0), ← map_mul, ← map_mul,
    mul_comm, h3, mul_comm]

lemma compR_poly {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (f : B[X]) :
    compR μ lam p (↟f) = ↟(comp μ lam p f) := by
  simpa using compR_spec hp lam (φ := ↟f) (ν := 1) (f := f) (by simp)

lemma compR_add {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (φ ψ : RatFunc B) :
    compR μ lam p (φ + ψ) = compR μ lam p φ + compR μ lam p ψ := by
  have hμ : 0 < μ := by omega
  obtain ⟨⟨a, f⟩, ha, hf⟩ := exists_clears (k := k) hμ φ
  obtain ⟨⟨b, g⟩, hb, hg⟩ := exists_clears (k := k) hμ ψ
  simp only at ha hb hf hg
  have h := compR_spec hp lam (φ := φ + ψ) (ν := a * b) (f := io B μ b * f + io B μ a * g)
    (by simp only [map_mul, map_add, ← hf, ← hg]; ring)
  apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero (mul_ne_zero ha hb))
  rw [h, comp_add hμ, comp_io_mul hp, comp_io_mul hp]
  simp only [map_mul, map_add, ← compR_spec hp lam hf, ← compR_spec hp lam hg]; ring

lemma compR_io_mul {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (g : k[X]) (φ : RatFunc B) :
    compR μ lam p (↟(io B μ g) * φ) = ↟g * compR μ lam p φ := by
  have hμ : 0 < μ := by omega
  obtain ⟨⟨a, f⟩, ha, hf⟩ := exists_clears (k := k) hμ φ
  simp only at ha hf
  have h := compR_spec hp lam (φ := ↟(io B μ g) * φ) (ν := a) (f := io B μ g * f)
    (by simp only [map_mul, ← hf]; ring)
  apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero ha)
  rw [h, comp_io_mul hp]
  simp only [map_mul, ← compR_spec hp lam hf]; ring

lemma compR_sum {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) {I : Type*} (s : Finset I)
    (φ : I → RatFunc B) : compR μ lam p (∑ i ∈ s, φ i) = ∑ i ∈ s, compR μ lam p (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using compR_io_mul hp lam 0 0
  | insert a s h ih => rw [sum_insert h, sum_insert h, compR_add hp, ih]

lemma compR_shift {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (e : B) (φ : RatFunc B) :
    compR μ lam (μ - 1) (↟(X ^ (μ - 1 - p) * C e) * φ)
      = compR μ (lam ∘ₗ LinearMap.mulLeft k e) p φ := by
  have hμ : 0 < μ := by omega
  obtain ⟨⟨a, f⟩, ha, hf⟩ := exists_clears (k := k) hμ φ
  simp only at ha hf
  have h := compR_spec (μ := μ) (p := μ - 1) (by omega) lam (φ := ↟(X ^ (μ - 1 - p) * C e) * φ) (ν := a)
    (f := X ^ (μ - 1 - p) * C e * f) (by rw [map_mul _ _ f, ← hf]; ring)
  apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero ha)
  rw [h, comp_shift hp, compR_spec hp _ hf]

/-- ψ ∈ k(T) has no pole at t and takes the value v there. -/
def HasVal (t : F) (ψ : RatFunc k) (v : F) : Prop :=
  ∃ n d : k[X], aeval t d ≠ 0 ∧ ψ * ↟d = ↟n ∧ v * aeval t d = aeval t n

lemma HasVal.unique {t v w : F} {ψ : RatFunc k} (h : HasVal t ψ v) (h' : HasVal t ψ w) : v = w := by
  obtain ⟨n, d, h0, h1, h2⟩ := h
  obtain ⟨n', d', h0', h1', h2'⟩ := h'
  have : n * d' = n' * d := by
    apply RatFunc.algebraMap_injective; rw [map_mul, map_mul, ← h1, ← h1']; ring
  have := congrArg (aeval t) this
  rw [map_mul, map_mul, ← h2, ← h2'] at this
  apply mul_right_cancel₀ (mul_ne_zero h0 h0'); linear_combination this

lemma hasVal_poly (t : F) (g : k[X]) : HasVal t (↟g : RatFunc k) (aeval t g) := ⟨g, 1, by simp, by simp, by simp⟩

lemma HasVal.add {t v w : F} {ψ χ : RatFunc k} (h : HasVal t ψ v) (h' : HasVal t χ w) :
    HasVal t (ψ + χ) (v + w) := by
  obtain ⟨n, d, h0, h1, h2⟩ := h
  obtain ⟨n', d', h0', h1', h2'⟩ := h'
  refine ⟨n * d' + n' * d, d * d', by simp [h0, h0'], ?_, ?_⟩
  · simp only [map_mul, map_add, ← h1, ← h1']; ring
  · simp only [map_mul, map_add, ← h2, ← h2']; ring

lemma HasVal.mul {t v : F} {ψ : RatFunc k} (g : k[X]) (h : HasVal t ψ v) :
    HasVal t (↟g * ψ) (aeval t g * v) := by
  obtain ⟨n, d, h0, h1, h2⟩ := h
  refine ⟨g * n, d, h0, ?_, ?_⟩
  · simp only [map_mul, ← h1]; ring
  · simp only [map_mul, ← h2]; ring

lemma hasVal_sum {t : F} {I : Type*} (s : Finset I) {ψ : I → RatFunc k} {v : I → F}
    (h : ∀ i ∈ s, HasVal t (ψ i) (v i)) : HasVal t (∑ i ∈ s, ψ i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVal_poly t (0 : k[X])
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- [y]_t exists: t of degree f = [F:k]. -/
theorem bracket [FiniteDimensional k F] {t : F} (ht : (minpoly k t).natDegree = Module.finrank k F)
    (y : F) : ∃ g : k[X], g.natDegree < Module.finrank k F ∧ aeval t g = y := by
  have h1 := (Field.primitive_element_iff_minpoly_natDegree_eq k t).2 ht
  have hi : IsIntegral k t := Algebra.IsIntegral.isIntegral t
  have : y ∈ (IntermediateField.adjoin k {t}).toSubalgebra := by rw [h1]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨g, hg⟩ := this
  refine ⟨g %ₘ minpoly k t, ?_, by rw [minpoly.aeval_modByMonic_minpoly]; exact hg⟩
  rw [← ht]
  exact natDegree_modByMonic_lt _ (minpoly.monic hi) (minpoly.ne_one k t)

/-- **comp_eval_form.** z = Σ [y_i](T) φ_i + m_t(T) M has z_c(t) = Σ y_i φ_ic(t), for every component
(every lam, p), whenever φ_ic and M_c have no pole at t. -/
theorem comp_eval_form {I : Type*} (s : Finset I) (t : F) (φ : I → RatFunc B) (M : RatFunc B)
    (y : I → F) (br : I → k[X]) (hbr : ∀ i, aeval t (br i) = y i) (mt : k[X]) (hm : aeval t mt = 0)
    {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) (v : I → F) (vM : F)
    (hv : ∀ i ∈ s, HasVal t (compR μ lam p (φ i)) (v i)) (hM : HasVal t (compR μ lam p M) vM) :
    HasVal t (compR μ lam p (∑ i ∈ s, ↟(io B μ (br i)) * φ i + ↟(io B μ mt) * M))
      (∑ i ∈ s, y i * v i) := by
  simp only [compR_add hp, compR_sum hp, compR_io_mul hp]
  have := (hasVal_sum s fun i hi => (hv i hi).mul (br i)).add (hM.mul mt)
  simpa [hbr, hm] using this

/-- the multiplier of comp_eval_dual. -/
noncomputable def mulB (μ : ℕ) {U : Type*} [Fintype U] (es : U → B) (br : Fin μ × U → k[X]) : B[X] :=
  ∑ c : Fin μ × U, io B μ (br c) * (X ^ (μ - 1 - c.1) * C (es c.2))

lemma dual_coord {U : Type*} [Fintype U] [DecidableEq U] (e : Module.Basis U k B) (es : U → B)
    (tr : B →ₗ[k] k) (hd : ∀ u u', tr (es u * e u') = if u' = u then 1 else 0) (u : U) :
    tr ∘ₗ LinearMap.mulLeft k (es u) = e.coord u := by
  apply e.ext; intro u'; simp [hd, Finsupp.single_apply]

/-- **comp_eval_dual.** rd = compR Tr (μ-1); es is the basis dual to e under tr (any functional). -/
theorem comp_eval_dual (hμ : 0 < μ) {I U : Type*} [Fintype U] [DecidableEq U] (e : Module.Basis U k B)
    (es : U → B) (tr : B →ₗ[k] k) (hd : ∀ u u', tr (es u * e u') = if u' = u then 1 else 0)
    (s : Finset I) (t : F) (φ : I → RatFunc B) (M : RatFunc B)
    (y : I → Fin μ × U → F) (br : I → Fin μ × U → k[X]) (hbr : ∀ i c, aeval t (br i c) = y i c)
    (mt : k[X]) (hm : aeval t mt = 0) (v : I → Fin μ × U → F) (vM : F)
    (hv : ∀ i ∈ s, ∀ c : Fin μ × U, HasVal t (compR μ (e.coord c.2) c.1 (φ i)) (v i c))
    (hM : HasVal t (compR μ tr (μ - 1) M) vM) :
    HasVal t (compR μ tr (μ - 1) (∑ i ∈ s, ↟(mulB μ es (br i)) * φ i + ↟(io B μ mt) * M))
      (∑ i ∈ s, ∑ c, y i c * v i c) := by
  have hp : μ - 1 < μ := by omega
  have h1 : ∀ i, compR μ tr (μ - 1) (↟(mulB μ es (br i)) * φ i)
      = ∑ c : Fin μ × U, ↟(br i c) * compR μ (e.coord c.2) c.1 (φ i) := by
    intro i
    rw [mulB, map_sum, sum_mul, compR_sum hp]
    refine sum_congr rfl fun c _ => ?_
    rw [map_mul, mul_assoc, compR_io_mul hp, compR_shift c.1.2, dual_coord e es tr hd]
  simp only [compR_add hp, compR_sum hp, compR_io_mul hp, h1]
  have := (hasVal_sum s fun i hi => hasVal_sum univ fun c _ => (hv i hi c).mul (br i c)).add
    (hM.mul mt)
  simpa [hbr, hm] using this

/-- the trace-dual basis meets the duality hypothesis of comp_eval_dual. -/
example [Algebra.IsSeparable k B] {U : Type*} [Fintype U] [DecidableEq U] (e : Module.Basis U k B)
    (u u' : U) : Algebra.trace k B (e.traceDual u * e u') = if u' = u then 1 else 0 := by
  simp [Module.Basis.trace_traceDual_mul]

/-- all multipliers have degree ≤ μ f. -/
theorem mult_degree {U : Type*} [Fintype U] (es : U → B) (f : ℕ) :
    (∀ g : k[X], g.natDegree ≤ f → (io B μ g).natDegree ≤ μ * f) ∧
    ∀ br : Fin μ × U → k[X], (∀ c, (br c).natDegree < f) → (mulB μ es br).natDegree ≤ μ * f := by
  refine ⟨fun g hg => by rw [io_natDegree]; gcongr, fun br h => ?_⟩
  apply natDegree_sum_le_of_forall_le
  intro c _
  refine natDegree_mul_le.trans ?_
  have h1 : (X ^ (μ - 1 - c.1) * C (es c.2) : B[X]).natDegree ≤ μ := by
    refine natDegree_mul_le.trans ?_; simp; omega
  have := h c
  rw [io_natDegree]; nlinarith

/-- **Interpolation.** D U_i = P_i on S, the check z = Σ w_i U_i holds on S,
|S| ≥ k + d + r (d = μ f): then z = Σ w_i P_i/D in B(X). -/
theorem interpolate_pin {I : Type*} (s : Finset I) (S : Finset B) (Ucol : I → B → B) (P w : I → B[X])
    (D z : B[X]) (kk d r : ℕ) (hD0 : D ≠ 0) (hD : D.natDegree ≤ r)
    (hP : ∀ i ∈ s, (P i).natDegree < kk + r) (hw : ∀ i ∈ s, (w i).natDegree ≤ d)
    (hz : z.natDegree < kk + d) (hpin : ∀ i ∈ s, ∀ x ∈ S, D.eval x * Ucol i x = (P i).eval x)
    (hchk : ∀ x ∈ S, z.eval x = ∑ i ∈ s, (w i).eval x * Ucol i x) (hS : kk + d + r ≤ #S) :
    (↟z : RatFunc B) = ∑ i ∈ s, ↟(w i) * (↟(P i) / ↟D) := by
  have h : D * z = ∑ i ∈ s, w i * P i := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
    · intro x hx
      rw [eval_mul, hchk x hx, eval_finset_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [eval_mul, ← hpin i hi x hx]; ring
    · have h1 : (D * z).natDegree ≤ D.natDegree + z.natDegree := natDegree_mul_le
      have h2 : (∑ i ∈ s, w i * P i).natDegree ≤ kk + d + r - 1 := by
        apply natDegree_sum_le_of_forall_le
        intro i hi
        have := hP i hi; have := hw i hi
        have : (w i * P i).natDegree ≤ _ := natDegree_mul_le
        omega
      omega
  have hD' : (↟D : RatFunc B) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  apply mul_left_cancel₀ hD'
  rw [← map_mul, h, map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]; field_simp

/-- **ν clears all components**: φ_c = n_c/ν, deg n_c < deg ν + m + r, no pole off the roots of ν. -/
theorem comp_frac {p : ℕ} (hp : p < μ) (lam : B →ₗ[k] k) {D D' P : B[X]} {ν : k[X]} (hν : ν ≠ 0)
    (hD : io B μ ν = D * D') {m r : ℕ} (hP : P.natDegree < D.natDegree + (μ * m + r)) :
    compR μ lam p (↟P / ↟D) * ↟ν = ↟(comp μ lam p (D' * P)) ∧
    (comp μ lam p (D' * P)).natDegree < ν.natDegree + m + r ∧
    ∀ t : F, aeval t ν ≠ 0 →
      HasVal t (compR μ lam p (↟P / ↟D)) (aeval t (comp μ lam p (D' * P)) / aeval t ν) := by
  have hμ : 0 < μ := by omega
  have h0 := io_ne_zero (B := B) hμ hν
  have hD0 : D ≠ 0 := by rintro rfl; simp [hD] at h0
  have hD' : (↟D : RatFunc B) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have h1 := compR_spec hp lam (φ := ↟P / ↟D) (ν := ν) (f := D' * P)
    (by rw [hD, map_mul, map_mul]; field_simp)
  refine ⟨h1, ?_, fun t ht => ⟨_, ν, ht, h1, by field_simp⟩⟩
  have hD1 : D' ≠ 0 := by rintro rfl; simp [hD] at h0
  have h2 : D.natDegree + D'.natDegree = μ * ν.natDegree := by
    rw [← io_natDegree (B := B), hD, natDegree_mul hD0 hD1]
  have h3 : (D' * P).natDegree ≤ _ := natDegree_mul_le
  have h5 : 0 < ν.natDegree + m + r := by
    by_contra hc
    have e1 : ν.natDegree = 0 := by omega
    have e2 : m = 0 := by omega
    rw [e1] at h2; rw [e2] at hP; omega
  obtain ⟨N, hN⟩ : ∃ N, ν.natDegree + m + r = N + 1 := ⟨ν.natDegree + m + r - 1, by omega⟩
  rw [hN, Nat.lt_succ_iff]
  apply comp_degree hμ
  rw [← hN]; nlinarith
end frac

#print axioms comp_io_mul
#print axioms reconstruct
#print axioms norm_clear
#print axioms compR_spec
#print axioms bracket
#print axioms comp_eval_form
#print axioms comp_eval_dual
#print axioms mult_degree
#print axioms interpolate_pin
#print axioms comp_frac
end RowLeaf
