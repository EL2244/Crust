import Mathlib
open Finset
namespace FoldExtraction

/-! ## Coset step, one place. Multiplicative valuation v; 'exponent <= e' is 'v <= v(pi)^-e'. -/
section coset
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {ι : Type*}

/-- s has a coordinate of size >= A; w, w' equal u + c s, u + c' s up to integral vectors and have all coordinates <= A*δ,
with 1 <= A*δ. Then v(c - c') <= δ. -/
theorem coset_val (u s w w' : ι → K) (c c' : K) (A δ : Γ) (hA : A ≠ 0) (h1 : 1 ≤ A * δ)
    (i0 : ι) (hs : A ≤ v (s i0))
    (hw : ∀ i, v (w i - (u i + c * s i)) ≤ 1) (hw' : ∀ i, v (w' i - (u i + c' * s i)) ≤ 1)
    (lw : ∀ i, v (w i) ≤ A * δ) (lw' : ∀ i, v (w' i) ≤ A * δ) :
    v (c - c') ≤ δ := by
  have e : (c - c') * s i0 = (w i0 - w' i0) - ((w i0 - (u i0 + c * s i0)) - (w' i0 - (u i0 + c' * s i0))) := by ring
  have h : v ((c - c') * s i0) ≤ A * δ := by
    rw [e]
    refine v.map_sub_le (v.map_sub_le (lw i0) (lw' i0)) (v.map_sub_le ((hw i0).trans h1) ((hw' i0).trans h1))
  rw [map_mul] at h
  have h2 : v (c - c') * A ≤ δ * A := by
    calc v (c - c') * A ≤ v (c - c') * v (s i0) := mul_le_mul_right hs _
      _ ≤ A * δ := h
      _ = δ * A := mul_comm _ _
  exact le_of_mul_le_mul_right h2 (zero_lt_iff.mpr hA)

/-- Finite part for pairs: s = (a,b), w = a + c b, c and c' integral. -/
theorem coset_pair (a b w w' : ι → K) (c c' : K) (hc : v c ≤ 1) (hc' : v c' ≤ 1) (A δ : Γ) (hA : A ≠ 0) (h1 : 1 ≤ A * δ)
    (i0 : ι) (hs : A ≤ v (a i0) ∨ A ≤ v (b i0))
    (hw : ∀ i, v (w i - (a i + c * b i)) ≤ 1) (hw' : ∀ i, v (w' i - (a i + c' * b i)) ≤ 1)
    (lw : ∀ i, v (w i) ≤ A * δ) (lw' : ∀ i, v (w' i) ≤ A * δ) :
    v (c - c') ≤ δ := by
  by_cases hb : A ≤ v (b i0)
  · exact coset_val v a b w w' c c' A δ hA h1 i0 hb hw hw' lw lw'
  have ha := hs.resolve_right hb
  refine (v.map_sub_le hc hc').trans ?_
  by_contra hδ
  have l : A * δ < A := by
    have := mul_lt_mul_of_pos_left (not_le.mp hδ) (zero_lt_iff.mpr hA); rwa [mul_one] at this
  have e : a i0 = (w i0 - (w i0 - (a i0 + c * b i0))) - c * b i0 := by ring
  have k : v (c * b i0) < A := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) (not_le.mp hb)
  have := v.map_sub_lt (lt_of_le_of_lt (v.map_sub_le (lw i0) ((hw i0).trans h1)) l) k
  rw [← e] at this; exact absurd ha (not_le.mpr this)
end coset

section dedekind
open IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {ι : Type*}

/-- Dedekind form: s has a coordinate of exponent >= e at P, j <= e, and w, w' equal u + c s, u + c' s up to integral vectors with exponent <= e - j at P  ==>  c - c' in P^j. -/
theorem coset_dedekind (P : HeightOneSpectrum R) (u s w w' : ι → K) (c c' : R) (e j : ℕ) (hj : j ≤ e)
    (i0 : ι) (hs : WithZero.exp (e : ℤ) ≤ P.valuation K (s i0))
    (hw : ∀ i, ∃ r : R, w i = u i + algebraMap R K c * s i + algebraMap R K r)
    (hw' : ∀ i, ∃ r : R, w' i = u i + algebraMap R K c' * s i + algebraMap R K r)
    (lw : ∀ i, P.valuation K (w i) ≤ WithZero.exp ((e : ℤ) - j))
    (lw' : ∀ i, P.valuation K (w' i) ≤ WithZero.exp ((e : ℤ) - j)) :
    c - c' ∈ P.asIdeal ^ j := by
  have E : WithZero.exp ((e : ℤ) - j) = WithZero.exp (e : ℤ) * WithZero.exp (-(j : ℤ)) := by
    rw [← WithZero.exp_add]; rfl
  have := coset_val (P.valuation K) u s w w' (algebraMap R K c) (algebraMap R K c')
    (WithZero.exp (e : ℤ)) (WithZero.exp (-(j : ℤ))) (WithZero.exp_ne_zero)
    (by rw [← E, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega) i0 hs
    (fun i => by obtain ⟨r, h⟩ := hw i; rw [h]; simpa using P.valuation_le_one r)
    (fun i => by obtain ⟨r, h⟩ := hw' i; rw [h]; simpa using P.valuation_le_one r)
    (fun i => E ▸ lw i) (fun i => E ▸ lw' i)
  rw [← map_sub, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_le_pow_iff_mem] at this
  exact this

/-- CRT step: membership in each P^(j P) for finitely many distinct primes gives membership in J = prod P^(j P). -/
theorem coset_crt (S : Finset (HeightOneSpectrum R)) (j : HeightOneSpectrum R → ℕ) (x : R)
    (h : ∀ P ∈ S, x ∈ P.asIdeal ^ j P) : x ∈ ∏ P ∈ S, P.asIdeal ^ j P := by
  rw [← HeightOneSpectrum.inf_pow_eq_prod S j (fun P => P) (fun _ _ _ _ h => h)]
  simpa [Ideal.mem_iInf, Finset.inf_eq_iInf] using h
end dedekind

/-- Infinite place: |u + c s| >= |s| |c - z|, z = -<s,u>/|s|^2. -/
theorem proj_inf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u s : E) (c : ℂ) (hs : s ≠ 0) :
    ‖s‖ * ‖c - (-(inner ℂ s u) / ((‖s‖ : ℂ) ^ 2))‖ ≤ ‖u + c • s‖ := by
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hc : ((‖s‖ : ℂ)) ≠ 0 := by exact_mod_cast hn.ne'
  have e : inner ℂ s (u + c • s) = ((‖s‖ : ℂ) ^ 2) * (c - (-(inner ℂ s u) / ((‖s‖ : ℂ) ^ 2))) := by
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    field_simp
    simp; ring
  have h := norm_inner_le_norm (𝕜 := ℂ) s (u + c • s)
  rw [e, norm_mul] at h
  simp only [norm_pow, Complex.norm_real, norm_norm] at h
  refine le_of_mul_le_mul_left ?_ hn
  nlinarith

/-! ## Binding and three answers. R is a domain with field of fractions K, and N is any R-module, such as R_q^n.
An opening is a pair (a, z) over R with A z = a t, and stands for the vector z/a over K. -/
section three
variable {R K N ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup N] [Module R N]

/-- a vector over R, seen over K -/
def up (K : Type*) [Field K] [Algebra R K] (z : ι → R) : ι → K := fun j => algebraMap R K (z j)
/-- the fraction z/a -/
def frac (K : Type*) [Field K] [Algebra R K] (z : ι → R) (a : R) : ι → K :=
  fun j => algebraMap R K (z j) / algebraMap R K a

/-- Binding, second case: a' z - a z' is nonzero, in the kernel and of norm at most 2 α ζ. -/
theorem binding (A : (ι → R) →ₗ[R] N) (nm : (ι → R) → ℝ) (nsub : ∀ x y, nm (x - y) ≤ nm x + nm y)
    (t : N) (a a' : R) (z z' : ι → R) (α ζ : ℝ) (hα : 0 ≤ α) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (op : ∀ x, nm (a • x) ≤ α * nm x) (op' : ∀ x, nm (a' • x) ≤ α * nm x)
    (hz : nm z ≤ ζ) (hz' : nm z' ≤ ζ) (h : A z = a • t) (h' : A z' = a' • t)
    (hne : frac K z a ≠ frac K z' a') :
    a' • z - a • z' ≠ 0 ∧ A (a' • z - a • z') = 0 ∧ nm (a' • z - a • z') ≤ 2 * α * ζ := by
  have inj := IsFractionRing.injective R K
  refine ⟨fun e => hne (funext fun j => ?_), by simp only [map_sub, map_smul, h, h']; module, ?_⟩
  · have := congrArg (algebraMap R K) (congrFun e j)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, Pi.zero_apply, map_zero] at this
    rw [frac, frac, div_eq_div_iff ((map_ne_zero_iff _ inj).2 ha) ((map_ne_zero_iff _ inj).2 ha')]
    linear_combination this
  · have := nsub (a' • z) (a • z'); have := op z'; have := op' z
    have := mul_le_mul_of_nonneg_left hz hα; have := mul_le_mul_of_nonneg_left hz' hα
    linarith

/-- Three answers w_l = z_l/a_l to challenges c_l. The first two give s = (w_1 - w_2)/(c_1 - c_2) and
u = w_1 - c_1 s. The vector x, which is the combination of item 3 times a_1 a_2 a_3, is in the kernel, equals
a_1 a_2 a_3 (c_1 - c_2)(w_3 - u - c_3 s), and is nonzero exactly if w_3 is off the pencil. -/
theorem three_answers (A : (ι → R) →ₗ[R] N) (U C : N) (c1 c2 c3 a1 a2 a3 : R) (z1 z2 z3 : ι → R)
    (hc : c1 ≠ c2) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (h1 : A z1 = a1 • (U + c1 • C)) (h2 : A z2 = a2 • (U + c2 • C)) (h3 : A z3 = a3 • (U + c3 • C)) :
    let s := (algebraMap R K (c1 - c2))⁻¹ • (frac K z1 a1 - frac K z2 a2)
    let u := frac K z1 a1 - algebraMap R K c1 • s
    let x := ((c2 - c3) * (a2 * a3)) • z1 + ((c3 - c1) * (a1 * a3)) • z2 + ((c1 - c2) * (a1 * a2)) • z3
    A x = 0 ∧
      up K x = algebraMap R K (a1 * a2 * a3 * (c1 - c2)) • (frac K z3 a3 - (u + algebraMap R K c3 • s)) ∧
      (x ≠ 0 ↔ frac K z3 a3 ≠ u + algebraMap R K c3 • s) := by
  intro s u x
  have inj := IsFractionRing.injective R K
  have n := fun {a : R} (h : a ≠ 0) => (map_ne_zero_iff _ inj).2 h
  have e : up K x = algebraMap R K (a1 * a2 * a3 * (c1 - c2)) •
      (frac K z3 a3 - (u + algebraMap R K c3 • s)) := by
    funext j
    have := n ha1; have := n ha2; have := n ha3; have := n (sub_ne_zero.2 hc)
    simp only [up, x, u, s, frac, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      map_sub] at *
    field_simp; ring
  refine ⟨by simp only [x, map_add, map_smul, h1, h2, h3]; module, e, ?_⟩
  have z : x = 0 ↔ up K x = 0 := by
    simp only [funext_iff, up, Pi.zero_apply, map_eq_zero_iff _ inj]
  have := n (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) ha3) (sub_ne_zero.2 hc))
  rw [Ne, z, e, smul_eq_zero, sub_eq_zero]; tauto
end three

/-! Ideal form: I(s) = {a : a s integral} for an R-submodule L ('integral vectors') of V. -/
section ideal
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (L : Submodule R V)
def den (s : V) : Ideal R := L.comap (LinearMap.toSpanSingleton R V s)
theorem mem_den {s : V} {a : R} : a ∈ den L s ↔ a • s ∈ L := Iff.rfl

/-- Lemma 1(ii): the product of the den w_l lies in den of any sum of the f_l w_l, for linear maps f_l that take
integral vectors to integral vectors, such as w ↦ γ ⊗ w. -/
theorem den_sum {V' κ : Type*} [AddCommGroup V'] [Module R V'] (L' : Submodule R V') (S : Finset κ)
    (f : κ → V →ₗ[R] V') (hf : ∀ l, ∀ v ∈ L, f l v ∈ L') (w : κ → V) :
    ∏ l ∈ S, den L (w l) ≤ den L' (∑ l ∈ S, f l (w l)) := by
  intro a ha
  rw [mem_den, smul_sum]
  refine L'.sum_mem fun l hl => ?_
  rw [← map_smul]
  exact hf l _ ((Ideal.prod_le_inf.trans (inf_le hl)) ha)
end ideal

/-! ## Multiplier step. -/
theorem mult_ideal {R : Type*} [CommRing R] (Is Iw J : Ideal R) (hJ : J * (Is + Iw) = Is) : J * Iw ≤ Is := by
  conv_rhs => rw [← hJ]
  exact Ideal.mul_mono le_rfl le_sup_right

theorem mult_ideal_exists {R : Type*} [CommRing R] [IsDedekindDomain R] (Is Iw : Ideal R) :
    ∃ J : Ideal R, J * (Is + Iw) = Is ∧ J * Iw ≤ Is := by
  obtain ⟨J, hJ⟩ : (Is + Iw) ∣ Is := Ideal.dvd_iff_le.mpr le_sup_left
  have : J * (Is + Iw) = Is := by rw [mul_comm]; exact hJ.symm
  exact ⟨J, this, mult_ideal _ _ _ this⟩

/-- lg(rho^2/r^2) <= 2 i gives 2^-i <= min(1, r/rho); i = ceil(max(0, lg(rho^2/r^2))/2) satisfies the hypothesis. -/
theorem cell_le (ρ r : ℝ) (i : ℕ) (hρ : 0 < ρ) (hr : 0 < r) (hi : Real.logb 2 (ρ ^ 2 / r ^ 2) ≤ 2 * i) :
    (2 : ℝ) ^ (-(i : ℤ)) ≤ min 1 (r / ρ) := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp hi
  have e : (2 : ℝ) ^ (2 * (i : ℝ)) = ((2:ℝ) ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm i 2, ← Real.rpow_natCast]; push_cast; rfl
  rw [e, ← div_pow] at h
  have h2 : ρ / r ≤ 2 ^ i := (abs_le_of_sq_le_sq' h (by positivity)).2
  have hp : (0:ℝ) < 2 ^ i := by positivity
  rw [zpow_neg, zpow_natCast]
  refine le_min (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_
  rw [div_le_iff₀ hr] at h2
  rw [le_div_iff₀ hρ, inv_mul_le_iff₀ hp]; exact h2

/-- per-place bound: with p = -<s,u>/|s|^2, |b| <= G |c - p| / rho (when s != 0)  ==>  |b a s| <= (G/rho) |a (u + c s)|. -/
theorem mult_place {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u s : E) (c a b : ℂ) (G ρ : ℝ)
    (hG : 0 ≤ G) (hρ : 0 < ρ)
    (hb : s ≠ 0 → ‖b‖ ≤ G * (‖c - (-(inner ℂ s u) / ((‖s‖ : ℂ) ^ 2))‖ / ρ)) :
    ‖(b * a) • s‖ ≤ G / ρ * ‖a • (u + c • s)‖ := by
  by_cases hs : s = 0
  · subst hs; simp; positivity
  have h := proj_inf u s c hs
  have hb := hb hs
  rw [norm_smul, norm_smul, norm_mul]
  set D := ‖c - (-(inner ℂ s u) / ((‖s‖ : ℂ) ^ 2))‖
  calc ‖b‖ * ‖a‖ * ‖s‖ ≤ G * (D / ρ) * ‖a‖ * ‖s‖ := by gcongr
    _ = G / ρ * (‖a‖ * (‖s‖ * D)) := by ring
    _ ≤ _ := by gcongr

#print axioms coset_val
#print axioms coset_pair
#print axioms coset_dedekind
#print axioms coset_crt
#print axioms proj_inf
#print axioms binding
#print axioms three_answers
#print axioms den_sum
#print axioms mult_ideal_exists
#print axioms cell_le
#print axioms mult_place
end FoldExtraction
