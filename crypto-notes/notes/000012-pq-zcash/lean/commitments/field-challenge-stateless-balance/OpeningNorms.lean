import Mathlib
/-! Norm lemmas and the algebra of two openings, in K = ℝ[X]/(X^d+1) ⊇ R = ℤ[X] with the
coefficient l2 norm. -/
open Finset Module
namespace OneWordPerRow

structure Neg (d : ℕ) (K : Type*) [CommRing K] [Algebra ℝ K] where
  b : Basis (Fin d) ℝ K
  X : K
  hb : ∀ i, b i = X ^ (i : ℕ)
  hX : X ^ d = -1

variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)

def Neg.R : Subalgebra ℤ K := Algebra.adjoin ℤ {P.X}
noncomputable def Neg.nrm (x : K) : ℝ := Real.sqrt (∑ i, P.b.repr x i ^ 2)

theorem pow_eq (n : ℕ) :
    P.X ^ n = ((-1 : ℝ) ^ (n / d)) • P.b ⟨n % d, Nat.mod_lt _ (NeZero.pos d)⟩ := by
  rw [P.hb, Algebra.smul_def, map_pow, map_neg, map_one, ← P.hX, ← pow_mul, ← pow_add]
  simp only [Nat.div_add_mod]

theorem int_coeff (x : K) (hx : x ∈ P.R) (k : Fin d) : ∃ n : ℤ, P.b.repr x k = n := by
  have : x ∈ Submodule.span ℤ (Submonoid.closure {P.X} : Set K) := by
    rw [← Algebra.adjoin_eq_span]; exact hx
  clear hx
  induction this using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hy
    rw [pow_eq, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs
    · exact ⟨(-1) ^ (n / d), by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
    exact ⟨a + b, by simp [ha, hb]⟩
  | smul t y _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨t * a, by rw [map_zsmul, Finsupp.smul_apply, ha]; simp⟩

/-- |(c f)_k| ≤ |c| |f| (negacyclic convolution, Cauchy-Schwarz). -/
theorem coeff_mul_le (c f : K) (k : Fin d) : |P.b.repr (c * f) k| ≤ P.nrm c * P.nrm f := by
  have hm : ∀ i j : Fin d, P.b i * P.b j = ((-1 : ℝ) ^ ((i + j : ℕ) / d)) • P.b (i + j) := by
    intro i j
    rw [P.hb, P.hb, ← pow_add, pow_eq]; rfl
  have e : P.b.repr (c * f) k = ∑ i, P.b.repr c i *
      ((-1 : ℝ) ^ (((i:ℕ) + (k - i : Fin d)) / d) * P.b.repr f (k - i)) := by
    conv_lhs => rw [← P.b.sum_repr c, ← P.b.sum_repr f, sum_mul_sum]
    simp only [smul_mul_smul_comm, hm, map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (k - i)]
    · rw [ite_eq_left (by abel)]; ring
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (by rw [← h]; abel))]; ring
    · simp
  rw [Neg.nrm, Neg.nrm, ← Real.sqrt_mul (by positivity), e]
  apply Real.abs_le_sqrt
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  rw [← (Equiv.subLeft k).sum_comp (fun j => P.b.repr f j ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

theorem cross_le (c c' f f' : K) (τ β : ℝ) (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ)
    (h3 : P.nrm f ≤ β) (h4 : P.nrm f' ≤ β) (k : Fin d) :
    |P.b.repr (c' * f - c * f') k| ≤ 2 * τ * β := by
  have n0 : ∀ x, 0 ≤ P.nrm x := fun x => Real.sqrt_nonneg _
  rw [map_sub, Finsupp.sub_apply]
  have a := (coeff_mul_le P c' f k).trans (mul_le_mul h2 h3 (n0 _) ((n0 _).trans h2))
  have b := (coeff_mul_le P c f' k).trans (mul_le_mul h1 h4 (n0 _) ((n0 _).trans h1))
  have := abs_sub (P.b.repr (c' * f) k) (P.b.repr (c * f') k)
  linarith

theorem small_zero (x : K) (hx : x ∈ P.R) (h : ∀ k, |P.b.repr x k| < 1) : x = 0 := by
  apply P.b.repr.injective
  ext k
  obtain ⟨n, hn⟩ := int_coeff P x hx k
  have := h k
  rw [hn] at this ⊢
  have : |n| < 1 := by exact_mod_cast this
  have : n = 0 := Int.abs_lt_one_iff.mp this
  simp [this]

variable {N : Type*} [Fintype N]
/-- one row of an opening: c u/D = G<a,z>/q + f - I (a := G a/q, u := u/D arbitrary in K). -/
def Row (a : N → K) (u : K) (c : P.R) (z : N → P.R) (f : K) (I : P.R) : Prop :=
  (c : K) * u = ∑ k, a k * (z k : K) + f - I

omit [NeZero d] in
/-- algebra of two openings: G<a,w>/q + x = c'I - cI' ∈ R, w = c'z - cz', x = c'f - cf'; u cancels. -/
theorem cross_eq (a : N → K) (u : K) (c c' I I' : P.R) (z z' : N → P.R) (f f' : K)
    (h : Row P a u c z f I) (h' : Row P a u c' z' f' I') :
    ∑ k, a k * ((c' * z k - c * z' k : P.R) : K) + (c' * f - c * f')
      = ((c' * I - c * I' : P.R) : K) := by
  unfold Row at h h'
  have e : ∑ k, a k * ((c' * z k - c * z' k : P.R) : K)
      = c' * ∑ k, a k * (z k : K) - c * ∑ k, a k * (z' k : K) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [e]; push_cast
  linear_combination (c : K) * h' - (c' : K) * h

/-- Two openings with one slope have one word on a row, when 4τβ < 1. -/
theorem cover_lemma {F : Type*} [Field F] (phi : P.R →+* F) (a : N → K) (u : K) (τ β : ℝ)
    (hτβ : 4 * τ * β < 1) (c c' I I' : P.R) (z z' : N → P.R) (f f' : K)
    (h : Row P a u c z f I) (h' : Row P a u c' z' f' I') (hc : phi c ≠ 0) (hc' : phi c' ≠ 0)
    (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ) (h3 : P.nrm f ≤ 2 * β) (h4 : P.nrm f' ≤ 2 * β)
    (slope : ∀ k, c' * z k = c * z' k) : - phi I / phi c = - phi I' / phi c' := by
  have e := cross_eq P a u c c' I I' z z' f f' h h'
  simp only [slope, sub_self, ZeroMemClass.coe_zero, mul_zero, sum_const_zero, zero_add] at e
  have z0 : ((c' * I - c * I' : P.R) : K) = 0 := by
    refine small_zero P _ (c' * I - c * I').2 fun k => ?_
    rw [← e]
    have := cross_le P c c' f f' τ (2 * β) h1 h2 h3 h4 k
    linarith
  have z1 : c' * I - c * I' = 0 := Subtype.ext z0
  have := congrArg phi z1
  rw [map_sub, map_mul, map_mul, map_zero] at this
  field_simp
  linear_combination - this

/-- two slopes and q > 2τBz give w ≠ 0 mod q. -/
theorem w_ne_mod (q : ℕ) (τ Bz : ℝ) (hq : 2 * τ * Bz < q) (c c' z z' : P.R)
    (h1 : P.nrm c ≤ τ) (h2 : P.nrm c' ≤ τ) (h3 : P.nrm z ≤ Bz) (h4 : P.nrm z' ≤ Bz)
    (hne : c' * z ≠ c * z') : ¬ (q : P.R) ∣ c' * z - c * z' := by
  rintro ⟨y, hy⟩
  have hy' : (c' : K) * z - c * z' = (q : ℝ) • (y : K) := by
    have := congrArg Subtype.val hy
    push_cast at this
    rw [this, Algebra.smul_def]; simp
  have : (y : K) = 0 := small_zero P _ y.2 fun k => by
    have := cross_le P c c' z z' τ Bz h1 h2 h3 h4 k
    rw [hy', map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at this
    have q0 : (0:ℝ) ≤ q := by positivity
    by_contra hk
    push Not at hk
    nlinarith
  have : y = 0 := Subtype.ext this
  exact hne (sub_eq_zero.mp (by rw [hy, this, mul_zero]))

/-- |x|^2 = mean over the d places X ↦ ω^(2j+1) of |x_v|^2. -/
theorem parseval (ω : ℂ) (hω : IsPrimitiveRoot ω (2 * d)) (v : Fin d → K →ₐ[ℝ] ℂ)
    (hv : ∀ j, v j P.X = ω ^ (2 * (j : ℕ) + 1)) (x : K) :
    ∑ j, ‖v j x‖ ^ 2 = d * P.nrm x ^ 2 := by
  have d0 := NeZero.pos d
  have n1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have w0 : ω ≠ 0 := hω.ne_zero (by omega)
  have cj : (starRingEnd ℂ) ω = ω⁻¹ := (Complex.inv_eq_conj n1).symm
  have orth : ∀ i k : Fin d, ∑ j : Fin d, (ω ^ (2 * (j:ℕ) + 1)) ^ (i:ℕ) * (ω⁻¹ ^ (2 * (j:ℕ) + 1)) ^ (k:ℕ)
      = if i = k then (d : ℂ) else 0 := by
    intro i k
    set s := ω ^ (i:ℕ) * ω⁻¹ ^ (k:ℕ) with hs
    have e : ∀ j : ℕ, (ω ^ (2 * j + 1)) ^ (i:ℕ) * (ω⁻¹ ^ (2 * j + 1)) ^ (k:ℕ) = s * (s ^ 2) ^ j := by
      intro j; rw [hs]; ring
    simp only [e]
    split_ifs with h
    · have : s = 1 := by rw [hs, h, ← mul_pow, mul_inv_cancel₀ w0, one_pow]
      simp [this]
    · have h1 : s ^ 2 ≠ 1 := by
        intro h1
        have : ω ^ (2 * (i:ℕ)) = ω ^ (2 * (k:ℕ)) := by
          have : ω ^ (2 * (i:ℕ)) = s ^ 2 * ω ^ (2 * (k:ℕ)) := by
            rw [hs, inv_pow]; field_simp; ring
          rw [this, h1, one_mul]
        have := hω.pow_inj (by have := i.2; omega) (by have := k.2; omega) this
        exact h (Fin.ext (by omega))
      have h2 : (s ^ 2) ^ d = 1 := by
        have : (s ^ 2) ^ d = (ω ^ (2 * d)) ^ (i:ℕ) * ((ω ^ (2 * d))⁻¹) ^ (k:ℕ) := by
          rw [hs, ← inv_pow]; ring
        rw [this, hω.pow_eq_one]; simp
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (s ^ 2) ^ j), geom_sum_eq h1, h2]; simp
  have ex : ∀ j, v j x = ∑ i, (P.b.repr x i : ℂ) * (ω ^ (2 * (j:ℕ) + 1)) ^ (i:ℕ) := by
    intro j
    conv_lhs => rw [← P.b.sum_repr x]
    simp [P.hb, hv]
  rw [Neg.nrm, Real.sq_sqrt (by positivity)]
  apply Complex.ofReal_injective
  push_cast
  have : ∀ j, ((‖v j x‖ : ℂ)) ^ 2 = ∑ i, ∑ k, (P.b.repr x i : ℂ) * P.b.repr x k *
      ((ω ^ (2 * (j:ℕ) + 1)) ^ (i:ℕ) * (ω⁻¹ ^ (2 * (j:ℕ) + 1)) ^ (k:ℕ)) := by
    intro j
    rw [← Complex.mul_conj', ex, map_sum, sum_mul_sum]
    simp only [map_mul, map_pow, cj, Complex.conj_ofReal]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  simp only [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, orth]
  simp; ring

open Polynomial in
/-- the places exist. -/
theorem places : ∃ (ω : ℂ) (v : Fin d → K →ₐ[ℝ] ℂ), IsPrimitiveRoot ω (2 * d) ∧
    ∀ j, v j P.X = ω ^ (2 * (j : ℕ) + 1) := by
  have d0 := NeZero.pos d
  have hω := Complex.isPrimitiveRoot_exp (2 * d) (by omega)
  generalize Complex.exp _ = ω at hω
  let pb : PowerBasis ℝ K := ⟨P.X, d, P.b, P.hb⟩
  have hm : (X ^ d + C 1 : ℝ[X]) = minpoly ℝ pb.gen :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
      (monic_X_pow_add_C 1 (NeZero.ne d)) (minpoly.dvd _ _ (by simp [pb, P.hX]))
      (by rw [natDegree_X_pow_add_C, pb.natDegree_minpoly])
  have h1 : ω ^ d = -1 := (hω.pow (by omega) (mul_comm 2 d)).eq_neg_one_of_two_right
  refine ⟨ω, fun j => pb.lift (ω ^ (2 * (j : ℕ) + 1)) ?_, hω, fun j => pb.lift_gen _ _⟩
  rw [← hm]
  simp only [map_add, map_pow, aeval_X, map_one]
  rw [← pow_mul, mul_comm, pow_mul, h1, pow_succ, pow_mul]; simp

/-- units X^i preserve the norm. -/
theorem nrm_X_pow (i : ℕ) (x : K) : P.nrm (P.X ^ i * x) = P.nrm x := by
  obtain ⟨ω, v, hω, hv⟩ := places P
  have d0 : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have n1 : ‖ω‖ = 1 := hω.norm'_eq_one (by have := NeZero.pos d; omega)
  have a := parseval P ω hω v hv (P.X ^ i * x)
  simp only [map_mul, map_pow, hv, norm_mul, norm_pow, n1, one_pow, one_mul] at a
  rw [parseval P ω hω v hv x] at a
  exact ((pow_left_inj₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp
    (mul_left_cancel₀ d0.ne' a)).symm

open Polynomial in
/-- the model exists for every d ≥ 1: ℝ[X]/(X^d+1). -/
noncomputable def std (d : ℕ) [NeZero d] : Neg d (AdjoinRoot (X ^ d + C 1 : ℝ[X])) where
  b := (AdjoinRoot.powerBasis' (monic_X_pow_add_C 1 (NeZero.ne d))).basis.reindex
    (finCongr natDegree_X_pow_add_C)
  X := AdjoinRoot.root _
  hb := fun i => by simp; rfl
  hX := by
    have := AdjoinRoot.eval₂_root (X ^ d + C 1 : ℝ[X])
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_one] at this
    exact eq_neg_of_add_eq_zero_left this

/-- non-vacuity of the hypotheses (d=1, K=ℝ): c=1, c'=2, f=1/20, f'=1/10, I=3, I'=6. -/
noncomputable def one : Neg 1 ℝ := ⟨Basis.singleton _ _, -1, by simp, by simp⟩
example : Row one (fun _ : Unit => 1/2) (-49/20) 1 (fun _ => 1) (1/20) 3 ∧
    Row one (fun _ : Unit => 1/2) (-49/20) 2 (fun _ => 2) (1/10) 6 ∧
    one.nrm 2 ≤ 2 ∧ one.nrm (1/10) ≤ 2 * (1/20) ∧ 4 * (2:ℝ) * (1/20) < 1 := by
  have c2 : ((2 : one.R) : ℝ) = 2 := rfl
  have c3 : ((3 : one.R) : ℝ) = 3 := rfl
  have c6 : ((6 : one.R) : ℝ) = 6 := rfl
  refine ⟨by simp [Row, c3]; norm_num, by simp [Row, c2, c6]; norm_num, by simp [Neg.nrm, one],
    by simp [Neg.nrm, one]; norm_num, by norm_num⟩
#print axioms coeff_mul_le
#print axioms cross_eq
#print axioms cover_lemma
#print axioms w_ne_mod
#print axioms parseval
#print axioms places
#print axioms nrm_X_pow
#print axioms std
end OneWordPerRow
