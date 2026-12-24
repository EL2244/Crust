import Mathlib
/-! R[X]/(X^d + 1) with the coefficient norm: Parseval over the places. Ring lemmas only. -/
open Finset Module
namespace NegacyclicNorm
structure Neg (d : ℕ) (K : Type*) [CommRing K] [Algebra ℝ K] where
  b : Basis (Fin d) ℝ K
  X : K
  hb : ∀ i, b i = X ^ (i : ℕ)
  hX : X ^ d = -1

variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)

def Neg.R : Subalgebra ℤ K := Algebra.adjoin ℤ {P.X}
noncomputable def Neg.nrm (x : K) : ℝ := Real.sqrt (∑ i, P.b.repr x i ^ 2)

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

end NegacyclicNorm
