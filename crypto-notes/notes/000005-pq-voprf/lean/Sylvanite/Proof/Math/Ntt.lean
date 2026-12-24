import Sylvanite.Spec.Math.Ntt
import Sylvanite.Spec.Ntt
/-!
The NTT of a coefficient vector as evaluations at the NTT points, and conjugation in the negacyclic ring: it evaluates
at inverses and gives adjoints for the inner product of coefficient vectors.
-/
open Polynomial
namespace Sylvanite

theorem brv_compl {n k : ℕ} (hk : k < 2 ^ n) : brv n (2 ^ n - 1 - k) + brv n k + 1 = 2 ^ n := by
  induction n generalizing k with
  | zero => simp [brv]
  | succ n ih =>
    have h := @ih (k / 2) (by omega)
    have e : (2 ^ (n + 1) - 1 - k) / 2 = 2 ^ n - 1 - k / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one k with f | f
    · have g : (2 ^ (n + 1) - 1 - k) % 2 = 1 := by omega
      simp only [brv, e, f, g]; omega
    · have g : (2 ^ (n + 1) - 1 - k) % 2 = 0 := by omega
      simp only [brv, e, f, g]; omega

namespace Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

theorem ntt_ofCoeff (logn : ℕ) (ψ : A) (h : ψ ^ N = -1) (c : Fin N → A) (i : Fin N) :
    ntt logn ψ h (ofCoeff c) i = ∑ j, c j * nttPoint logn ψ i ^ (j : ℕ) := by
  rw [ntt_apply, evalAt_ofCoeff]; rfl

variable [NeZero N]

theorem conj_x : conj (x A N) = x A N ^ (2 * N - 1) := evalAt_x _ _ _

theorem conj_of (c : A) : conj (AdjoinRoot.of _ c : Neg A N) = AdjoinRoot.of _ c := evalAt_of _ _ _ _

theorem conj_smul (c : A) (a : Neg A N) : conj (c • a) = c • conj a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, conj_of]

theorem x_mul_conj_x : x A N * conj (x A N) = 1 := by
  have := NeZero.ne N
  rw [conj_x, ← pow_succ', show 2 * N - 1 + 1 = N * 2 by omega, pow_mul, x_pow]; simp

theorem conj_conj (a : Neg A N) : conj (conj a) = a := by
  have : (conj.comp conj : Neg A N →+* Neg A N) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · ext c; simp [conj_of]
    · have h1 := congrArg conj (x_mul_conj_x (A := A) (N := N))
      rw [map_mul, map_one] at h1
      show conj (conj (x A N)) = x A N
      linear_combination x A N * h1 - conj (conj (x A N)) * x_mul_conj_x (A := A) (N := N)
  exact DFunLike.congr_fun this a

theorem x_pow_mul_conj {i j : ℕ} (h : j ≤ i) : x A N ^ i * conj (x A N ^ j) = x A N ^ (i - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [map_pow, pow_add, mul_right_comm, ← mul_pow, x_mul_conj_x]; simp

theorem conj_x_pow {j : ℕ} (h : j ≤ N) : conj (x A N ^ j) = -x A N ^ (N - j) := by
  rw [← x_pow_mul_conj h, x_pow]; ring

/-- Evaluating the conjugate at `y` is evaluating at `y⁻¹`. -/
theorem evalAt_conj (f : A →+* B) {y z : B} (hy : y ^ N = -1) (hz : z ^ N = -1) (h : y * z = 1)
    (a : Neg A N) : evalAt f y hy (conj a) = evalAt f z hz a := by
  have : (evalAt f y hy).comp conj = evalAt f z hz := by
    apply AdjoinRoot.ringHom_ext
    · ext c; simp [conj_of, evalAt_of]
    · have h1 := congrArg (evalAt f y hy) (x_mul_conj_x (A := A) (N := N))
      rw [map_mul, map_one, evalAt_x] at h1
      show evalAt f y hy (conj (x A N)) = evalAt f z hz (x A N)
      rw [evalAt_x]
      linear_combination z * h1 - evalAt f y hy (conj (x A N)) * h
  exact DFunLike.congr_fun this a

/-- The coefficients of the conjugate. -/
theorem coeff_conj (a : Neg A N) (j : Fin N) :
    coeff (conj a) j = if j = 0 then coeff a 0 else -coeff a (-j) := by
  have key : ∀ k : Fin N, coeff (conj (x A N ^ (k : ℕ))) j =
      if j = 0 then (if k = 0 then 1 else 0) else if k = -j then -1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have := coeff_x_pow (A := A) (0 : Fin N) j
      simp only [Fin.val_zero, pow_zero, map_one] at this ⊢
      rw [this]; by_cases hj : j = 0 <;> simp [hj, eq_comm]
    · have e : N - (k : ℕ) = (-k : Fin N) := by rw [Fin.val_neg, if_neg hk]
      rw [conj_x_pow k.2.le, map_neg, Pi.neg_apply, e, coeff_x_pow]
      by_cases hj : j = 0
      · simp [hj, hk, eq_comm]
      · simp only [hj, if_false, ← neg_eq_iff_eq_neg (a := k), eq_comm (a := j)]
        split_ifs <;> simp
  conv_lhs => rw [← ofCoeff_coeff a]
  simp only [ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, conj_smul, map_smul,
    Finset.sum_apply, Pi.smul_apply, key, smul_eq_mul]
  split_ifs <;> simp

/-- The inner product of coefficient vectors is the constant coefficient of `u * conj v`. -/
theorem dot_eq (u v : Neg A N) : coeff u ⬝ᵥ coeff v = coeff (u * conj v) 0 := by
  have key : ∀ i j : Fin N, coeff (x A N ^ (i : ℕ) * conj (x A N ^ (j : ℕ))) 0 =
      if i = j then 1 else 0 := by
    intro i j
    have hi := i.2; have hj := j.2
    by_cases h : (j : ℕ) ≤ i
    · have := coeff_x_pow (A := A) (⟨i - j, by omega⟩ : Fin N) 0
      rw [x_pow_mul_conj h, this]
      simp only [Fin.ext_iff, Fin.val_zero]
      exact if_congr (by omega) rfl rfl
    · have := coeff_x_pow (A := A) (⟨i + (N - j), by omega⟩ : Fin N) 0
      rw [conj_x_pow hj.le, mul_neg, ← pow_add, map_neg, Pi.neg_apply, this]
      simp only [Fin.ext_iff, Fin.val_zero]
      rw [if_neg (by omega), if_neg (by omega), neg_zero]
  conv_rhs => rw [← ofCoeff_coeff u, ← ofCoeff_coeff v]
  simp only [ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, conj_smul, Finset.sum_mul,
    Finset.mul_sum, smul_mul_smul_comm, map_smul, Finset.sum_apply, Pi.smul_apply, key, smul_eq_mul]
  simp [dotProduct]

/-- On coefficient vectors, the adjoint of multiplication by `a` is multiplication by `conj a`. -/
theorem dot_mul (a b c : Neg A N) : coeff (a * b) ⬝ᵥ coeff c = coeff b ⬝ᵥ coeff (conj a * c) := by
  rw [dot_eq, dot_eq, map_mul conj, conj_conj, mul_comm a b, mul_assoc]

end Neg

/-- The hypotheses hold for a small case. -/
example : ((4 : ZMod 17) ^ 2 ^ 1 = -1) ∧ (-1 : ZMod 17) ≠ 1 := by decide

end Sylvanite
