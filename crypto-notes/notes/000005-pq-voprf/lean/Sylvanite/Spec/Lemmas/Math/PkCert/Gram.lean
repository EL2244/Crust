import Sylvanite.Spec.Ntt
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ring
/-!
Facts about `evalAt f y` with y^N = -1: values on `x`, constants and coefficient sums; `conj` as evaluation at y' with
y*y' = 1; `Neg.map` commuting with `conj` and `coeff`.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

theorem evalAt_x (f : A →+* B) (y : B) (hy : y ^ N = -1) : evalAt f y hy (x A N) = y :=
  AdjoinRoot.lift_root _

theorem evalAt_of (f : A →+* B) (y : B) (hy : y ^ N = -1) (a : A) :
    evalAt f y hy (AdjoinRoot.of _ a) = f a := AdjoinRoot.lift_of _

theorem evalAt_smul (f : A →+* B) (y : B) (hy : y ^ N = -1) (a : A) (z : Neg A N) :
    evalAt f y hy (a • z) = f a * evalAt f y hy z := by
  rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, evalAt_of]

theorem evalAt_ofCoeff (f : A →+* B) (y : B) (hy : y ^ N = -1) (c : Fin N → A) :
    evalAt f y hy (ofCoeff c) = ∑ i, f (c i) * y ^ (i : ℕ) := by
  simp only [ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, map_sum, evalAt_smul, map_pow, evalAt_x]

theorem evalAt_eq_sum [NeZero N] (f : A →+* B) (y : B) (hy : y ^ N = -1) (a : Neg A N) :
    evalAt f y hy a = ∑ i, f (coeff a i) * y ^ (i : ℕ) := by
  conv_lhs => rw [← ofCoeff_coeff a, evalAt_ofCoeff]

/-- Two ring maps out of `Neg A N` that agree on constants and on `X` are equal. -/
theorem hom_ext {φ ψ : Neg A N →+* B} (h₁ : ∀ a, φ (AdjoinRoot.of _ a) = ψ (AdjoinRoot.of _ a))
    (h₂ : φ (x A N) = ψ (x A N)) : φ = ψ :=
  AdjoinRoot.ringHom_ext (RingHom.ext h₁) h₂

variable [NeZero N]

theorem evalAt_conj (f : A →+* B) (y y' : B) (hy : y ^ N = -1) (hy' : y' ^ N = -1)
    (h : y * y' = 1) (a : Neg A N) : evalAt f y hy (conj a) = evalAt f y' hy' a := by
  have : (evalAt f y hy).comp conj = evalAt f y' hy' := by
    refine hom_ext (fun a => ?_) ?_
    · simp [conj, evalAt_of]
    · simp only [RingHom.comp_apply, conj, evalAt_x, map_pow]
      have h2 : y ^ (2 * N - 1) * y = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := NeZero.ne N; omega), pow_mul', hy]; simp
      calc y ^ (2 * N - 1) = y ^ (2 * N - 1) * (y * y') := by rw [h, mul_one]
        _ = y' := by rw [← mul_assoc, h2, one_mul]
  exact RingHom.congr_fun this a

theorem map_conj (f : A →+* B) (a : Neg A N) : Neg.map f (conj a) = conj (Neg.map f a) := by
  have : (Neg.map f).comp conj = (conj (A := B) (N := N)).comp (Neg.map f) := by
    refine hom_ext (fun a => ?_) ?_
    · simp [conj, Neg.map, evalAt_of]
    · simp [conj, Neg.map, evalAt_x]
  exact RingHom.congr_fun this a

theorem coeff_map (f : A →+* B) (a : Neg A N) (i : Fin N) : coeff (Neg.map f a) i = f (coeff a i) := by
  have : Neg.map f a = ofCoeff fun i => f (coeff a i) := by
    rw [Neg.map, evalAt_eq_sum]
    simp [ofCoeff, Algebra.smul_def]
  rw [this, coeff_ofCoeff]

end Sylvanite.Math.PkCert
