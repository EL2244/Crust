import NistP.Spec.Curve
import Mathlib.Data.Int.ModEq

/-!
# Groups in which every element is killed by one prime

The techniques of signature verification need of the group of points only that it is commutative
and that `n P = 0` for a prime `n`. Scalars are integers, as in code.
-/
namespace NistP

/-- `n` is prime and `n P = 0` for every element `P` of the commutative group `A`. -/
structure PrimeExponent (n : ℕ) (A : Type*) [AddCommGroup A] : Prop where
  prime : n.Prime
  smul_eq_zero : ∀ P : A, n • P = 0

namespace PrimeExponent
variable {n : ℕ} {A : Type*} [AddCommGroup A] (h : PrimeExponent n A)
include h

theorem zsmul_eq_zero_of_dvd {k : ℤ} (hk : (n : ℤ) ∣ k) (P : A) : k • P = 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [mul_comm, mul_smul, natCast_zsmul, h.smul_eq_zero, smul_zero]

/-- Congruent scalars give the same multiple. -/
theorem zsmul_congr {a b : ℤ} (hab : a ≡ b [ZMOD n]) (P : A) : a • P = b • P := by
  have := h.zsmul_eq_zero_of_dvd hab.dvd P
  rw [sub_smul, sub_eq_zero] at this
  exact this.symm

theorem zsmul_eq_zero_iff {k : ℤ} {P : A} : k • P = 0 ↔ (n : ℤ) ∣ k ∨ P = 0 := by
  constructor
  · intro hk
    by_cases hP : P = 0
    · exact .inr hP
    · left
      have hd : addOrderOf P ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (h.smul_eq_zero P)
      rcases (Nat.dvd_prime h.prime).1 hd with h1 | h1
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h1) hP
      · rw [← h1]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hk
  · rintro (hk | rfl)
    · exact h.zsmul_eq_zero_of_dvd hk P
    · exact smul_zero k

/-- A scalar that is not `0` modulo `n` can be cancelled. -/
theorem zsmul_eq_zero_iff_of_not_dvd {k : ℤ} (hk : ¬ (n : ℤ) ∣ k) {P : A} : k • P = 0 ↔ P = 0 := by
  rw [h.zsmul_eq_zero_iff]; tauto

/-- Equal multiples of a non-zero element have congruent scalars. -/
theorem zsmul_eq_zsmul_iff {a b : ℤ} {P : A} (hP : P ≠ 0) : a • P = b • P ↔ a ≡ b [ZMOD n] := by
  rw [eq_comm, ← sub_eq_zero, ← sub_smul, h.zsmul_eq_zero_iff, Int.modEq_iff_dvd]; tauto

end PrimeExponent

/-- A non-zero integer below `n` in size is not a multiple of `n`. -/
theorem not_dvd_of_abs_lt {n : ℕ} {v : ℤ} (h0 : v ≠ 0) (hv : |v| < n) : ¬ (n : ℤ) ∣ v :=
  fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd hv)

/-- Congruent integers that differ by less than `n` are equal. -/
theorem eq_of_modEq_of_abs_sub_lt {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD n]) (hab : |b - a| < n) :
    a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h.dvd hab)).symm

theorem Curve.primeExponent (C : Curve) : PrimeExponent C.n C.Point := ⟨C.n_prime, C.n_smul⟩

/-- A small instance, for examples. -/
theorem primeExponent_zmod (n : ℕ) (hn : n.Prime) : PrimeExponent n (ZMod n) :=
  ⟨hn, fun P => by simp⟩

end NistP
