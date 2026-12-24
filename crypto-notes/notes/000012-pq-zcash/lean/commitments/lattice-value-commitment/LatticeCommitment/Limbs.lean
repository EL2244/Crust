import Mathlib.Tactic

/-! Limbs and carries (Section A and Lemma 1). -/
open Finset

namespace LatticeCommitment

/-- The base of the limbs. -/
def β : ℤ := 2 ^ 16

/-- The value that four limbs represent. -/
def val (x : Fin 4 → ℤ) : ℤ := ∑ j : Fin 4, β ^ (j : ℕ) * x j

/-- Carries. -/
def Λ (k : Fin 3 → ℤ) : Fin 4 → ℤ := ![-β * k 0, k 0 - β * k 1, k 1 - β * k 2, k 2]

/-- The fixed representation of a public balance: the digits of |b|, times the sign of b. -/
def lim (b : ℤ) : Fin 4 → ℤ := fun j => b.sign * (|b| / β ^ (j : ℕ) % β)

/-- All entries are at most B in size. -/
def Bdd {ι : Type*} (B : ℤ) (x : ι → ℤ) : Prop := ∀ j, |x j| ≤ B

/-- The bound X on limbs. -/
def Xb : ℤ := 128 * β

/-- The bound k_b on carries at arity N. -/
def kb (N : ℕ) : ℤ := 128 * (N + 2)

theorem val_eq (x : Fin 4 → ℤ) : val x = x 0 + 2 ^ 16 * x 1 + 2 ^ 32 * x 2 + 2 ^ 48 * x 3 := by
  simp [val, Fin.sum_univ_four, β]

theorem val_add (x y : Fin 4 → ℤ) : val (x + y) = val x + val y := by simp [val_eq]; ring

theorem val_sub (x y : Fin 4 → ℤ) : val (x - y) = val x - val y := by simp [val_eq]; ring

theorem val_zero : val 0 = 0 := by simp [val_eq]

theorem val_Λ (k : Fin 3 → ℤ) : val (Λ k) = 0 := by simp [val_eq, Λ, β]; ring

theorem val_lim {b : ℤ} (hb : |b| < 2 ^ 63) : val (lim b) = b := by
  have h0 := abs_nonneg b
  have : val (lim b) = b.sign * |b| := by
    simp only [val_eq, lim, β]
    generalize |b| = a at *
    norm_num
    have : a % 65536 + 65536 * (a / 65536 % 65536) + 4294967296 * (a / 4294967296 % 65536)
      + 281474976710656 * (a / 281474976710656 % 65536) = a := by omega
    linear_combination b.sign * this
  rw [this, Int.sign_mul_abs]

theorem lim_lt (b : ℤ) (j : Fin 4) : |lim b j| < β := by
  have h1 := Int.emod_nonneg (|b| / β ^ (j : ℕ)) (show β ≠ 0 by decide)
  have h2 := Int.emod_lt_of_pos (|b| / β ^ (j : ℕ)) (show 0 < β by decide)
  rw [lim, abs_mul, abs_of_nonneg h1]
  have : |b.sign| ≤ 1 := by rcases lt_trichotomy b 0 with h | h | h <;> simp [h, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  nlinarith [abs_nonneg b.sign]

/-- **Lemma 1, carries.** -/
theorem carries {N : ℕ} (hN : (N : ℤ) ≤ β - 2) {D : Fin 4 → ℤ} (h0 : val D = 0)
    (hD : Bdd ((N + 1) * Xb) D) : ∃ k, Bdd (kb N) k ∧ D = Λ k := by
  have d0 := abs_le.1 (hD 0); have d1 := abs_le.1 (hD 1); have d2 := abs_le.1 (hD 2)
  rw [val_eq] at h0
  simp only [Xb, β] at *
  refine ⟨![D 1 + 2 ^ 16 * D 2 + 2 ^ 32 * D 3, D 2 + 2 ^ 16 * D 3, D 3], fun j => ?_, ?_⟩
  · fin_cases j <;> simp [kb, abs_le] <;> omega
  · funext j; fin_cases j <;> simp [Λ, β] <;> omega

#print axioms val_lim
#print axioms lim_lt
#print axioms carries
end LatticeCommitment
