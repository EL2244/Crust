import Moulin.Proof.Renyi.HLaw
import Moulin.Proof.Renyi.HermMehlerF0

open Finset

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab

namespace Asm

lemma c_zero : law.c rho 0 = 1 := (herm_lowcoeffs Om law rho).1

lemma d_eq {k : ℕ} (hk : k ≠ 0) : law.d rho k = law.c rho k := by simp [Law.d, hk]

lemma partial_le {y M : ℝ} (hy : 0 ≤ y) (hM : HasSum (fun k => law.c rho k ^ 2 * y ^ k) M) (n : ℕ) :
    ∑ k ∈ range n, law.d rho k ^ 2 * y ^ k ≤ M - 1 := by
  have hnn : ∀ k, 0 ≤ law.c rho k ^ 2 * y ^ k := fun k => by positivity
  have h1 : ∑ k ∈ range (n + 1), law.c rho k ^ 2 * y ^ k ≤ M :=
    sum_le_hasSum _ (fun k _ => hnn k) hM
  have h2 : ∑ k ∈ range (n + 1), law.c rho k ^ 2 * y ^ k =
      1 + ∑ k ∈ range n, law.c rho (k + 1) ^ 2 * y ^ (k + 1) := by
    rw [sum_range_succ', c_zero]; ring
  have h3 : ∑ k ∈ range n, law.d rho k ^ 2 * y ^ k ≤ ∑ k ∈ range n, law.c rho (k + 1) ^ 2 * y ^ (k + 1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      have : law.d rho 0 = 0 := by simp [Law.d]
      rw [this]; simp only [ne_eq, zero_pow two_ne_zero, zero_mul, add_zero]
      rw [sum_range_succ]
      have hl : ∀ k ∈ range n, law.d rho (k + 1) ^ 2 * y ^ (k + 1) = law.c rho (k + 1) ^ 2 * y ^ (k + 1) :=
        fun k _ => by rw [d_eq (Nat.succ_ne_zero k)]
      rw [sum_congr rfl hl]
      have := hnn (n + 1)
      linarith
  linarith

end Asm

lemma dbh_d0 : law.d rho 0 = 0 := by simp [Law.d]
lemma dbh_d2 : law.d rho 2 = 0 := by
  rw [Asm.d_eq two_ne_zero]; exact (herm_lowcoeffs Om law rho).2.2.1
lemma dbh_odd (k : ℕ) (hk : Odd k) : law.d rho k = 0 := by
  have : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)
  rw [Asm.d_eq this]; exact (herm_lowcoeffs Om law rho).2.2.2 k hk

end Moulin.Proof.Renyi.H
