import Graupel.Keygen.Checks.Statement
/-! # Balanced ternary digits of a claim's weights -/
noncomputable section
namespace Graupel.Keygen.Checks
open Classical

/-- One step of balanced ternary: the value less its balanced residue, over 3. -/
def step (u : ℤ) : ℤ := (u - bal u) / 3

theorem bal_abs (v : ℤ) : |bal v| ≤ 1 := by unfold bal; rw [Int.abs_eq_natAbs]; omega

theorem digit_zero (v : ℤ) : digit v 0 = bal v := rfl
theorem digit_succ (v : ℤ) (k : ℕ) : digit v (k + 1) = digit (step v) k := by
  unfold digit; rw [Function.iterate_succ_apply]; rfl

theorem digit_abs (v : ℤ) (k : ℕ) : |digit v k| ≤ 1 := bal_abs _

theorem bal_step (v : ℤ) : v = bal v + 3 * step v := by unfold step bal; omega

theorem step_small (v N : ℤ) (hN : N % 2 = 1) (h : 2 * |v| ≤ 3 * N - 1) : 2 * |step v| ≤ N - 1 := by
  unfold step bal; simp only [Int.abs_eq_natAbs] at *; omega

/-- A value of size at most (3^K - 1)/2 is the weighted sum of its K balanced ternary digits. -/
theorem digits_sum : ∀ (K : ℕ) (v : ℤ), 2 * |v| ≤ 3 ^ K - 1 → ∑ k : Fin K, 3 ^ (k : ℕ) * digit v k = v
  | 0, v, h => by simp only [pow_zero, sub_self, Int.abs_eq_natAbs] at h; simp; omega
  | K + 1, v, h => by
    have hN : ((3 : ℤ) ^ K) % 2 = 1 := by
      exact Int.odd_iff.mp (Odd.pow (by decide))
    have hs := step_small v (3 ^ K) hN (by rw [pow_succ] at h; linarith)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, digit_zero, Fin.val_succ, digit_succ, pow_succ]
    have := digits_sum K (step v) hs
    rw [show ∑ x : Fin K, 3 ^ (x : ℕ) * 3 * digit (step v) x = 3 * ∑ x : Fin K, 3 ^ (x : ℕ) * digit (step v) x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, this]
    exact (bal_step v).symm

theorem valMinAbs_small {p : ℕ} (hp : 0 < p) (w : ZMod p) : 2 * |w.valMinAbs| ≤ 3 ^ Nat.clog 3 p - 1 := by
  have : NeZero p := ⟨hp.ne'⟩
  have h1 := ZMod.natAbs_valMinAbs_le w
  have h2 : (p : ℤ) ≤ 3 ^ Nat.clog 3 p := by exact_mod_cast Nat.le_pow_clog (by norm_num) p
  have h3 : ((3 : ℤ) ^ Nat.clog 3 p) % 2 = 1 := Int.odd_iff.mp (Odd.pow (by decide))
  rw [Int.abs_eq_natAbs]
  omega

theorem digits_holds : Digits := by
  intro P' p ι _ w z mask Z J hp hz hJ hJ0 hP
  have hZ0 : 0 ≤ Z := le_trans (Finset.sum_nonneg fun i _ => abs_nonneg (z i)) hz
  have : NeZero P' := ⟨by intro h0; rw [h0] at hP; push_cast at hP; linarith⟩
  have hI : ∀ k : Fin (Nat.clog 3 p), |∑ i, digit (w i).valMinAbs k * z i| ≤ Z := fun k =>
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (digit_abs _ _))).trans hz
  have hk : ∀ k, (digitSum w z mask k).valMinAbs = (∑ i, digit (w i).valMinAbs k * z i) + (mask k).valMinAbs := by
    intro k
    have h1 := abs_le.1 (hI k)
    have h2 := abs_le.1 (hJ k)
    have hsum : mask k = (((digitSum w z mask k).valMinAbs - ∑ i, digit (w i).valMinAbs k * z i : ℤ) : ZMod P') := by
      rw [Int.cast_sub, ZMod.coe_valMinAbs]; unfold digitSum; ring
    have := (ZMod.valMinAbs_spec (mask k) _).2 ⟨hsum, by constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
    linarith
  unfold joined
  simp only [hk, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [show ∑ k : Fin (Nat.clog 3 p), 3 ^ (k : ℕ) * ∑ i, digit (w i).valMinAbs k * z i =
      ∑ i, (∑ k : Fin (Nat.clog 3 p), 3 ^ (k : ℕ) * digit (w i).valMinAbs k) * z i by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring]
  exact Finset.sum_congr rfl fun i _ => by rw [digits_sum _ _ (valMinAbs_small hp (w i))]
end Graupel.Keygen.Checks
