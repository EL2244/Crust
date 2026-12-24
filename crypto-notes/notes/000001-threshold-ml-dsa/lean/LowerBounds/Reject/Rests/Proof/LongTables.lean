import LowerBounds.Reject.Masked.Counts.Proof.BestTables
/-! # Test vectors for the least factor at 17 of 25, checked by computing -/
namespace LowerBounds.Reject.Rests.Long
open Finset
open LowerBounds.Reject.Masked.Counts.BestPart (ch)

/-- The weight of a coalition that misses `t` signers, the tested signer among them. -/
def lam (t : ℕ) : ℤ :=
  ([0, 323070977098, 1198618930, 32250356, 2762182, 624176, 304461, 224547, 196008, 183014] : List ℤ).getD t 0

/-- The weight of a coalition that misses `t` signers and holds the tested one. -/
def mu (t : ℕ) : ℤ :=
  ([0, -20191762710, -159630942, -6712667, -636538, -28929, 86088, 120191, 133963, 140826] : List ℤ).getD t 0

theorem lam_nonneg (t : ℕ) : 0 ≤ lam t := by
  have : ∀ t < 10, 0 ≤ lam t := by decide
  by_cases h : t < 10
  · exact this t h
  · rw [lam, List.getD_eq_default _ _ (by simpa using h)]

/-- The sum over the signers of one set with the given cells. -/
def cell (x y z w : ℕ) : ℤ :=
  x * (mu (z + w) * mu (y + w)) + y * (mu (z + w) * lam (y + w)) + z * (lam (z + w) * mu (y + w)) +
    w * (lam (z + w) * lam (y + w))

/-- The entry of the matrix of the test vectors at two coalitions with overlap `k`. -/
def entry (k : ℕ) : ℤ :=
  ∑ x ∈ range (k + 1), (ch k x : ℤ) * ∑ y ∈ range (16 - k + 1), (ch (16 - k) y : ℤ) *
    ∑ z ∈ range (16 - k + 1), (ch (16 - k) z : ℤ) *
      if x + y + z ≤ 17 then (ch (k - 7) (17 - (x + y + z)) : ℤ) * cell x y z (17 - (x + y + z)) else 0

/-- The sizes of the entries of one row, summed. -/
def rowSum : ℤ := ∑ x ∈ range (16 + 1), (ch 16 x : ℤ) * if x ≤ 16 then (ch 9 (16 - x) : ℤ) * |entry x| else 0

/-- The weights of one set, summed over the coalitions. -/
def total : ℤ := ∑ x ∈ range (17 + 1), (ch 17 x : ℤ) * if x ≤ 16 then (ch 8 (16 - x) : ℤ) * lam (17 - x) else 0

theorem tables : 221 * 17 * 2042975 * 2 ^ 34 * rowSum < 100 * 1081575 * ((2 ^ 17 - 1) * total) ^ 2 ∧ 0 < total ∧ 0 < rowSum := by
  decide +kernel

end LowerBounds.Reject.Rests.Long
