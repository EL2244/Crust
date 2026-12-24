import Mathlib

namespace Gyre.Async
namespace JoinAccept

/-- Each of the 2,830 slots holds the 23 bits of 4187936 = 8 (523776 - 284), and all later bits are 0. -/
def bitN (u : ℕ) : ℕ := if u < 65090 then 4187936 / 2 ^ (u % 23) % 2 else 0

def numN (i len : ℕ) : ℕ := ∑ j ∈ Finset.range len, 2 ^ j * bitN (i + j)

def onesN (i len : ℕ) : ℕ := ∑ j ∈ Finset.range len, bitN (i + j)

theorem bitN_cases (u : ℕ) : bitN u = 1 ∨ bitN u = 0 := by
  unfold bitN
  split_ifs <;> omega

set_option maxRecDepth 200000 in
theorem slots_same : ∀ s < 2830, onesN (23 * s + 13) 10 = 9 ∧ onesN (23 * s) 13 = 4 ∧ numN (23 * s) 23 = 4187936 := by
  decide +kernel

theorem numN_late (c : ℕ) : numN (65090 + 6 * c) 6 = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [bitN, if_neg (by omega), mul_zero]

end JoinAccept
end Gyre.Async
