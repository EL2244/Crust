import Mathlib

namespace Mldsa

def q : ℤ := 8380417

def modpm (m α : ℤ) : ℤ := if m % α ≤ α / 2 then m % α else m % α - α

theorem modpm_spec (m α : ℤ) (hα : 0 < α) :
    -((α + 1) / 2) < modpm m α ∧ modpm m α ≤ α / 2 ∧ α ∣ m - modpm m α := by
  have h0 := Int.emod_nonneg m hα.ne'
  have h1 := Int.emod_lt_of_pos m hα
  have h2 := Int.mul_ediv_add_emod m α
  unfold modpm
  split_ifs with h
  · refine ⟨by omega, h, ⟨m / α, by linarith⟩⟩
  · refine ⟨by omega, by omega, ⟨m / α + 1, by linarith⟩⟩

def normq (w : ℤ) : ℤ := |modpm w q|

end Mldsa
