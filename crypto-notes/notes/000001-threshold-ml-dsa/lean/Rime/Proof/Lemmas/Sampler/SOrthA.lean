import Mathlib

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S.Orth
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem pow_le_fact_mul_exp' {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : u ^ k ≤ k ! * Real.exp u := by
  have := Real.pow_div_factorial_le_exp u hu k
  have hp : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rwa [div_le_iff₀ hp, mul_comm] at this

end Rime.Lemmas.Sampler.S.Orth
