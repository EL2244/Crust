import Mathlib

open scoped BigOperators

namespace Rime.Lemmas.Sampler.Rime.Rows
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.Rime

theorem abs_inner_le {m : ℕ} (a b : Fin m → ℤ) (A B : ℤ) (ha : ∀ k, |a k| ≤ A) (hb : ∀ k, |b k| ≤ B) :
    |∑ k, a k * b k| ≤ m * (A * B) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin m, A * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (ha k) (hb k) (abs_nonneg _) ((abs_nonneg _).trans (ha k))
    _ = m * (A * B) := by simp

end Rime.Lemmas.Sampler.Rime.Rows
