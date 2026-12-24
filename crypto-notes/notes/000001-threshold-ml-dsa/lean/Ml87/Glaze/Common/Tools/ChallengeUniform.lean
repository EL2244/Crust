import Ml87.Glaze.Common.Tools.ChallengeCountAll
import Common.Tools.ChallengeMomentBase
-- A copy of a part of `Common.Tools.ChallengeUniform` at the constants of ML-DSA-87.
/-! # SampleInBall is uniform on B_60 where the stream suffices -/

open Finset
open scoped Classical

namespace Common.Challenge

attribute [local irreducible] ball
set_option linter.constructorNameAsVariable false

/-- The number of B-byte streams with property P. -/
noncomputable def streamCount (B : ℕ) (P : List Byte → Prop) : ℕ :=
  #{f : Fin B → Byte | P (List.ofFn f)}

/-- How often each element of B_60 is produced. -/
def hits (L : ℕ) : ℕ := okCount L (List.range' 196 60) * (2 ^ 4 * Nat.factorial 60)

theorem streamCount_law (L : ℕ) (Q : Option (Fin 256 → ℤ) → Prop) :
    streamCount (8 + L) (fun s => Q (sampleInBall s)) =
      hits L * (∑ c ∈ ball 60, if Q (some c) then 1 else 0) +
        256 ^ 8 * failCount L (List.range' 196 60) * if Q none then 1 else 0 := by
  rw [streamCount, card_filter]
  exact sum_sampleInBall (fun o => if Q o then 1 else 0) L

theorem count_some (L : ℕ) {c : Fin 256 → ℤ} (hc : c ∈ ball 60) :
    streamCount (8 + L) (fun s => sampleInBall s = some c) = hits L := by
  rw [streamCount_law L fun o => o = some c, if_neg (by simp), mul_zero, add_zero, sum_eq_single_of_mem c hc,
    if_pos rfl, mul_one]
  intro c' _ hne
  exact if_neg fun e => hne (Option.some.inj e)

theorem count_success (L : ℕ) :
    streamCount (8 + L) (fun s => sampleInBall s ≠ none) = hits L * #(ball 60) := by
  rw [streamCount_law L fun o => o ≠ none, if_neg (by simp), mul_zero, add_zero, card_eq_sum_ones]
  congr 1
  exact sum_congr rfl fun c _ => if_pos (Option.some_ne_none c)

theorem count_fail (L : ℕ) :
    streamCount (8 + L) (fun s => sampleInBall s = none) = 256 ^ 8 * failCount L (List.range' 196 60) := by
  rw [streamCount_law L fun o => o = none, if_pos rfl, mul_one, sum_eq_zero, mul_zero, zero_add]
  intro c _
  exact if_neg (Option.some_ne_none c)

end Common.Challenge
