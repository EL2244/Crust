import Gyre.Async.Proof.Model.PlanLine
import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Whole
variable {L : Type} [Field L] [Algebra Fq L]

theorem chunks_le (s : Sid ℕ (V L)) : s.chunks ≤ 3 := by
  unfold Sid.chunks
  cases s.out with
  | none => simp
  | some o => simp only [Option.map_some, Option.getD_some, Body.chunks]; split_ifs <;> omega

theorem rounds_le (s : Sid ℕ (V L)) (prev : List Shape) : rounds s prev ≤ 15 := by
  have h := chunks_le s
  unfold rounds Plan.lg
  split_ifs with h1 h2
  · omega
  · have : Nat.log2 (3 * 3584 * s.chunks - 1) < 15 := (Nat.log2_lt (by omega)).2 (by omega)
    omega
  · omega

theorem masks_lt (s : Sid ℕ (V L)) (prev : List Shape) : masks s prev < 60 := by
  have := rounds_le s prev
  unfold masks
  split_ifs <;> omega

theorem masks_fit (s : Sid ℕ (V L)) (prev : List Shape) (h : s.proves prev = true) :
    2 * rounds s prev + 4 ≤ masks s prev := by
  simp [masks, h]

theorem dealClaims_le (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) :
    (dealClaims c s i prev).length ≤ 2 ^ rounds s prev := by
  unfold dealClaims rounds
  by_cases hp : prev = []
  · by_cases hc : s.chunks = 0
    · simp [hp, hc]
    · rw [if_pos hp, if_pos (by simp [Sid.proves, hp, hc])]
      refine le_trans ?_ (Plan.le_two_pow_lg _)
      simp [List.length_flatMap]
      omega
  · simp [hp]

end Gyre.Async.Base
