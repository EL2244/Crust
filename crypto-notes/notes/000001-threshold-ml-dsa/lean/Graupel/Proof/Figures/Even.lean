import Common.Tools.ChallengeTie
import Common.Tools.ChallengeUniform
import Graupel.Proof.Figures.EvenTail
import Graupel.Proof.Figures.Pick
import Graupel.Proof.Figures.PickBase
open Common Common.Challenge
set_option maxRecDepth 8000
set_option exponentiation.threshold 2100
namespace Graupel.Proof.Figures
open Classical Finset Real
open Shared.Mldsa.Sib3 (ball mem_ball card_ball)
open scoped ENNReal
attribute [local irreducible] Common.sampleInBall Shared.Mldsa.Sib3.ball Challenge.ball Challenge.sampleInBall
theorem mem_both {c : Challenge} : c ∈ Challenge.ball 49 ↔ c ∈ Shared.Mldsa.Sib3.ball 49 := by rw [Challenge.mem_ball, Shared.Mldsa.Sib3.mem_ball]; rfl
theorem card_out : (Fintype.card Out : ℝ) = 256 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
theorem few_fail : failCount 248 (List.range' 207 49) * 2 ^ 400 ≤ 256 ^ 248 := by
  rw [failCount_eq_dp]; decide +kernel
theorem ball_le : Nat.choose 256 49 * 2 ^ 49 ≤ 3 * 2 ^ 224 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]; decide +kernel
theorem runs_out : chance (unif Out) (fun o => Challenge.sampleInBall (List.ofFn o) = none) ≤ .ofReal (1 / 2 ^ 400) := by
  have h : #{o : Out | Challenge.sampleInBall (List.ofFn o) = none} = 256 ^ 8 * failCount 248 (List.range' 207 49) := by
    rw [← count_fail 248, streamCount]; congr!
  have h2 : (failCount 248 (List.range' 207 49) : ℝ) * 2 ^ 400 ≤ 256 ^ 248 := by exact_mod_cast few_fail
  rw [chance_unif]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [card_out, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((#{o : Out | Challenge.sampleInBall (List.ofFn o) = none} : ℕ) : ℝ) =
      256 ^ 8 * (failCount 248 (List.range' 207 49) : ℝ) := by rw [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc _ = 256 ^ 8 * ((failCount 248 (List.range' 207 49) : ℝ) * 2 ^ 400) := by rw [← mul_assoc, ← this]; congr!
    _ ≤ 256 ^ 8 * 256 ^ 248 := by gcongr
    _ = _ := by rw [← pow_add, one_mul]
theorem gives {c : Challenge} (hc : c ∈ Shared.Mldsa.Sib3.ball 49) :
    chance (unif Out) (fun o => Challenge.sampleInBall (List.ofFn o) = some c) ≤ .ofReal (1 / #(Shared.Mldsa.Sib3.ball 49)) := by
  have hb : Challenge.ball 49 = Shared.Mldsa.Sib3.ball 49 := by ext; exact mem_both
  have h : #{o : Out | Challenge.sampleInBall (List.ofFn o) = some c} = hits 248 := by
    rw [← count_some 248 (mem_both.2 hc), streamCount]; congr!
  have h2 : hits 248 * #(Shared.Mldsa.Sib3.ball 49) ≤ Fintype.card Out := by
    rw [← hb, ← count_success 248, streamCount]
    exact (card_le_univ _).trans (le_of_eq (by congr!))
  have h3 : (hits 248 : ℝ) * #(Shared.Mldsa.Sib3.ball 49) ≤ Fintype.card Out := by exact_mod_cast h2
  rw [chance_unif]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (card_cast ▸ card_pos), one_mul]
  refine le_trans (le_of_eq ?_) h3
  rw [← h]; congr!
theorem share {c : Challenge} (hc : c ∈ Shared.Mldsa.Sib3.ball 49) :
    chance (unif Out) (Common.sampleInBall · = c) ≤ .ofReal ((1 + 1 / 2 ^ 100) / #(Shared.Mldsa.Sib3.ball 49)) := by
  have hc0 : (0 : ℝ) < #(Shared.Mldsa.Sib3.ball 49) := card_cast ▸ card_pos
  have hB : (#(Shared.Mldsa.Sib3.ball 49) : ℝ) ≤ 3 * 2 ^ 224 := by rw [Shared.Mldsa.Sib3.card_ball]; exact_mod_cast ball_le
  refine (chance_mono fun o ho => ?_).trans ((chance_or _ _ _).trans ((add_le_add (gives hc) runs_out).trans ?_))
  · cases h : Challenge.sampleInBall (List.ofFn o) with
    | none => exact .inr rfl
    | some c' => exact .inl (by rw [← ho, tie h])
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    rw [le_div_iff₀ hc0]
    calc _ ≤ 1 / 2 ^ 400 * (3 * 2 ^ 224 : ℝ) := by gcongr
      _ ≤ _ := by norm_num
end Graupel.Proof.Figures
