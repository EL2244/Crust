import Common.Tools.Challenge
import Refine.MoulinMajorityFull.Proof.SteerAuto
open Common
namespace Refine.MoulinMajorityFull.Steer
open Finset Function

theorem count_eq (c : ℕ → ℤ) : #{i ∈ range 256 | c i ≠ 0} = #{k : Fin 256 | c k ≠ 0} := by
  rw [card_filter, card_filter, ← Fin.sum_univ_eq_sum_range fun i => if c i ≠ 0 then 1 else 0]
theorem ball_of {c : ℕ → ℤ} {o : Out} (h : (fun i : Fin 256 => c i) = sampleInBall o) : Ball c := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases sampleInBall_trit o ⟨i, hi⟩ with e | e | e <;> rw [← h] at e <;> simp only at e <;> rw [e] <;> decide
  · rw [count_eq]; have := sampleInBall_count o; rw [← h] at this; convert this

end Refine.MoulinMajorityFull.Steer
