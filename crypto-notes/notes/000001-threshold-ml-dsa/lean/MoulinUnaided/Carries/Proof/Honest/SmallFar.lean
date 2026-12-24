import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.SmallFar
open Shared.Games.Engine Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset
open Moulin.Sampler (c m r weights)
open Shared.Games.Engine (sizeOf signed one_le_Z draw_apply c_succ c_anti size_low size_high)
variable {G : Setup}

attribute [local irreducible] poly co In elt family
theorem _root_.MoulinUnaided.Engine.Witness.ownNeededC : OwnNeededC := fun G j => by
  refine ⟨⟨_, can_farTape j (can_far 6) (can_draw_zero _), fun D h => ?_⟩,
    _, can_farTape j (can_draw_zero _) (can_far 3), fun D c => ⟨fun r n _ => ?_, fun h => ?_⟩⟩
  · have e (r : Fin 256) : (farTape (G := G) ((weights 6 0).sum * 96) 0).pr D 2 r = 15456 * 96 := by
      have : D.proj ((farTape (G := G) ((weights 6 0).sum * 96) 0).v D) 2 r = 0 := by
        refine sum_eq_zero fun s hs => sum_eq_zero fun n _ => ?_
        have h1 := (mem_filter.1 hs).2
        have h0 : (farTape (G := G) ((weights 6 0).sum * 96) 0).v D s = 0 := by
          cases s
          case ph => exact absurd h1.1 (by norm_num)
          all_goals rfl
        rw [h0, co_zero, mul_zero]
      rw [Tape.pr, Pi.add_apply, Pi.add_apply, this, add_zero]
      rfl
    have := h 2
    simp only [e, sum_const, card_univ, Fintype.card_fin] at this
    exact absurd this (by decide)
  · simp [farTape, Tape.os, Tape.on, co_zero, Moulin.Engine.Inner]
  · have h1 : size ((farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck) ≤ 4600 * 1 := h.1.2.2.2.1
    have e : (farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck = ((4608 : ℤ) : O) := by
      show (((weights 3 0).sum * 96 : ℤ) : O) + challenge c • (0 : O) = _
      rw [smul_zero, add_zero]; rfl
    have := natAbs_le_size ((4608 : ℤ) : O) 0
    rw [co_intCast, if_pos rfl] at this
    rw [e] at h1
    omega
end MoulinUnaided.Engine.Witness.Small
