-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Programs`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem programs_of (hm : ProgramsMake) (hb : ProgramsBatch) (hp : Packed.Programs) : ProgramLaws := by
  intro G w hG hw c a κ ha hf hk hs
  by_cases h0 : a.transcript.task.slots = 0
  swap
  · exact hp G w hG c a κ hf hk hs h0
  rcases ht : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · exact hm G w hG hw c a κ ha hf hk hs (by rw [ht])
  · exact hb G w hG hw c a κ ha hf hk hs (by rw [ht]) h0
  · have hok := hf.task.1
    rw [ht] at hok
    have hne : a.transcript.task.receivers ≠ ∅ := by
      rw [ht]; simp only [Task.receivers]; exact hok.2.2.2.2.2.ne_empty
    unfold World.redraw World.ideal World.idealOn
    rw [if_neg (not_not.2 h0), if_pos hne]
    simp only [ht]
end MoulinMajority.Adaptive
