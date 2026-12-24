-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Traced`.
import MoulinMajority.Adaptive.Static.Proof.FlowStage
import MoulinMajority.Adaptive.Static.Proof.Programs.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

theorem traced : Traced := by
  intro G t j d κ hd hk hn h
  have hs := (member_done hk).1 h
  subst hd
  obtain ⟨y, hy, hκ⟩ := (stage_kept hs).1 hn
  refine ⟨?_, y.1, y.2.1, y.2.2, hy, by rw [hκ]; rfl⟩
  have hg : d.gots = d.past.reverse.map fun r => (r, r.list) := rfl
  rcases hp : d.past.reverse with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, l⟩⟩⟩ <;>
    simp only [hg, hp, List.map_nil, List.map_cons, Plan.stage, Plan.engineStage, hn, if_true] at hs
  · simp at hs
  · simp at hs
  · simp at hs
  · split_ifs at hs with hq
    have h3 : d.reply 3 = a₃ := by simp [Transcript.reply, hp]
    rw [h3]; exact hq
end MoulinMajority.Adaptive
