import Block.Engine.Proof.SoundPlan
import Moulin.Proof.Engine.SoundThird
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.gamma_chance Sound.mean_flat_three)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
open scoped ENNReal

theorem thirdCoin : ThirdCoin := fun G p => by
  let : Fintype (Coin1 G) := .ofFinite _
  let : Fintype Coin2 := .ofFinite _
  rw [odds, mean_flat_three]
  refine mean_le _ fun _ _ => mean_le _ fun _ _ => ?_
  by_cases h : ∃ c0, p (challenge c0)
  · obtain ⟨c0, h0⟩ := h
    refine (mean_mono _ fun c _ => ?_).trans (gamma_chance c0)
    split_ifs with e e'
    · rfl
    · exact (e' (e.2 c0 h0)).elim
    all_goals exact zero_le
  · exact mean_le _ fun c _ => by rw [if_neg fun e => h ⟨c, e.1⟩]; exact zero_le
end MoulinBlock.Engine.Sound
