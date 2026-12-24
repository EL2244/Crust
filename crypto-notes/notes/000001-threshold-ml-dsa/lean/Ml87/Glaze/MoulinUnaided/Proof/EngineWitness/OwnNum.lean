import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Plan
-- A copy of `MoulinUnaided.Proof.EngineWitness.OwnNum`, cut to what is used here, with no constant changed.
namespace MoulinUnaided.Engine.Witness

theorem reach_3 : reach 3 0 = 7440 := by decide
theorem reach_nz : reach 16 9062201101803 = 1952835346761820 := by decide +kernel
theorem reach_lk : reach 13 28143753123 = 6064764539180 := by decide +kernel
theorem reach_mask : reach 15 881438214802 = 216603375683510 := by decide +kernel
theorem reach_pm : reach 45 0 = 958298230622719287629823823605651567600 := by decide +kernel
theorem reach_lane : reach 51 0 = 99358277138182113882800929985779309290827280 := by decide +kernel
end MoulinUnaided.Engine.Witness
