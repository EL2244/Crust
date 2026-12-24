import NistP.SmallBase.Math.ChainsTangent
import NistP.SmallBase.Math.ChainsRounds
import NistP.SmallBase.Math.ChainsSlope
import NistP.SmallBase.Math.ChainsSix
import NistP.SmallBase.Math.ChainsNine
import NistP.SmallBase.Math.ChainsLine
namespace NistP.SmallBase

/-- STATUS: each chain of c/chains.h enters, doubles, adds and leaves as it has to. -/
theorem Chain.all_sound : ∀ h ∈ Chain.all, h.Sound := by
  simp only [Chain.all, List.forall_mem_cons]
  exact ⟨tangents_sound.1, tangents_sound.2.1, tangents_sound.2.2.1, slope_sound, six_sound, tangents_sound.2.2.2, tripled_sound, nine_sound, split_sound, rounds_sound, nofun⟩

end NistP.SmallBase
