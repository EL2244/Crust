import Common.Hops.Proof.Back
/-! # The way back in the game Hide holds -/
namespace Common.Hop
theorem back : BackPasses ∧ BackMeets ∧ BackHides := ⟨Pass.backPasses, Pass.backMeets, Pass.backHides⟩
end Common.Hop
