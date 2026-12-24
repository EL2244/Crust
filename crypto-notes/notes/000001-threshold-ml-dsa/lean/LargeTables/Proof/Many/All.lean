import LargeTables.Proof.Many.Step
import LargeTables.Proof.Many.Ends
import LargeTables.Proof.Many.Counts
import LargeTables.Proof.Many.Engine
import LargeTables.Proof.Many.Numbers
import LargeTables.Proof.Join.All

/-! # Many runs of key generation: the claims -/
namespace LargeTables.Run

theorem manyToRuns : AllToRuns := allToRuns_of programsGood Engine.realizes
theorem eachRun : EachRun := fun p F X C C' Q k ν P _ _ _ _ _ _ c₁ c₂ => ⟨Many.eachLe_of Many.step p F X C C' Q k ν P, eachCalls X C C' Q k ν P c₁ c₂⟩
theorem joinedAll_from (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : JoinedAll := joinedAll_of manyToRuns eachRun overRuns wire calls
theorem deployedAll_from (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : DeployedAll := deployedAll_of (joinedAll_from wire calls)

end LargeTables.Run
