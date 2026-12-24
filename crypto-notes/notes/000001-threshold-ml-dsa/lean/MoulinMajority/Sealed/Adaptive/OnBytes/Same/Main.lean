import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Controls
/-! # The machines on bytes under falls are those of the sealed game on bytes: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Same
theorem oneToOne : OneToOne := oneToOne_holds
theorem formsMatch : FormsMatch := formsMatch_holds
theorem sameSteps : SameSteps := sameSteps_holds
theorem sameRuns : SameRuns := sameRuns_holds
theorem settingsMatch : SettingsMatch := settingsMatch_holds
theorem sameBytes : SameBytes := sameBytes_holds
theorem sameByteRuns : SameByteRuns := sameByteRuns_holds
theorem otherNonces : OtherNonces := otherNonces_holds
theorem otherHome : OtherHome := otherHome_holds
end MoulinMajority.Adaptive.Sealed.OnBytes.Same
