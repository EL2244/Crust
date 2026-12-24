import Refine.RangeKeys.Proof.Root
import Refine.RangeKeys.Proof.Judge
import Refine.RangeKeys.Proof.Bodies
import Refine.RangeKeys.Proof.Game.Decodes
import Refine.RangeKeys.Proof.Game.Top
import Refine.RangeKeys.Proof.Game.Quantum
import Refine.RangeKeys.Proof.Game.Muted
import Refine.RangeKeys.Witness
import Refine.RangeKeys.Proof.Sound
import Refine.RangeKeys.Proof.Game.Back
import Refine.RangeKeys.Proof.Outputs
import Refine.RangeKeys.Proof.ValidMet
import Refine.RangeKeys.Proof.Needed
import Refine.RangeKeys.Proof.Unsigned
/-! # The crate range-keys: each claim proved -/
namespace Refine.RangeKeys.Main

theorem refines : Refines := fun O =>
  ⟨groups O, fun g => ⟨dealings O g, decisions O g, signing O g, cards O g, coordinates O g, fronts O g, combines O g⟩⟩
theorem unsigned : Unsigned := Refine.RangeKeys.unsigned
theorem hashes : Hashes := Refine.RangeKeys.hashes
theorem bodiesRun : Joins := joins
theorem parts : Parts := ⟨Bridge.uniform, Code.draws, Bridge.passes, Bridge.decodes⟩
theorem blames : Bridge.Blames := Bridge.blames
theorem testNeeded : Bridge.TestNeeded := Bridge.testNeeded
theorem fixesRow : Bridge.FixesRow := Bridge.fixesRow
theorem carried : Code.Carried := Code.carried
theorem secure : Code.Secure := Code.secure
theorem secureRules : Code.SecureRules := Code.secureRules
theorem staysQuantum : Code.StaysQuantum := Code.staysQuantum
theorem solvers : Code.Solvers := Code.solvers
theorem counts : Code.Muted ∧ Code.Signs := ⟨Code.muted, Code.signs⟩
theorem secureQuantum : Code.SecureQuantum := Code.secureQuantum
theorem callsExist : CallsExist := Refine.RangeKeys.callsExist
theorem settingMet : SettingMet := Refine.RangeKeys.settingMet
theorem runsThrough : Lives := Refine.RangeKeys.runsThrough

theorem valid : Valid ∧ CardPasses := ⟨Refine.RangeKeys.valid, cardPasses⟩
theorem outputs : Outputs ∧ StandardsMeet := ⟨Refine.RangeKeys.outputs, standardsMeet⟩
theorem validMet : ValidMet := Published.validMet
theorem reorders : Code.Reorders := Code.reorders
theorem serves : Code.Serves := Code.drawServes
theorem soundRun : Witness.SoundRun := Witness.soundRun
theorem judges : Judges ∧ Agrees := ⟨Refine.RangeKeys.judges, agrees⟩
theorem guards : Guards := Refine.RangeKeys.guards
theorem lengths : AllNumbers := Refine.RangeKeys.lengths
theorem approves : Approves := Refine.RangeKeys.approves

end Refine.RangeKeys.Main
