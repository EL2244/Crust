import LargeTables.Statement
import LargeTables.Proof.Engine.Whole
import LargeTables.Proof.Engine.Small
import LargeTables.Proof.Supply.Pool
import LargeTables.Proof.Supply.Mix
import LargeTables.Proof.Supply.Row
import LargeTables.Proof.Supply.WedgeSound
import LargeTables.Proof.Supply.WedgeDealt
import LargeTables.Proof.Honest.Passes
import LargeTables.Proof.Rings.Four
import LargeTables.Proof.Signer.All
import LargeTables.Proof.Join.All
import LargeTables.Proof.Wire.All
import LargeTables.Proof.Many.All
import LargeTables.Proof.Many.Standard

/-! # Frazil on the engine for large groups: the theorems -/
namespace LargeTables.Main

theorem realizes : Realizes := Engine.realizes
theorem engineNumbers : EngineNumbers := Proof.engineNumbers
theorem poolShifts : PoolShifts := Proof.poolShifts
theorem informs : Informs := Proof.informs
theorem mixOnto : MixOnto := Proof.mixOnto
theorem rowOnto : RowOnto := Proof.rowOnto
theorem ontoBlocks : OntoBlocks := Proof.ontoBlocks
theorem dealt : Dealt := Proof.dealt
theorem dealsSound : DealsSound := Proof.dealsSound
theorem secondStep : SecondStep := Proof.secondStep
theorem dealtOnGroups : DealtOnGroups := Proof.dealtOnGroups
theorem passes : Passes := Proof.passes
theorem fourLanes : FourLanes := Proof.fourLanes
theorem otherRings : OtherRings := Proof.otherRings
theorem constants : Constants := Signer.constants
theorem verdict : Verdict := Signer.verdict
theorem farEnd : FarEnd := Signer.farEnd
theorem oneUse : OneUse := Signer.oneUse
theorem unforgeable : Unforgeable := Signer.unforgeable'
theorem inNumbers : InNumbers := Signer.inNumbers'
theorem forgerCalls : ForgerCalls := Signer.forgerCalls
theorem toLattices : ToLattices := Signer.toLattices
theorem noise : Noise := Signer.noise
theorem chainsExist : ChainsExist := Signer.chainsExist
theorem shown : Shown := Signer.shown
theorem signsWhen : SignsWhen := Signer.signsWhen
theorem maySign : MaySign := Signer.maySign'
theorem passRate : PassRate := Signer.passRate'
theorem translates : Wire.Translates := Wire.translates
theorem translatorCalls : Wire.TranslatorCalls := Wire.translatorCalls
theorem onMessages : Wire.UnforgeableOnMessages := Wire.onMessages
theorem numbersOnMessages : Wire.NumbersOnMessages := Wire.numbersOnMessages
theorem forgerCallsOnMessages : Wire.ForgerCallsOnMessages := Wire.forgerCallsOnMessages
theorem signsOnMessages : Wire.SignsOnMessages := Wire.signsOnMessages
theorem maySignOnMessages : Wire.MaySignOnMessages := Wire.maySignOnMessages
theorem programsGood : Run.ProgramsGood := Run.programsGood
theorem toRuns : Run.ToRuns := Run.messagesToRuns
theorem keyGood : Run.KeyGood := Run.keyGood
theorem overRuns : Run.OverRuns := Run.overRuns
theorem joined : Run.Joined := Run.joined_from Wire.translates Wire.translatorCalls
theorem deployed : Run.Deployed := Run.deployed_from Wire.translates Wire.translatorCalls
theorem allToRuns : Run.AllToRuns := Run.manyToRuns
theorem eachRun : Run.EachRun := Run.eachRun
theorem joinedAll : Run.JoinedAll := Run.joinedAll_from Wire.translates Wire.translatorCalls
theorem deployedAll : Run.DeployedAll := Run.deployedAll_from Wire.translates Wire.translatorCalls
theorem forgerWork : Run.ForgerWork := Run.forgerWork
theorem toStandard : Run.ToStandard := Run.toStandard_of deployed
theorem allToStandard : Run.AllToStandard := Run.allToStandard_of deployedAll

end LargeTables.Main
