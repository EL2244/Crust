import OutsideTables.Statement
import OutsideTables.Proof.Ideal.Whole
import OutsideTables.Proof.Use.Strong
import OutsideTables.Proof.Use.Order
import OutsideTables.Proof.Wire.Calls
import OutsideTables.Proof.Wire.Late
import OutsideTables.Proof.Sampled.Whole
import OutsideTables.Proof.Engine.Over.Whole
import OutsideTables.Proof.Engine.Deployed
import OutsideTables.Proof.Lattices
import OutsideTables.Witness.Engine.Frames
import OutsideTables.Proof.Wire.Whole
import OutsideTables.Proof.Honest.IdealRun
import OutsideTables.Proof.Honest.Wire.Top
import OutsideTables.Witness.Rings

/-! # Frazil for outside signers: the theorems -/
namespace OutsideTables.Main

theorem oneUse : OneUse := OutsideTables.oneUse
theorem inOrder : InOrder := OutsideTables.inOrder
theorem neverLate : NeverLate := OutsideTables.neverLate
theorem neverEarly : NeverEarly := OutsideTables.neverEarly
theorem unforgeable : Unforgeable := Ideal.unforgeable_of oneUse stepKeeps
theorem inNumbers : InNumbers := Ideal.inNumbers unforgeable
theorem forgerCalls : ForgerCalls := Ideal.forgerCalls
theorem translatorCalls : Wire.TranslatorCalls := Wire.translatorCalls
theorem layerNumbers : Wire.LayerNumbers := Wire.layerNumbers
theorem shown : Wire.Shown := Wire.shown
theorem programGood : Run.ProgramGood := Run.programGood
theorem toRuns : Run.ToRuns := Run.toRuns
theorem overRuns : Run.OverRuns := Run.overRuns
theorem joinedCalls : Run.JoinedCalls := Run.joinedCalls
theorem engineNumbers : Run.EngineNumbers := Run.engineNumbers
theorem deploys : Run.Deploys := Run.deploys
theorem someFrame : Run.SomeFrame := Run.Witness.someFrame
theorem realizes : Wire.Realizes := Wire.realizes
theorem translates : Wire.Translates := Wire.translates_of realizes
theorem rarelyLate : Wire.RarelyLate := Wire.rarelyLate realizes
theorem rarelyEarly : Wire.RarelyEarly := Wire.rarelyEarly realizes
theorem onMessages : Wire.UnforgeableOnMessages := Wire.onMessages_of translates translatorCalls unforgeable inNumbers
theorem joinedOnMessages : Wire.JoinedNumbers := Wire.joinedNumbers onMessages
theorem onEngine : Run.UnforgeableOnEngine := Run.onEngine toRuns overRuns joinedCalls onMessages
theorem joinedOnEngine : Run.JoinedOnEngine := Run.joinedOnEngine Run.overDraws joinedOnMessages
theorem deployedBound : Run.DeployedBound := Run.deployedBound joinedOnEngine
theorem toLattices : ToLattices := OutsideTables.toLattices inNumbers joinedOnEngine
theorem signsWhen : SignsWhen := OutsideTables.signsWhen
theorem maySign : MaySign := OutsideTables.maySign
theorem notesOnly : Wire.NotesOnly := Wire.notesOnly
theorem signsOnMessages : Wire.SignsOnMessages := Wire.signsOnMessages
theorem maySignOnMessages : Wire.MaySignOnMessages := Wire.maySignOnMessages
theorem someRings : Wire.SomeRings := Wire.Witness.someRings

end OutsideTables.Main
