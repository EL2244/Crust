import MoulinTables.Main
import MoulinTables.Proof.Fine
import MoulinTables.Proof.Retried
import MoulinTables.Proof.Published
import MoulinTables.Proof.FineKeys
import MoulinTables.Proof.Engine.WholeBound
import MoulinTables.Proof.Two.Engine.WholeBound
import MoulinTables.Proof.Engine.Work.Whole
import MoulinTables.Proof.Two.Engine.Work

/-! # Frazil: the calls of the forger by signing moves, the whole bound, the bounds in one count of work, the published problems, and keys that are drawn again -/
namespace MoulinTables.MainFine

theorem fineCalls : FineCalls := MoulinTables.fineCalls
theorem fineOnMessages : Wire.FineCalls := Wire.fineCalls
theorem fineOnEngine : Run.FineCalls := Run.fineCalls
theorem fineAsSpecified : Run.FineAsSpecified := Run.fineAsSpecified
theorem fineCallsTwo : Two.FineCalls := Two.fineCalls
theorem fineOnMessagesTwo : Two.Wire.FineCalls := Two.Wire.fineCalls
theorem fineOnEngineTwo : Two.Run.FineCalls := Two.Run.fineCalls
theorem fineAsSpecifiedTwo : Two.Run.FineAsSpecified := Two.Run.fineAsSpecified
theorem wholeBound : Run.WholeBound := Run.wholeBound Main.deployedOnDigests Main.topNumbers Main.setupFigures Main.deploys
theorem wholeBoundTwo : Two.Run.WholeBound := Two.Run.wholeBound Main.deployedOnDigestsTwo Main.topNumbersTwo Main.setupFigures Main.deploysTwo
theorem inWork : Run.InWork := Run.inWork Main.deployedBound
theorem inWorkTwo : Two.Run.InWork := Two.Run.inWork Main.deployedBoundTwo
theorem digestsInWork : Run.DigestsInWork := Run.digestsInWork Main.deployedOnDigests Main.deploys
theorem digestsInWorkTwo : Two.Run.DigestsInWork := Two.Run.digestsInWork Main.deployedOnDigestsTwo Main.deploysTwo
theorem retried : Retried := MoulinTables.retried
theorem toPublished : ToPublished := MoulinTables.toPublished
theorem fineKeyed : FineKeyed := MoulinTables.fineKeyed

end MoulinTables.MainFine
