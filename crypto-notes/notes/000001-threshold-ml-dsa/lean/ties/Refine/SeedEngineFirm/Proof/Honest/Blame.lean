import Refine.SeedEngineFirm.Proof.Honest.Blame.Decide
import Refine.SeedEngineFirm.Proof.Honest.Blame.Judge
/-! # The claims of Statement.HonestBlame -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem decisionSpares : DecisionSpares := Honest.Blame.decisionSpares
theorem keySpares : KeySpares := Honest.Blame.keySpares
theorem pointGuarded : PointGuarded := Honest.Blame.pointGuarded
theorem judgeSpares : JudgeSpares := Honest.Blame.judgeSpares
theorem sketchSpares : SketchSpares := Honest.Blame.sketchSpares
theorem signsHold : SignsHold := Honest.Blame.signsHold
end Refine.SeedEngineFirm.Proof
