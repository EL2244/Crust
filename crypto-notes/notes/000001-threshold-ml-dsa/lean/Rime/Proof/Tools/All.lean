import Common.Hops.Proof.BoxEnd
import Common.Hops.Proof.BoxFactor
import Common.Hops.Proof.BoxRedraw
import Common.Hops.Proof.Eval
import Common.Hops.Proof.HiddenTop
import Common.Hops.Proof.LawComp
import Common.Hops.Proof.PassMeets
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.Renyi
import Common.Hops.Proof.SolveBirth
import Common.Hops.Proof.SolveSteps
import Common.Hops.Proof.TableName
import Common.Tools.Prog
import Rime.Proof.Tools.PrimForge
import Rime.Proof.Tools.PrimPairTop
import Rime.Proof.Tools.PrimPrf
import Shared.Circuit.Base1
open Common.Hop
namespace Rime
open Rime.Tool
theorem tools : Tools :=
  ⟨composes, plays, Pass.owns, Pass.passes, Pass.meets, Pass.hides, valued, simulates, fixes, Moment.renyi, Moment.tables,
    Key.keyed, Rule.redraws fixes, Rule.factors fixes, Rule.collides plays fixes splits, splits, Moment.renames,
    Made.birthdays valued simulates, Hyb.prfs fixes, Hyb.forges fixes, Hyb.pairs fixes, Made.solves, Made.steps⟩
end Rime
