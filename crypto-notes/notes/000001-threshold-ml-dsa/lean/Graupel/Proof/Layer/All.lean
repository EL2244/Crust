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
import Graupel.Proof.Layer.Prim.Forge
import Graupel.Proof.Layer.Prim.PairTop
import Graupel.Proof.Layer.Prim.Prf
import Shared.Circuit.Base1Graupel
open Common.Hop
namespace Graupel.Proof.Hops
open Graupel.Proof.Hops.Tool
theorem tools : Tools :=
  ⟨composes, plays, Pass.owns, Pass.passes, Pass.meets, Pass.hides, valued, simulates, fixes, Moment.renyi, Moment.tables,
    Key.keyed, Rule.redraws fixes, Rule.factors fixes, Rule.collides plays fixes splits, splits, Moment.renames,
    Made.birthdays valued simulates, Hyb.prfs fixes, Hyb.forges fixes, Hyb.pairs fixes, Made.solves, Made.steps⟩
end Graupel.Proof.Hops
