import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Verdict
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Up
open Common.Hop (val once)
open Common (Nothing)
open Graupel.Proof.Sign (Engine Top Caps)
open Graupel.Proof.Up.Held (Ends)
open scoped ENNReal
variable {E : Engine}

abbrev never : Ends E Unit := fun _ _ _ => pure false

end Graupel.Proof.Whole.Wide.Ground
