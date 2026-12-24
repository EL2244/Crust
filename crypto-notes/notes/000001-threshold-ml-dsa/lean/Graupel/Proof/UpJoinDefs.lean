import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel.Proof.Sign (Engine Top Caps Name raised)

def Use.rank : Use → ℕ | .noise .nonce _ => 3 | .noise .value _ => 5 | _ => 6

end Graupel.Proof.Up
