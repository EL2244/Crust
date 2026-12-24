import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.IdealSigner
import Moulin.Model.Window.Defs
noncomputable section
namespace Moulin.Proof.Chain.Wide
open Shared.Games Common Moulin.Proof.Box
open Shared.Gauss (Key)
open Common (Game Gains Sends)
def isA : Ora → Bool | .a _ => true | _ => false

end Moulin.Proof.Chain.Wide
