import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Pairwise.Prf
open _root_.Common Moulin.Engine
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.Pairwise
variable {G : Setup} {T : Kinds}
  (K : Kem) (f : Prf G T)
def keyAt (sk : Bytes) (j i : Party G) (own : Bytes × Block) (label : T.L) (ct : Bytes) : Block := let x := ctx j i own.1 ct
  f own.2 (.pair j i label x) + f (K.dec sk ct) (.pair i j label x)
end MoulinUnaided.Whole.Pairwise
