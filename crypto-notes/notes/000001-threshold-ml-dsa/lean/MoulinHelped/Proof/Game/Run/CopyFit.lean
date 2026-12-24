import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Model.MacField
import MoulinHelped.Proof.Game.Run.Tab
namespace MoulinHelped
open Finset Polynomial Moulin.Proof
variable {ι R : Type}

def stepC [CommRing R] (n : ℕ) (c : Array R) (u b : R) : Array R :=
  tab n fun k => u * ((if k = 0 then 0 else rd c (k - 1)) - b * rd c k)
def basisC [CommRing R] (n : ℕ) (inv : R → R) (v : ι → R) (l : List ι) (a : ι) : Array R :=
  l.foldl (fun c b => stepC n c (inv (v a - v b)) (v b)) (tab n fun k => if k = 0 then 1 else 0)
end MoulinHelped
