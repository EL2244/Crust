import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.RunTab
namespace MoulinMajority
open Finset Polynomial Moulin.Proof Shared.Games
variable {ι R : Type}

def stepC [CommRing R] (n : ℕ) (c : Array R) (u b : R) : Array R :=
  tab n fun k => u * ((if k = 0 then 0 else rd c (k - 1)) - b * rd c k)
def basisC [CommRing R] (n : ℕ) (inv : R → R) (v : ι → R) (l : List ι) (a : ι) : Array R :=
  l.foldl (fun c b => stepC n c (inv (v a - v b)) (v b)) (tab n fun k => if k = 0 then 1 else 0)
end MoulinMajority
