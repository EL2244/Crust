import Prob.Conc
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog

variable {Q Q₁ Q₂ A α σ : Type}

def Prog.mapQ (e : Q₁ → Q₂) : Prog Q₁ A α → Prog Q₂ A α
  | .ret x => .ret x
  | .ask q k => .ask (e q) (fun a => (k a).mapQ e)
  | .coin d k => .coin d (fun b => (k b).mapQ e)

end Skel
