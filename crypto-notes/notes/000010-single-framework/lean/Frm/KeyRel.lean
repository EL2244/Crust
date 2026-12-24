import Frm.KeyDerive
import Frm.SigImage
import Frm.EvJoin
namespace Frm.Key
open Skel Lean.Grind
variable {Pt Pb In X Out HX HY Tw : Type}

/-- The verifier under the derived public key dp w pk, for the tweak w in the input. -/
def relVf (vf : Pb → In → Out → Prog HX HY Bool) (dp : Tw → Pb → Pb) : Pb → Tw × In → Out → Prog HX HY Bool :=
  fun p m o => vf (dp m.1 p) m.2 o

section sigma
variable {K Y : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sig.Sigma K X Y In HX HY)
/-- The public key of x + t. -/
def shiftKey (t : X) : Sig.Pub Pt Y → Sig.Pub Pt Y | .key y => .key (y + S.φ t) | p => p
end sigma
end Frm.Key
