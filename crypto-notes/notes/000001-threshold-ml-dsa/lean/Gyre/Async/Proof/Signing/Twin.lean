import Gyre.Async.Proof.Model.BasicStep
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Move
def position (x : Proc P A) (s : Sid P A) : ℕ := ((x.joinedAt s).map (·.1)).getD 0
end Move

def Same (c c' : Ctx K A P) : Prop :=
  c' = { c with strm := c'.strm, pad := c'.pad, masked := c'.masked, forms := c'.forms, chkMasked := c'.chkMasked
                chkForms := c'.chkForms, mulMasked := c'.mulMasked, mulForms := c'.mulForms
                circ := { c.circ with forms := c'.circ.forms, prods := c'.circ.prods, result := c'.circ.result } }
def Tests (x : Proc P A) (s : Sid P A) (i : ℕ) (H : Header P A) : Prop :=
  (∃ key item, x.frame s i (1, none, H.b, 0) = some (.deal H key item)) ∨ Ctx.countedHere .none x s H.b i = some H

def Runs : Local P A → Prop
  | .deal (.deal _ b ..) => b = 1
  | .arith (.mulSend ..) => False
  | .out (.holdOut ..) => True
  | .out _ => False
  | _ => True
end Gyre.Async.Both
