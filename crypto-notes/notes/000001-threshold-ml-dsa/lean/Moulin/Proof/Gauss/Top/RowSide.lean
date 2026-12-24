import Common.Hops.Proof.Eval
import Common.Hops.Proof.Tools
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
noncomputable section
namespace Shared.Gauss.Top
open Classical Function Common
section
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem sends_on (tl : Hop.Tools) {L : Layer I R α I' R' α'} {o o' Inv m c ans} {data : L.σ → T} (r : L.Reads o o' data ans c)
    (s : L.Steps o (onBelow (!o' ·)) Inv m) {A N} (h : Sends o A N) : Sends o' (L.run A) (m * (N + 2)) :=
  (tl.passes _ _ _ _ _ _ _ _ L o o' c (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).1).2.1 A _
    ((tl.owns _ _ _ _ _ _ _ _ L o _ A N h).1 Inv m s)
end

end Shared.Gauss.Top
