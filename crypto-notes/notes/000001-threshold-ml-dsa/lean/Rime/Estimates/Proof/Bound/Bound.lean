import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Tools.BoxSpec
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
theorem chance_nonneg (Γ : Game I R α) (A) : 0 ≤ Γ.chance A := ENNReal.toReal_nonneg
theorem pass (T : Tools) {L : Layer I R α I' R' α'} {o o' D Inv w m N A} {data : L.σ → D} {ans c} {v : Gains} (ne : Nonempty L.σ)
    (p : L.Reads o o' data ans c) (s : L.Steps o (onBelow o') Inv w) (s' : L.Steps o (onBelow (!o' ·)) Inv m) (b : v.Bounds o A)
    (n : Sends o A N) : (v.under c (w * (N + 2))).Bounds o' (L.run A) ∧ Sends o' (L.run A) (m * (N + 2)) :=
  have P := T.passes _ _ _ _ _ _ _ _ L o o' c (T.solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1
  ⟨P.1 ne A v _ ((T.owns _ _ _ _ _ _ _ _ L o _ A N n).1 Inv w s) b, P.2.1 A _ ((T.owns _ _ _ _ _ _ _ _ L o _ A N n).1 Inv m s')⟩
end
end Rime.Estimates.Bound
