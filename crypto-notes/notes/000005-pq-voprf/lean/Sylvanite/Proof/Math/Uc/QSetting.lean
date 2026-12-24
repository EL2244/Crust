import Sylvanite.Spec.Math.Uc.QSetting
import Sylvanite.Proof.Math.Uc.QDefs
/-!
The laws and the setting of the classical theorem give those of the wrapper (Spec/Uc/QWrap.lean), the setting in every
pointwise model when the outputs are uniform bytes and the clients are few.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  (U : Aux P) (bytes : O → Bytes)

variable {U bytes}
theorem Laws.wrap {H} (h : Laws U bytes H) : Wrap.Laws C P.toLast (U.kit bytes) U.reply U.setLens H :=
  { h with
    exact := fun ck t lens l req st a b c r l' d st' e => (h.ratio ck t lens l req st a b c r l' d st' e).2
    correct := fun sk pk l ck a b t xs l₁ req st c => (h.correct sk pk l ck a b t xs l₁ req st c).2 }

theorem Setting.wrap {free cKey cLoad cBlind cEval cFin cVal cExt}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {M : Model Q fun _ => A} {ok}
    (hM : M.Pointwise ok) (out : S.out = (PMF.uniformOfFintype O).map bytes) (few : C.Few) :
    Wrap.Setting C P.toLast (U.kit bytes) U.reply U.setLens M cKey cLoad cBlind (cLoad + cEval) cFin cVal where
  avg := hM.mono fun H _ => (h.laws H).wrap
  inj := h.static.bytes_inj
  out := out
  nonce := h.static.nonce
  costs := { h.costs with blindEval := fun _ _ _ => (h.costs.blindEval ..).mono (Nat.le_add_left ..) }
  again := h.more.again
  few := few

end Sylvanite.Final.Uc
