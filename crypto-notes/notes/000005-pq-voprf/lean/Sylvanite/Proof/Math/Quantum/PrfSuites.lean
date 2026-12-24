import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.Math.Quantum.PrfSuites
import Sylvanite.Proof.Math.Quantum.PrfClaims
import Sylvanite.Proof.Math.Quantum.PrfOuterSuites
import Sylvanite.Proof.Math.Quantum.QSuites
/-! The hypothesis of the pseudorandomness bound in the QROM holds for each suite. -/
open ENNReal
namespace Sylvanite.Suites
open Final Nizk Suite Consts Quantum
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.prfHyp (s : SuiteId) (pk p) : QPrf.PrfHyp s.setting (s.prfKit pk p).Xk (s.prfKit pk p).Y
    (s.prfKit pk p).rs s.K (2 * (s.cl.μ + 3) + 1) s.cl.cv :=
  ⟨⟨_, _, _, _, _, s.nums, s.qKeyHyp fun _ _ => pure (Data.emptyTag, []),
      s.rateNums.1, s.rateNums.2.1, s.keyRate_le, fun _ => div_rate _ s.rateNums.2.2⟩,
    s.C.spread, (s.omuHyp (fun _ _ => pure (Data.emptyTag, [])) s.start).fold,
    KeyCfg.card_digest, by exact_mod_cast KeyCfg.card_digest,
    by cases s <;> decide +kernel, show 256 * (3 * s.key.cp + 8) + 1 ≤ _ by cases s <;> decide +kernel, rfl,
    s.freshCore⟩

end Sylvanite.Suites
