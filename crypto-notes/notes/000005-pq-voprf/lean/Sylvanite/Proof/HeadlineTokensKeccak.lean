import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTokens
import Sylvanite.Proof.Impl.Tokens.KeccakSuites
/-! Double spending, for every hash function (Spec/Tokens/Keccak.lean). -/
open ENNReal
namespace Sylvanite.Headline
open Final Suites Impl Impl.Tok sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.tokens_once (s : SuiteId) (hv : s.verifiable) : OnceAlways s.D s.rust.id s.kind :=
  (s.tokOnce hv) (s.tokens hv).fits.plain

end Sylvanite.Headline
