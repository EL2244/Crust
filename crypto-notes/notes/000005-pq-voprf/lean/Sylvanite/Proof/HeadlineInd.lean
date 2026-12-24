import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Leak.Final.IndSuites
/-! The claim `ind` for each suite. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Ind Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.ind (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    IndT Blinding s.traced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) :=
  (s.blinds e).imp blinds_imp

protected theorem _root_.Sylvanite.SuiteId.q_ind (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    QIndT Blinding s.qtraced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) 12 M :=
  (s.q_blinds e M).imp blinds_imp

protected theorem _root_.Sylvanite.SuiteId.perm_ind (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (l : ℕ) (hl : 2 ^ 17 ≤ l) :
    IndP Blinding s.traced (s.verifiable = true) s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) l :=
  (s.perm_blinds e l hl).imp blinds_imp

end Sylvanite.Headline
