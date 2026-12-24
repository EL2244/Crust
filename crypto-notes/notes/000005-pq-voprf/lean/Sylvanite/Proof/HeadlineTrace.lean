import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineLeak
import Sylvanite.Proof.Leak.Final.Suites
/-! Steps towards the claims of Challenge/Traces.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Aeneas.Std sylvanite_core
set_option maxRecDepth 8000
variable [Leak.Dict]

protected theorem _root_.Sylvanite.SuiteId.apiTraced (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    Code.TracedRefines s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) ∧
    Code.SecureT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced :=
  ⟨s.tracedRefines e, Code.secureT (s.tracedRefines e) s.leakSpec⟩

protected theorem _root_.Sylvanite.SuiteId.traced_verifiable (s : SuiteId) (hv : s.verifiable) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    Code.VerifiableT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced :=
  Code.verifiableT (s.tracedRefines e) (s.leak_verifiable hv).1

end Sylvanite.Headline
