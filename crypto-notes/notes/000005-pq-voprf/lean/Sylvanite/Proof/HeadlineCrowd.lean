import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTrace
import Sylvanite.Proof.HeadlineKeccakTrace
import Sylvanite.Proof.HeadlineQTraced
import Sylvanite.Proof.HeadlineUnlink
import Sylvanite.Proof.HeadlineUnlinkQ
import Sylvanite.Proof.Leak.Final.Crowd
/-! Steps towards the claims of Challenge/Rom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Code Uc Aeneas.Std sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.others (s : SuiteId) : Others s.D :=
  have := others_of s.fits s.proofFits s.small s.lazyFits s.D.Good s.D.setup
    (s.std.costsLeak (shows_ok ..))
  this

protected theorem _root_.Sylvanite.SuiteId.crowd (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    CrowdT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced (s.verifiable = true) :=
  crowdT s.others (s.apiTraced e).1 (s.apiTraced e).2 fun hv => s.traced_verifiable hv e

protected theorem _root_.Sylvanite.SuiteId.crowd_unlink (s : SuiteId) (hv : s.verifiable) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    CrowdUnlinkT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.traced :=
  crowdUnlinkT s.others (s.apiTraced e).1 ((s.unlink_traced hv) e)

protected theorem _root_.Sylvanite.SuiteId.q_crowd_unlink (s : SuiteId) (hv : s.verifiable) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    CrowdUnlinkQ s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced 12 M :=
  crowdUnlinkQ s.others (s.apiTraced e).1 ((s.q_unlink_traced hv) e · M)

protected theorem _root_.Sylvanite.SuiteId.q_crowd (s : SuiteId) [Leak.Dict] {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (M) :
    QCrowdT s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) s.qtraced (s.verifiable = true) 12 M :=
  qcrowdT s.others (s.apiTraced e).1 (s.q_leak_private M) fun hv => s.q_final_verifiable hv e M

end Sylvanite.Headline
