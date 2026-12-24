import Sylvanite.Proof.Leak.Bounds.P192T.Load
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.P192T
bound_inline transcript.grind_range
bound_theorem verify_request : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key info req,
  ctx.post d hb cx → load_short.post d hb (.Ok key) → B (sylvanite_core.server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) _ _
bound_theorem blind_evaluate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx sk info req,
  ctx.post d hb cx → load_sk.post d hb (.Ok sk) → B (sylvanite_core.server.blind_evaluate cx sk info req) (Of.sylvanite_core.server.blind_evaluate.tr d cx sk info req) _ _
end Sylvanite.Leak.Bounds.P192T
