import Sylvanite.Proof.Leak.Bounds.V192T.Load
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_theorem validate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_core.keygen.validate cx b) (Of.sylvanite_core.keygen.validate.tr d cx b) _ _
bound_le valid_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) key, validate.post d hb (.Ok key) → load_short.post d hb (.Ok key)
end Sylvanite.Leak.Bounds.V192T
