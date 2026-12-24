import Sylvanite.Proof.Leak.Bounds.P192T.Validate
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.P192T
bound_inline transcript.grind_range
bound_theorem attempt : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx s a,
  ctx.post d hb cx → B (sylvanite_core.keygen.attempt cx s a) (Of.sylvanite_core.keygen.attempt.tr d cx s a) _ _
bound_theorem generate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx s,
  ctx.post d hb cx → B (sylvanite_core.keygen.generate cx s) (Of.sylvanite_core.keygen.generate.tr d cx s) _ _
end Sylvanite.Leak.Bounds.P192T
