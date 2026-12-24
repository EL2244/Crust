import Sylvanite.Proof.Leak.Bound.Hints
import Sylvanite.Proof.Leak.Bound.More
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192
bound_inline transcript.grind_range
bound_theorem ctx : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d),
  B (sylvanite_core.params_ctx.Ctx.new suites.V192) (Of.sylvanite_core.params_ctx.Ctx.new.tr suites.V192) _ _
end Sylvanite.Leak.Bounds.V192
