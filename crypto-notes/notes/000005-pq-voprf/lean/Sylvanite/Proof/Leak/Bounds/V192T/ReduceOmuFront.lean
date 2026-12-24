import Sylvanite.Proof.Leak.Bounds.V192T.Generate
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.HintsReduce
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_theorem omu_key_words : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cf cx,
  ctx.post d hb cx → B (sylvanite_reduce.omu.key_words cf cx) (Of.sylvanite_reduce.omu.key_words.tr cf cx) _ _
bound_theorem omu_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cf cx x w,
  ctx.post d hb cx → x.val.length ≤ 1048576 → w.val.length ≤ 8388608 → B (sylvanite_reduce.omu.key cf cx x w) (Of.sylvanite_reduce.omu.key.tr cf cx x w) _ _
bound_theorem try_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx w,
  ctx.post d hb cx → B (sylvanite_reduce.publish.try_key cx w) (Of.sylvanite_reduce.publish.try_key.tr d cx w) _ _
end Sylvanite.Leak.Bounds.V192T
