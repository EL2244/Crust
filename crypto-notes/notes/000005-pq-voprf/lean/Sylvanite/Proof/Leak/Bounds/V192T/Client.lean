import Sylvanite.Proof.Leak.Bounds.V192T.Verify
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_theorem blind : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key info (xs : alloc.vec.Vec (alloc.vec.Vec U8)) r,
  ctx.post d hb cx → load_short.post d hb (.Ok key) → info.val.length ≤ 65535 → xs.val.length ≤ 4096 → All (fun v => v.val.length ≤ 65535) xs.val → B (sylvanite_core.client.blind cx key info xs r) (Of.sylvanite_core.client.blind.tr d cx key info xs r) _ _
bound_theorem finalize : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx req st resp,
  ctx.post d hb cx → blind.post d hb (.Ok (req, st)) → B (sylvanite_core.client.finalize cx st resp) (Of.sylvanite_core.client.finalize.tr d cx st resp) _ _
end Sylvanite.Leak.Bounds.V192T
