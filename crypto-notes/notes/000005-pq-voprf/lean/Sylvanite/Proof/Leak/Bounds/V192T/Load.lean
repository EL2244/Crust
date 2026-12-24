import Sylvanite.Proof.Leak.Bounds.V192T.Ctx
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_theorem load_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_core.keygen.load_short cx b) (Of.sylvanite_core.keygen.load_short.tr d cx b) _ _
bound_theorem shorten : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_core.keygen.shorten cx b) (Of.sylvanite_core.keygen.shorten.tr d cx b) _ _
bound_theorem load_sk : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_core.server.load_sk cx b) (Of.sylvanite_core.server.load_sk.tr d cx b) _ _
bound_theorem load_ek : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_core.server.load_ek cx b) (Of.sylvanite_core.server.load_ek.tr cx b) _ _
bound_theorem evaluate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx ek info x,
  ctx.post d hb cx → B (sylvanite_core.server.evaluate cx ek info x) (Of.sylvanite_core.server.evaluate.tr d cx ek info x) _ _
bound_theorem check : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx ek info x y,
  ctx.post d hb cx → B (sylvanite_core.server_check.verify cx ek info x y) (Of.sylvanite_core.server_check.verify.tr d cx ek info x y) _ _
bound_theorem tweak : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx kid info,
  ctx.post d hb cx → B (sylvanite_core.phash.tweak cx kid info) (Of.sylvanite_core.phash.tweak.tr d cx kid info) _ _
bound_le sk_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (sk : server.ServerKey), load_sk.post d hb (.Ok sk) → load_short.post d hb (.Ok sk.key)
end Sylvanite.Leak.Bounds.V192T
