import Sylvanite.Spec.ParShape
import Sylvanite.Proof.Leak.Bounds.P192T.Generate
import Sylvanite.Proof.Leak.Bounds.P192T.Client
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.P192T
bound_inline transcript.grind_range
bound_theorem api_validate_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (sylvanite_core.api.PublicKey.validate_any (num(id_P192T)#u8) b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d (num(id_P192T)#u8) b) _ _
bound_theorem api_validate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (sylvanite_core.api.PublicKey.validate (num(id_P192T)#u8) b r) (Of.sylvanite_core.api.PublicKey.validate.tr d (num(id_P192T)#u8) b r) _ _
bound_theorem api_shorten : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (sylvanite_core.api.PublicKey.shorten (num(id_P192T)#u8) b) (Of.sylvanite_core.api.PublicKey.shorten.tr d (num(id_P192T)#u8) b) _ _
bound_theorem api_from_short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b r,
  B (sylvanite_core.api.PublicKey.from_short (num(id_P192T)#u8) b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d (num(id_P192T)#u8) b r) _ _
bound_theorem api_blind : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk (xs : alloc.vec.Vec (alloc.vec.Vec U8)) info r,
  api_from_short.post d hb (.Ok pk) → info.val.length ≤ 65535 → xs.val.length ≤ 4096 → All (fun v => v.val.length ≤ 65535) xs.val → B (sylvanite_core.api.PublicKey.blind pk xs info r) (Of.sylvanite_core.api.PublicKey.blind.tr d pk xs info r) _ _
bound_theorem api_finalize : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk req s resp,
  api_from_short.post d hb (.Ok pk) → api_blind.post d hb (.Ok (req, s)) → B (sylvanite_core.api.PublicKey.finalize pk s resp) (Of.sylvanite_core.api.PublicKey.finalize.tr d pk s resp) _ _
bound_theorem api_finalize_one : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk req s resp,
  api_from_short.post d hb (.Ok pk) → api_blind.post d hb (.Ok (req, s)) → B (sylvanite_core.api.PublicKey.finalize_one pk s resp) (Of.sylvanite_core.api.PublicKey.finalize_one.tr d pk s resp) _ _
bound_theorem api_derive_seed : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) m x,
  B (sylvanite_core.api.derive_seed (num(id_P192T)#u8) m x) (Of.sylvanite_core.api.derive_seed.tr d (num(id_P192T)#u8) m x) _ _
bound_theorem api_generate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s,
  B (sylvanite_core.api.Server.generate (num(id_P192T)#u8) s) (Of.sylvanite_core.api.Server.generate.tr d (num(id_P192T)#u8) s) _ _
bound_theorem api_from_seed : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s,
  B (sylvanite_core.api.Server.from_seed (num(id_P192T)#u8) s) (Of.sylvanite_core.api.Server.from_seed.tr d (num(id_P192T)#u8) s) _ _
bound_theorem api_load : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (sylvanite_core.api.Server.load (num(id_P192T)#u8) b) (Of.sylvanite_core.api.Server.load.tr d (num(id_P192T)#u8) b) _ _
bound_theorem api_public_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s,
  api_load.post d hb (.Ok s) → B (sylvanite_core.api.Server.public_key s) (Of.sylvanite_core.api.Server.public_key.tr d s) _ _
bound_theorem api_check_public_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s b,
  api_load.post d hb (.Ok s) → B (sylvanite_core.api.Server.check_public_key s b) (Of.sylvanite_core.api.Server.check_public_key.tr d s b) _ _
bound_theorem api_blind_evaluate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s req info,
  api_load.post d hb (.Ok s) → B (sylvanite_core.api.Server.blind_evaluate s req info) (Of.sylvanite_core.api.Server.blind_evaluate.tr d s req info) _ _
bound_theorem api_evaluate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s x info,
  api_load.post d hb (.Ok s) → B (sylvanite_core.api.Server.evaluate s x info) (Of.sylvanite_core.api.Server.evaluate.tr d s x info) _ _
bound_theorem api_evaluation_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s,
  api_load.post d hb (.Ok s) → B (sylvanite_core.api.Server.evaluation_key s) (Of.sylvanite_core.api.Server.evaluation_key.tr s) _ _
bound_theorem api_load_evaluator : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (sylvanite_core.api.Evaluator.load (num(id_P192T)#u8) b) (Of.sylvanite_core.api.Evaluator.load.tr (num(id_P192T)#u8) b) _ _
bound_theorem api_evaluator_evaluate : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) e x info,
  api_load_evaluator.post d hb (.Ok e) → B (sylvanite_core.api.Evaluator.evaluate e x info) (Of.sylvanite_core.api.Evaluator.evaluate.tr d e x info) _ _
bound_theorem api_evaluator_verify : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) e x info y,
  api_load_evaluator.post d hb (.Ok e) → B (sylvanite_core.api.Evaluator.verify e x info y) (Of.sylvanite_core.api.Evaluator.verify.tr d e x info y) _ _
bound_le valid_pk : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk, api_validate_any.post d hb (.Ok pk) → api_from_short.post d hb (.Ok pk)
bound_le valid_pk' : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk, api_validate.post d hb (.Ok pk) → api_from_short.post d hb (.Ok pk)
bound_le made_server : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s pk, api_generate.post d hb (.Ok (s, pk)) → api_load.post d hb (.Ok s)
end Sylvanite.Leak.Bounds.P192T
