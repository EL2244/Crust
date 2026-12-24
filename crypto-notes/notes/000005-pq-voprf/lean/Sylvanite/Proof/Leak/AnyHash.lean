import Meta.Fwd
import Meta.Simulate
import Meta.Instrument
import Sylvanite.TCB.Traces.AnyPerm
import Sylvanite.TCB.Traces.Bridge
import Sylvanite.TCB.Traces.Decl
import Sylvanite.TCB.Traces.PasswordsHost
import Sylvanite.TCB.Traces.TokensOprf
/-! The simulators need not know the hash function: they may run on any other layer of a pair. -/
open sylvanite_core Aeneas.Std
namespace Sylvanite.Leak.AnyHash
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

sim_theorem derive_seed : ∀ p : PairF, Simulates (X := U8 × Slice U8 × Slice U8)
  (fun (id, m, l) => (lenS m, lenS l))
  (fun (id, m, l) => @api.derive_seed p.left id m l)
  (fun (id, m, l) => @Of.sylvanite_core.api.derive_seed.tr p.left p.d id m l)
  (fun (id, m, l) => @Of.sylvanite_core.api.derive_seed.sim p.right p.d' p.sd id m l)

sim_theorem blind : ∀ p : PairF, Simulates (X := api.PublicKey × alloc.vec.Vec (alloc.vec.Vec U8) × Slice U8 × Array U8 num(digestBytes)#usize)
  (fun (k, xs, info, rnd) => (shapePublic k, lens xs, lenS info))
  (fun (k, xs, info, rnd) => @api.PublicKey.blind p.left k xs info rnd)
  (fun (k, xs, info, rnd) => @Of.sylvanite_core.api.PublicKey.blind.tr p.left p.d k xs info rnd)
  (fun (k, xs, info, rnd) => @Of.sylvanite_core.api.PublicKey.blind.sim p.right p.d' p.sd k xs info rnd)

sim_theorem finalize : ∀ p : PairF, Simulates (X := api.PublicKey × api.Session × Slice U8)
  (fun (k, s, r) => (shapePublic k, shapeSession s, r))
  (fun (k, s, r) => @api.PublicKey.finalize p.left k s r)
  (fun (k, s, r) => @Of.sylvanite_core.api.PublicKey.finalize.tr p.left p.d k s r)
  (fun (k, s, r) => @Of.sylvanite_core.api.PublicKey.finalize.sim p.right p.d' p.sd k s r)

sim_theorem finalize_one : ∀ p : PairF, Simulates (X := api.PublicKey × api.Session × Slice U8)
  (fun (k, s, r) => (shapePublic k, shapeSession s, r))
  (fun (k, s, r) => @api.PublicKey.finalize_one p.left k s r)
  (fun (k, s, r) => @Of.sylvanite_core.api.PublicKey.finalize_one.tr p.left p.d k s r)
  (fun (k, s, r) => @Of.sylvanite_core.api.PublicKey.finalize_one.sim p.right p.d' p.sd k s r)

sim_theorem generate : ∀ p : PairF, Simulates (X := U8 × Array U8 num(digestBytes)#usize)
  (fun (id, seed) => id)
  (fun (id, seed) => @api.Server.generate p.left id seed)
  (fun (id, seed) => @Of.sylvanite_core.api.Server.generate.tr p.left p.d id seed)
  (fun (id, seed) => @Of.sylvanite_core.api.Server.generate.sim p.right p.d' p.sd id seed)

sim_theorem from_seed : ∀ p : PairF, Simulates (X := U8 × Array U8 num(digestBytes)#usize)
  (fun (id, seed) => id)
  (fun (id, seed) => @api.Server.from_seed p.left id seed)
  (fun (id, seed) => @Of.sylvanite_core.api.Server.from_seed.tr p.left p.d id seed)
  (fun (id, seed) => @Of.sylvanite_core.api.Server.from_seed.sim p.right p.d' p.sd id seed)

sim_theorem load : ∀ p : PairF, Simulates (X := U8 × Slice U8)
  (fun (id, sk) => (id, lenS sk))
  (fun (id, sk) => @api.Server.load p.left id sk)
  (fun (id, sk) => @Of.sylvanite_core.api.Server.load.tr p.left p.d id sk)
  (fun (id, sk) => @Of.sylvanite_core.api.Server.load.sim p.right p.d' p.sd id sk)

sim_theorem evaluate : ∀ p : PairF, Simulates (X := api.Server × Slice U8 × Slice U8)
  (fun (s, x, info) => (shapeServer s, lenS x, lenS info))
  (fun (s, x, info) => @api.Server.evaluate p.left s x info)
  (fun (s, x, info) => @Of.sylvanite_core.api.Server.evaluate.tr p.left p.d s x info)
  (fun (s, x, info) => @Of.sylvanite_core.api.Server.evaluate.sim p.right p.d' p.sd s x info)

sim_theorem evaluator_evaluate : ∀ p : PairF, Simulates (X := api.Evaluator × Slice U8 × Slice U8)
  (fun (s, x, info) => (shapeEvaluator s, lenS x, lenS info))
  (fun (s, x, info) => @api.Evaluator.evaluate p.left s x info)
  (fun (s, x, info) => @Of.sylvanite_core.api.Evaluator.evaluate.tr p.left p.d s x info)
  (fun (s, x, info) => @Of.sylvanite_core.api.Evaluator.evaluate.sim p.right p.d' p.sd s x info)

sim_theorem evaluator_verify : ∀ p : PairF, Simulates (X := api.Evaluator × Slice U8 × Slice U8 × Slice U8)
  (fun (s, x, info, o) => (shapeEvaluator s, lenS x, lenS info, lenS o))
  (fun (s, x, info, o) => @api.Evaluator.verify p.left s x info o)
  (fun (s, x, info, o) => @Of.sylvanite_core.api.Evaluator.verify.tr p.left p.d s x info o)
  (fun (s, x, info, o) => @Of.sylvanite_core.api.Evaluator.verify.sim p.right p.d' p.sd s x info o)

sim_theorem blind_evaluate : ∀ (p : PairF) (s s' : api.Server) req info info' sv, shapeServer s = shapeServer s' → lenS info = lenS info' →
  F (ROpt (RProd (RVec Top) (RVec Top))) (@server.verify_request p.left s.cx s.key.key info req)
    (@Of.sylvanite_core.server.verify_request.tr p.left p.d s.cx s.key.key info req) sv →
  F Top (@api.Server.blind_evaluate p.left s req info) (@Of.sylvanite_core.api.Server.blind_evaluate.tr p.left p.d s req info)
    (@Of.sylvanite_core.api.Server.blind_evaluate.given sv p.right p.d' p.sd s' req info')

end Sylvanite.Leak.AnyHash
