import Sylvanite.Spec.ParShape
import Sylvanite.Proof.Leak.Bounds.V192T.Ctx
import Sylvanite.Proof.Leak.Bounds.V192T.Load
import Sylvanite.Proof.Leak.Bounds.V192T.Validate
import Sylvanite.Proof.Leak.Bounds.V192T.Verify
import Sylvanite.Proof.Leak.Bounds.V192T.Generate
import Sylvanite.Proof.Leak.Bounds.V192T.Client
import Sylvanite.Proof.Leak.Bounds.V192T.Api
import Sylvanite.Proof.Leak.Bounds.V192T.ReduceOmuFront
import Sylvanite.Proof.Leak.Bounds.V192T.ReduceDummy
import Sylvanite.Proof.Leak.Bound.Shake
import Meta.BoundFact
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Bounds.V192T
section
variable [Wt] [H : Hasher] (d : HDict H) (hb : HB H d)
include hb
theorem Round.ctx  :
    B (sylvanite_core.params_ctx.Ctx.new suites.V192T) (Of.sylvanite_core.params_ctx.Ctx.new.tr suites.V192T) (ctx.post d hb) ⟨2 ^ 25, 2 ^ 15, 0, 0⟩ :=
  (V192T.ctx d hb ).cost (by simp only [Cost.Le]; omega)
theorem Round.load_short (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.keygen.load_short cx b) (Of.sylvanite_core.keygen.load_short.tr d cx b) (load_short.post d hb) ⟨64 * b.val.length + 2 ^ 28, 8 * b.val.length + 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.load_short d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.shorten (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.keygen.shorten cx b) (Of.sylvanite_core.keygen.shorten.tr d cx b) (shorten.post d hb) ⟨64 * b.val.length + 2 ^ 28, 8 * b.val.length + 2 ^ 20, 2 ^ 19, 8 * b.val.length + 2 ^ 25⟩ :=
  (V192T.shorten d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.load_sk (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.server.load_sk cx b) (Of.sylvanite_core.server.load_sk.tr d cx b) (load_sk.post d hb) ⟨2 ^ 29, 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.load_sk d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.load_ek (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.server.load_ek cx b) (Of.sylvanite_core.server.load_ek.tr cx b) (load_ek.post d hb) ⟨2 ^ 17, 2 ^ 9, 0, 0⟩ :=
  (V192T.load_ek d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.evaluate (cx) (ek) (info) (x) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.server.evaluate cx ek info x) (Of.sylvanite_core.server.evaluate.tr d cx ek info x) (evaluate.post d hb) ⟨1 * x.val.length + 2 * info.val.length + 2 ^ 29, 1 * x.val.length + 1 * info.val.length + 2 ^ 17, 2 ^ 7, 1 * x.val.length + 2 * info.val.length + 2 ^ 23⟩ :=
  (V192T.evaluate d hb cx ek info x h0).cost (by simp only [Cost.Le]; omega)
theorem Round.check (cx) (ek) (info) (x) (y) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.server_check.verify cx ek info x y) (Of.sylvanite_core.server_check.verify.tr d cx ek info x y) (check.post d hb) ⟨2 * info.val.length + 2 ^ 29, 1 * info.val.length + 2 ^ 17, 2 ^ 7, 2 * info.val.length + 2 ^ 23⟩ :=
  (V192T.check d hb cx ek info x y h0).cost (by simp only [Cost.Le]; omega)
theorem Round.tweak (cx) (kid) (info) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.phash.tweak cx kid info) (Of.sylvanite_core.phash.tweak.tr d cx kid info) (tweak.post d hb) ⟨2 ^ 29, 2 ^ 17, 2 ^ 7, 2 ^ 23⟩ :=
  (V192T.tweak d hb cx kid info h0).cost (by simp only [Cost.Le]; omega)
theorem Round.validate (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.keygen.validate cx b) (Of.sylvanite_core.keygen.validate.tr d cx b) (validate.post d hb) ⟨64 * b.val.length + 2 ^ 33, 8 * b.val.length + 2 ^ 24, 2 ^ 23, 8 * b.val.length + 2 ^ 29⟩ :=
  (V192T.validate d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.verify_request (cx) (key) (info) (req) (h0 : ctx.post d hb cx) (h1 : load_short.post d hb (.Ok key)) :
    B (sylvanite_core.server.verify_request cx key info req) (Of.sylvanite_core.server.verify_request.tr d cx key info req) (verify_request.post d hb) ⟨64 * req.val.length + 1 * info.val.length + 2 ^ 31, 8 * req.val.length + 1 * info.val.length + 2 ^ 23, 2 ^ 19, 1 * info.val.length + 2 ^ 25⟩ :=
  (V192T.verify_request d hb cx key info req h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.blind_evaluate (cx) (sk) (info) (req) (h0 : ctx.post d hb cx) (h1 : load_sk.post d hb (.Ok sk)) :
    B (sylvanite_core.server.blind_evaluate cx sk info req) (Of.sylvanite_core.server.blind_evaluate.tr d cx sk info req) (blind_evaluate.post d hb) ⟨64 * req.val.length + 2 * info.val.length + 2 ^ 36, 8 * req.val.length + 1 * info.val.length + 2 ^ 23, 2 ^ 19, 2 * info.val.length + 2 ^ 25⟩ :=
  (V192T.blind_evaluate d hb cx sk info req h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.attempt (cx) (s) (a) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.keygen.attempt cx s a) (Of.sylvanite_core.keygen.attempt.tr d cx s a) (attempt.post d hb) ⟨2 ^ 41, 2 ^ 24, 2 ^ 33, 2 ^ 39⟩ :=
  (V192T.attempt d hb cx s a h0).cost (by simp only [Cost.Le]; omega)
theorem Round.generate (cx) (s) (h0 : ctx.post d hb cx) :
    B (sylvanite_core.keygen.generate cx s) (Of.sylvanite_core.keygen.generate.tr d cx s) (generate.post d hb) ⟨2 ^ 49, 2 ^ 24, 2 ^ 41, 2 ^ 47⟩ :=
  (V192T.generate d hb cx s h0).cost (by simp only [Cost.Le]; omega)
theorem Round.blind (cx) (key) (info) (xs : alloc.vec.Vec (alloc.vec.Vec U8)) (r) (h0 : ctx.post d hb cx) (h1 : load_short.post d hb (.Ok key)) (h2 : info.val.length ≤ 65535) (h3 : xs.val.length ≤ 4096) (h4 : All (fun v => v.val.length ≤ 65535) xs.val) :
    B (sylvanite_core.client.blind cx key info xs r) (Of.sylvanite_core.client.blind.tr d cx key info xs r) (blind.post d hb) ⟨2 ^ 45, 2 ^ 23, 2 ^ 38, 2 ^ 44⟩ :=
  (V192T.blind d hb cx key info xs r h0 h1 h2 h3 h4).cost (by simp only [Cost.Le]; omega)
theorem Round.finalize (cx) (req) (st) (resp) (h0 : ctx.post d hb cx) (h1 : blind.post d hb (.Ok (req, st))) :
    B (sylvanite_core.client.finalize cx st resp) (Of.sylvanite_core.client.finalize.tr d cx st resp) (finalize.post d hb) ⟨2 ^ 37, 2 ^ 20, 2 ^ 6, 2 ^ 23⟩ :=
  (V192T.finalize d hb cx req st resp h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.api_validate_any (b) :
    B (sylvanite_core.api.PublicKey.validate_any (num(id_V192T)#u8) b) (Of.sylvanite_core.api.PublicKey.validate_any.tr d (num(id_V192T)#u8) b) (api_validate_any.post d hb) ⟨64 * b.val.length + 2 ^ 33, 8 * b.val.length + 2 ^ 24, 2 ^ 23, 8 * b.val.length + 2 ^ 29⟩ :=
  (V192T.api_validate_any d hb b).cost (by simp only [Cost.Le]; omega)
theorem Round.api_validate (b) (r) :
    B (sylvanite_core.api.PublicKey.validate (num(id_V192T)#u8) b r) (Of.sylvanite_core.api.PublicKey.validate.tr d (num(id_V192T)#u8) b r) (api_validate.post d hb) ⟨64 * b.val.length + 2 ^ 33, 8 * b.val.length + 2 ^ 24, 2 ^ 23, 8 * b.val.length + 2 ^ 29⟩ :=
  (V192T.api_validate d hb b r).cost (by simp only [Cost.Le]; omega)
theorem Round.api_shorten (b) :
    B (sylvanite_core.api.PublicKey.shorten (num(id_V192T)#u8) b) (Of.sylvanite_core.api.PublicKey.shorten.tr d (num(id_V192T)#u8) b) (api_shorten.post d hb) ⟨64 * b.val.length + 2 ^ 28, 8 * b.val.length + 2 ^ 20, 2 ^ 19, 8 * b.val.length + 2 ^ 25⟩ :=
  (V192T.api_shorten d hb b).cost (by simp only [Cost.Le]; omega)
theorem Round.api_from_short (b) (r) :
    B (sylvanite_core.api.PublicKey.from_short (num(id_V192T)#u8) b r) (Of.sylvanite_core.api.PublicKey.from_short.tr d (num(id_V192T)#u8) b r) (api_from_short.post d hb) ⟨2 ^ 28, 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.api_from_short d hb b r).cost (by simp only [Cost.Le]; omega)
theorem Round.api_blind (pk) (xs : alloc.vec.Vec (alloc.vec.Vec U8)) (info) (r) (h0 : api_from_short.post d hb (.Ok pk)) (h1 : info.val.length ≤ 65535) (h2 : xs.val.length ≤ 4096) (h3 : All (fun v => v.val.length ≤ 65535) xs.val) :
    B (sylvanite_core.api.PublicKey.blind pk xs info r) (Of.sylvanite_core.api.PublicKey.blind.tr d pk xs info r) (api_blind.post d hb) ⟨2 ^ 45, 2 ^ 23, 2 ^ 38, 2 ^ 44⟩ :=
  (V192T.api_blind d hb pk xs info r h0 h1 h2 h3).cost (by simp only [Cost.Le]; omega)
theorem Round.api_finalize (pk) (req) (s) (resp) (h0 : api_from_short.post d hb (.Ok pk)) (h1 : api_blind.post d hb (.Ok (req, s))) :
    B (sylvanite_core.api.PublicKey.finalize pk s resp) (Of.sylvanite_core.api.PublicKey.finalize.tr d pk s resp) (api_finalize.post d hb) ⟨2 ^ 37, 2 ^ 20, 2 ^ 6, 2 ^ 23⟩ :=
  (V192T.api_finalize d hb pk req s resp h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.api_finalize_one (pk) (req) (s) (resp) (h0 : api_from_short.post d hb (.Ok pk)) (h1 : api_blind.post d hb (.Ok (req, s))) :
    B (sylvanite_core.api.PublicKey.finalize_one pk s resp) (Of.sylvanite_core.api.PublicKey.finalize_one.tr d pk s resp) (api_finalize_one.post d hb) ⟨2 ^ 37, 2 ^ 20, 2 ^ 6, 2 ^ 23⟩ :=
  (V192T.api_finalize_one d hb pk req s resp h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.api_derive_seed (m) (x) :
    B (sylvanite_core.api.derive_seed (num(id_V192T)#u8) m x) (Of.sylvanite_core.api.derive_seed.tr d (num(id_V192T)#u8) m x) (api_derive_seed.post d hb) ⟨1 * x.val.length + 1 * m.val.length + 2 ^ 9, 1 * x.val.length + 1 * m.val.length + 2 ^ 6, 2 ^ 1, 1 * x.val.length + 1 * m.val.length + 2 ^ 6⟩ :=
  (V192T.api_derive_seed d hb m x).cost (by simp only [Cost.Le]; omega)
theorem Round.api_generate (s) :
    B (sylvanite_core.api.Server.generate (num(id_V192T)#u8) s) (Of.sylvanite_core.api.Server.generate.tr d (num(id_V192T)#u8) s) (api_generate.post d hb) ⟨2 ^ 49, 2 ^ 24, 2 ^ 41, 2 ^ 47⟩ :=
  (V192T.api_generate d hb s).cost (by simp only [Cost.Le]; omega)
theorem Round.api_from_seed (s) :
    B (sylvanite_core.api.Server.from_seed (num(id_V192T)#u8) s) (Of.sylvanite_core.api.Server.from_seed.tr d (num(id_V192T)#u8) s) (api_from_seed.post d hb) ⟨2 ^ 50, 2 ^ 24, 2 ^ 42, 2 ^ 48⟩ :=
  (V192T.api_from_seed d hb s).cost (by simp only [Cost.Le]; omega)
theorem Round.api_load (b) :
    B (sylvanite_core.api.Server.load (num(id_V192T)#u8) b) (Of.sylvanite_core.api.Server.load.tr d (num(id_V192T)#u8) b) (api_load.post d hb) ⟨1 * b.val.length + 2 ^ 29, 1 * b.val.length + 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.api_load d hb b).cost (by simp only [Cost.Le]; omega)
theorem Round.api_public_key (s) (h0 : api_load.post d hb (.Ok s)) :
    B (sylvanite_core.api.Server.public_key s) (Of.sylvanite_core.api.Server.public_key.tr d s) (api_public_key.post d hb) ⟨2 ^ 49, 2 ^ 24, 2 ^ 41, 2 ^ 47⟩ :=
  (V192T.api_public_key d hb s h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_check_public_key (s) (b) (h0 : api_load.post d hb (.Ok s)) :
    B (sylvanite_core.api.Server.check_public_key s b) (Of.sylvanite_core.api.Server.check_public_key.tr d s b) (api_check_public_key.post d hb) ⟨64 * b.val.length + 2 ^ 33, 8 * b.val.length + 2 ^ 24, 2 ^ 23, 8 * b.val.length + 2 ^ 29⟩ :=
  (V192T.api_check_public_key d hb s b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_blind_evaluate (s) (req) (info) (h0 : api_load.post d hb (.Ok s)) :
    B (sylvanite_core.api.Server.blind_evaluate s req info) (Of.sylvanite_core.api.Server.blind_evaluate.tr d s req info) (api_blind_evaluate.post d hb) ⟨4 * info.val.length + 2 ^ 37, 1 * info.val.length + 2 ^ 23, 2 ^ 19, 4 * info.val.length + 2 ^ 25⟩ :=
  (V192T.api_blind_evaluate d hb s req info h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_evaluate (s) (x) (info) (h0 : api_load.post d hb (.Ok s)) :
    B (sylvanite_core.api.Server.evaluate s x info) (Of.sylvanite_core.api.Server.evaluate.tr d s x info) (api_evaluate.post d hb) ⟨1 * x.val.length + 2 * info.val.length + 2 ^ 29, 1 * x.val.length + 1 * info.val.length + 2 ^ 17, 2 ^ 7, 1 * x.val.length + 2 * info.val.length + 2 ^ 23⟩ :=
  (V192T.api_evaluate d hb s x info h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_evaluation_key (s) (h0 : api_load.post d hb (.Ok s)) :
    B (sylvanite_core.api.Server.evaluation_key s) (Of.sylvanite_core.api.Server.evaluation_key.tr s) (api_evaluation_key.post d hb) ⟨2 ^ 17, 2 ^ 9, 0, 0⟩ :=
  (V192T.api_evaluation_key d hb s h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_load_evaluator (b) :
    B (sylvanite_core.api.Evaluator.load (num(id_V192T)#u8) b) (Of.sylvanite_core.api.Evaluator.load.tr (num(id_V192T)#u8) b) (api_load_evaluator.post d hb) ⟨2 ^ 25, 2 ^ 15, 0, 0⟩ :=
  (V192T.api_load_evaluator d hb b).cost (by simp only [Cost.Le]; omega)
theorem Round.api_evaluator_evaluate (e) (x) (info) (h0 : api_load_evaluator.post d hb (.Ok e)) :
    B (sylvanite_core.api.Evaluator.evaluate e x info) (Of.sylvanite_core.api.Evaluator.evaluate.tr d e x info) (api_evaluator_evaluate.post d hb) ⟨1 * x.val.length + 2 * info.val.length + 2 ^ 29, 1 * x.val.length + 1 * info.val.length + 2 ^ 17, 2 ^ 7, 1 * x.val.length + 2 * info.val.length + 2 ^ 23⟩ :=
  (V192T.api_evaluator_evaluate d hb e x info h0).cost (by simp only [Cost.Le]; omega)
theorem Round.api_evaluator_verify (e) (x) (info) (y) (h0 : api_load_evaluator.post d hb (.Ok e)) :
    B (sylvanite_core.api.Evaluator.verify e x info y) (Of.sylvanite_core.api.Evaluator.verify.tr d e x info y) (api_evaluator_verify.post d hb) ⟨2 * info.val.length + 2 ^ 29, 1 * info.val.length + 2 ^ 17, 2 ^ 7, 2 * info.val.length + 2 ^ 23⟩ :=
  (V192T.api_evaluator_verify d hb e x info y h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_load (cx) (b) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.load cx b) (Of.sylvanite_reduce.dummy.load.tr d cx b) (dummy_load.post d hb) ⟨2 ^ 33, 2 ^ 24, 2 ^ 23, 2 ^ 29⟩ :=
  (V192T.dummy_load d hb cx b h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_vet (cx) (b) (r) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.vet cx b r) (Of.sylvanite_reduce.dummy.vet.tr d cx b r) (dummy_vet.post d hb) ⟨2 ^ 33, 2 ^ 24, 2 ^ 23, 2 ^ 29⟩ :=
  (V192T.dummy_vet d hb cx b r h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_stored (cx) (b) (r) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.stored cx b r) (Of.sylvanite_reduce.dummy.stored.tr d cx b r) (dummy_stored.post d hb) ⟨64 * b.val.length + 2 ^ 28, 8 * b.val.length + 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.dummy_stored d hb cx b r h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_prepare (cx) (key) (info) (m) (o) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.prepare cx key info m o) (Of.sylvanite_reduce.dummy.prepare.tr d cx key info m o) (dummy_prepare.post d hb) ⟨8 * m.val.length + 2 ^ 29, 2 ^ 17, 2 ^ 7, 2 ^ 23⟩ :=
  (V192T.dummy_prepare d hb cx key info m o h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_renew (cx) (key) (h0 : ctx.post d hb cx) (h1 : load_short.post d hb (.Ok key)) :
    B (sylvanite_reduce.dummy.renew cx key) (Of.sylvanite_reduce.dummy.renew.tr cx key) (dummy_renew.post d hb) ⟨2 ^ 24, 2 ^ 19, 0, 0⟩ :=
  (V192T.dummy_renew d hb cx key h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_blind (cx) (key) (info) (tw) (h0 : ctx.post d hb cx) (h1 : load_short.post d hb (.Ok key)) (h2 : info.val.length ≤ 65535) (h3 : tweak.post d hb (.Ok tw)) :
    B (sylvanite_reduce.dummy.blind cx key info tw) (Of.sylvanite_reduce.dummy.blind.tr d cx key info tw) (dummy_blind.post d hb) ⟨2 ^ 40, 2 ^ 23, 2 ^ 33, 2 ^ 39⟩ :=
  (V192T.dummy_blind d hb cx key info tw h0 h1 h2 h3).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_answer (cx) (req) (y) (h0 : ctx.post d hb cx) (h1 : dummy_blind.post d hb (some (req, y))) :
    B (sylvanite_reduce.dummy.answer cx y) (Of.sylvanite_reduce.dummy.answer.tr d cx y) (dummy_answer.post d hb) ⟨2 ^ 36, 2 ^ 20, 2 ^ 1, 2 ^ 20⟩ :=
  (V192T.dummy_answer d hb cx req y h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_pick (cx) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.pick cx) (Of.sylvanite_reduce.dummy.pick.tr d cx) (dummy_pick.post d hb) ⟨2 ^ 21, 2 ^ 12, 2 ^ 5, 2 ^ 11⟩ :=
  (V192T.dummy_pick d hb cx h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_accepts (cx) (req) (y) (src) (resp) (h0 : ctx.post d hb cx) (h1 : dummy_blind.post d hb (some (req, y))) (h2 : dummy_pick.post d hb src) :
    B (sylvanite_reduce.dummy.accepts cx y src resp) (Of.sylvanite_reduce.dummy.accepts.tr d cx y src resp) (dummy_accepts.post d hb) ⟨2 ^ 37, 2 ^ 20, 2 ^ 6, 2 ^ 22⟩ :=
  (V192T.dummy_accepts d hb cx req y src resp h0 h1 h2).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_verified (cx) (key) (info) (req) (h0 : ctx.post d hb cx) (h1 : load_short.post d hb (.Ok key)) :
    B (sylvanite_reduce.dummy.verified cx key info req) (Of.sylvanite_reduce.dummy.verified.tr d cx key info req) (dummy_verified.post d hb) ⟨1 * info.val.length + 2 ^ 31, 1 * info.val.length + 2 ^ 23, 2 ^ 19, 1 * info.val.length + 2 ^ 25⟩ :=
  (V192T.dummy_verified d hb cx key info req h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_again (cx) (b) (info) (req) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.again cx b info req) (Of.sylvanite_reduce.dummy.again.tr d cx b info req) (dummy_again.post d hb) ⟨1 * info.val.length + 2 ^ 33, 1 * info.val.length + 2 ^ 24, 2 ^ 23, 1 * info.val.length + 2 ^ 29⟩ :=
  (V192T.dummy_again d hb cx b info req h0).cost (by simp only [Cost.Le]; omega)
theorem Round.dummy_permit (cx) (r) (info) (n) (h0 : ctx.post d hb cx) :
    B (sylvanite_reduce.dummy.permit cx r info n) (Of.sylvanite_reduce.dummy.permit.tr d cx r info n) (dummy_permit.post d hb) ⟨2 ^ 29, 2 ^ 17, 2 ^ 7, 2 ^ 23⟩ :=
  (V192T.dummy_permit d hb cx r info n h0).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_make (w) :
    B (sylvanite_reduce.guess.make (num(id_V192T)#u8) w) (Of.sylvanite_reduce.guess.make.tr d (num(id_V192T)#u8) w) (guess_make.post d hb) ⟨2 ^ 49, 2 ^ 24, 2 ^ 41, 2 ^ 47⟩ :=
  (V192T.guess_make d hb w).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_mint (w) :
    B (sylvanite_reduce.guess.mint (num(id_V192T)#u8) w) (Of.sylvanite_reduce.guess.mint.tr d (num(id_V192T)#u8) w) (guess_mint.post d hb) ⟨2 ^ 49, 2 ^ 24, 2 ^ 41, 2 ^ 47⟩ :=
  (V192T.guess_mint d hb w).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_own3 (sk) (pk) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 3#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 3#u8 msg) (guess_own3.post d hb) ⟨2 * sk.val.length + 2 ^ 29, 1 * sk.val.length + 2 ^ 20, 2 ^ 19, 2 ^ 25⟩ :=
  (V192T.guess_own3 d hb sk pk msg l h0).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_own4 (sk) (pk) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 4#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 4#u8 msg) (guess_own4.post d hb) ⟨1 * pk.val.length + 2 ^ 6, 1 * pk.val.length + 2 ^ 7, 0, 0⟩ :=
  (V192T.guess_own4 d hb sk pk msg l h0).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_own5 (sk) (pk) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 5#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 5#u8 msg) (guess_own5.post d hb) ⟨1 * sk.val.length + 4 * l + 2 ^ 37, 1 * sk.val.length + 1 * l + 2 ^ 23, 2 ^ 20, 4 * l + 2 ^ 26⟩ :=
  (V192T.guess_own5 d hb sk pk msg l h0).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_own7 (sk) (pk) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 7#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 7#u8 msg) (guess_own7.post d hb) ⟨1 * sk.val.length + 2 * l + 2 ^ 29, 1 * sk.val.length + 1 * l + 2 ^ 20, 2 ^ 19, 2 * l + 2 ^ 26⟩ :=
  (V192T.guess_own7 d hb sk pk msg l h0).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_answer3 (k) (r) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : guess_mint.post d hb (some (k, r))) (h1 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 3#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 3#u8 msg) (guess_answer3.post d hb) ⟨2 ^ 8, 2 ^ 8, 0, 0⟩ :=
  (V192T.guess_answer3 d hb k r msg l h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_answer4 (k) (r) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : guess_mint.post d hb (some (k, r))) (h1 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 4#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 4#u8 msg) (guess_answer4.post d hb) ⟨2 ^ 21, 2 ^ 21, 0, 0⟩ :=
  (V192T.guess_answer4 d hb k r msg l h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_answer5 (k) (r) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : guess_mint.post d hb (some (k, r))) (h1 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 5#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 5#u8 msg) (guess_answer5.post d hb) ⟨4 * l + 2 ^ 37, 1 * l + 2 ^ 23, 2 ^ 20, 4 * l + 2 ^ 26⟩ :=
  (V192T.guess_answer5 d hb k r msg l h0 h1).cost (by simp only [Cost.Le]; omega)
theorem Round.guess_answer7 (k) (r) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) (h0 : guess_mint.post d hb (some (k, r))) (h1 : All (fun v => v.val.length ≤ l) msg.val) :
    B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 7#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 7#u8 msg) (guess_answer7.post d hb) ⟨2 * l + 2 ^ 29, 1 * l + 2 ^ 17, 2 ^ 7, 2 * l + 2 ^ 23⟩ :=
  (V192T.guess_answer7 d hb k r msg l h0 h1).cost (by simp only [Cost.Le]; omega)
end
bound_fact minted : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (k : sylvanite_reduce.guess.Kept) r, guess_mint.post d hb (some (k, r)) → k.sk.val.length ≤ 2 ^ 20 ∧ k.pk.val.length ≤ 2 ^ 20 ∧ k.ek.val.length ≤ 2 ^ 20 ∧ r.val.length ≤ num(digestBytes + 1)
bound_fact made : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) sk pk r, guess_make.post d hb (some (sk, pk, r)) → sk.val.length ≤ 2 ^ 20 ∧ pk.val.length ≤ 2 ^ 20 ∧ r.val.length ≤ num(digestBytes + 1)
bound_fact generated : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) pk sk, generate.post d hb (.Ok (pk, sk)) → pk.val.length ≤ 2 ^ 20 ∧ sk.val.length ≤ 2 ^ 20
bound_fact shortened : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b, shorten.post d hb (.Ok b) → b.val.length ≤ 2 ^ 20
bound_fact requested : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) req y, dummy_blind.post d hb (some (req, y)) → req.val.length ≤ 2 ^ 20
bound_fact answered : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) y, dummy_answer.post d hb y → y.val.length ≤ 2 ^ 20
bound_fact evaluated : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) y, blind_evaluate.post d hb (.Ok y) → y.val.length ≤ 2 ^ 20
open Shipped
theorem Alloc.api_validate_any (b) (lb : b.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.PublicKey.validate_any (num(id_V192T)#u8) b = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.validate_any.tr Of.shake.tr (num(id_V192T)#u8) b) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_validate_any Wt.zero _ Of.shake.tr HB.shake b) he n hn
  dsimp only at this; omega
theorem Alloc.api_validate (b) (r) (lb : b.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.PublicKey.validate (num(id_V192T)#u8) b r = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.validate.tr Of.shake.tr (num(id_V192T)#u8) b r) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_validate Wt.zero _ Of.shake.tr HB.shake b r) he n hn
  dsimp only at this; omega
theorem Alloc.api_shorten (b) (lb : b.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.PublicKey.shorten (num(id_V192T)#u8) b = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.shorten.tr Of.shake.tr (num(id_V192T)#u8) b) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_shorten Wt.zero _ Of.shake.tr HB.shake b) he n hn
  dsimp only at this; omega
theorem Alloc.api_from_short (b) (r)
    (a) (he : sylvanite_core.api.PublicKey.from_short (num(id_V192T)#u8) b r = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.from_short.tr Of.shake.tr (num(id_V192T)#u8) b r) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_from_short Wt.zero _ Of.shake.tr HB.shake b r) he n hn
  dsimp only at this; omega
theorem Alloc.api_blind (pk) (xs : alloc.vec.Vec (alloc.vec.Vec U8)) (info) (r) (h0 : @api_from_short.post Wt.zero _ Of.shake.tr HB.shake (.Ok pk)) (h1 : info.val.length ≤ 65535) (h2 : xs.val.length ≤ 4096) (h3 : All (fun v => v.val.length ≤ 65535) xs.val)
    (a) (he : sylvanite_core.api.PublicKey.blind pk xs info r = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.blind.tr Of.shake.tr pk xs info r) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_blind Wt.zero _ Of.shake.tr HB.shake pk xs info r h0 h1 h2 h3) he n hn
  dsimp only at this; omega
theorem Alloc.api_finalize (pk) (req) (s) (resp) (h0 : @api_from_short.post Wt.zero _ Of.shake.tr HB.shake (.Ok pk)) (h1 : @api_blind.post Wt.zero _ Of.shake.tr HB.shake (.Ok (req, s)))
    (a) (he : sylvanite_core.api.PublicKey.finalize pk s resp = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.finalize.tr Of.shake.tr pk s resp) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_finalize Wt.zero _ Of.shake.tr HB.shake pk req s resp h0 h1) he n hn
  dsimp only at this; omega
theorem Alloc.api_finalize_one (pk) (req) (s) (resp) (h0 : @api_from_short.post Wt.zero _ Of.shake.tr HB.shake (.Ok pk)) (h1 : @api_blind.post Wt.zero _ Of.shake.tr HB.shake (.Ok (req, s)))
    (a) (he : sylvanite_core.api.PublicKey.finalize_one pk s resp = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.PublicKey.finalize_one.tr Of.shake.tr pk s resp) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_finalize_one Wt.zero _ Of.shake.tr HB.shake pk req s resp h0 h1) he n hn
  dsimp only at this; omega
theorem Alloc.api_derive_seed (m) (x) (lm : m.val.length ≤ 2 ^ 26) (lx : x.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.derive_seed (num(id_V192T)#u8) m x = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.derive_seed.tr Of.shake.tr (num(id_V192T)#u8) m x) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_derive_seed Wt.zero _ Of.shake.tr HB.shake m x) he n hn
  dsimp only at this; omega
theorem Alloc.api_generate (s)
    (a) (he : sylvanite_core.api.Server.generate (num(id_V192T)#u8) s = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.generate.tr Of.shake.tr (num(id_V192T)#u8) s) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_generate Wt.zero _ Of.shake.tr HB.shake s) he n hn
  dsimp only at this; omega
theorem Alloc.api_from_seed (s)
    (a) (he : sylvanite_core.api.Server.from_seed (num(id_V192T)#u8) s = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.from_seed.tr Of.shake.tr (num(id_V192T)#u8) s) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_from_seed Wt.zero _ Of.shake.tr HB.shake s) he n hn
  dsimp only at this; omega
theorem Alloc.api_load (b) (lb : b.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Server.load (num(id_V192T)#u8) b = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.load.tr Of.shake.tr (num(id_V192T)#u8) b) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_load Wt.zero _ Of.shake.tr HB.shake b) he n hn
  dsimp only at this; omega
theorem Alloc.api_public_key (s) (h0 : @api_load.post Wt.zero _ Of.shake.tr HB.shake (.Ok s))
    (a) (he : sylvanite_core.api.Server.public_key s = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.public_key.tr Of.shake.tr s) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_public_key Wt.zero _ Of.shake.tr HB.shake s h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_check_public_key (s) (b) (h0 : @api_load.post Wt.zero _ Of.shake.tr HB.shake (.Ok s)) (lb : b.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Server.check_public_key s b = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.check_public_key.tr Of.shake.tr s b) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_check_public_key Wt.zero _ Of.shake.tr HB.shake s b h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_blind_evaluate (s) (req) (info) (h0 : @api_load.post Wt.zero _ Of.shake.tr HB.shake (.Ok s)) (linfo : info.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Server.blind_evaluate s req info = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.blind_evaluate.tr Of.shake.tr s req info) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_blind_evaluate Wt.zero _ Of.shake.tr HB.shake s req info h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_evaluate (s) (x) (info) (h0 : @api_load.post Wt.zero _ Of.shake.tr HB.shake (.Ok s)) (lx : x.val.length ≤ 2 ^ 26) (linfo : info.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Server.evaluate s x info = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.evaluate.tr Of.shake.tr s x info) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_evaluate Wt.zero _ Of.shake.tr HB.shake s x info h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_evaluation_key (s) (h0 : @api_load.post Wt.zero _ Of.shake.tr HB.shake (.Ok s))
    (a) (he : sylvanite_core.api.Server.evaluation_key s = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Server.evaluation_key.tr s) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_evaluation_key Wt.zero _ Of.shake.tr HB.shake s h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_load_evaluator (b)
    (a) (he : sylvanite_core.api.Evaluator.load (num(id_V192T)#u8) b = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Evaluator.load.tr (num(id_V192T)#u8) b) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_load_evaluator Wt.zero _ Of.shake.tr HB.shake b) he n hn
  dsimp only at this; omega
theorem Alloc.api_evaluator_evaluate (e) (x) (info) (h0 : @api_load_evaluator.post Wt.zero _ Of.shake.tr HB.shake (.Ok e)) (lx : x.val.length ≤ 2 ^ 26) (linfo : info.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Evaluator.evaluate e x info = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Evaluator.evaluate.tr Of.shake.tr e x info) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_evaluator_evaluate Wt.zero _ Of.shake.tr HB.shake e x info h0) he n hn
  dsimp only at this; omega
theorem Alloc.api_evaluator_verify (e) (x) (info) (y) (h0 : @api_load_evaluator.post Wt.zero _ Of.shake.tr HB.shake (.Ok e)) (linfo : info.val.length ≤ 2 ^ 26)
    (a) (he : sylvanite_core.api.Evaluator.verify e x info y = .ok a) (n) (hn : .alloc n ∈ Of.sylvanite_core.api.Evaluator.verify.tr Of.shake.tr e x info y) : n < 2 ^ 30 := by
  have := B.allocs (@Round.api_evaluator_verify Wt.zero _ Of.shake.tr HB.shake e x info y h0) he n hn
  dsimp only at this; omega
end Sylvanite.Leak.Bounds.V192T
