import Sylvanite.Spec.ParShape
import Sylvanite.Proof.Leak.Bounds.V192T.Api
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.HintsReduce
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open sylvanite_reduce.guess.answer sylvanite_reduce.guess.tested sylvanite_reduce.guess.own sylvanite_reduce.guess.loaded sylvanite_reduce.guess.evaluated sylvanite_reduce.guess.test
bound_theorem dummy_load : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.load cx b) (Of.sylvanite_reduce.dummy.load.tr d cx b) _ _
bound_theorem dummy_vet : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b r,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.vet cx b r) (Of.sylvanite_reduce.dummy.vet.tr d cx b r) _ _
bound_theorem dummy_stored : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b r,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.stored cx b r) (Of.sylvanite_reduce.dummy.stored.tr d cx b r) _ _
bound_theorem dummy_prepare : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key info m o,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.prepare cx key info m o) (Of.sylvanite_reduce.dummy.prepare.tr d cx key info m o) _ _
bound_theorem dummy_renew : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key,
  ctx.post d hb cx → load_short.post d hb (.Ok key) → B (sylvanite_reduce.dummy.renew cx key) (Of.sylvanite_reduce.dummy.renew.tr cx key) _ _
bound_theorem dummy_blind : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key info tw,
  ctx.post d hb cx → load_short.post d hb (.Ok key) → info.val.length ≤ 65535 → tweak.post d hb (.Ok tw) → B (sylvanite_reduce.dummy.blind cx key info tw) (Of.sylvanite_reduce.dummy.blind.tr d cx key info tw) _ _
bound_theorem dummy_answer : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx req y,
  ctx.post d hb cx → dummy_blind.post d hb (some (req, y)) → B (sylvanite_reduce.dummy.answer cx y) (Of.sylvanite_reduce.dummy.answer.tr d cx y) _ _
bound_theorem dummy_pick : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.pick cx) (Of.sylvanite_reduce.dummy.pick.tr d cx) _ _
bound_theorem dummy_accepts : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx req y src resp,
  ctx.post d hb cx → dummy_blind.post d hb (some (req, y)) → dummy_pick.post d hb src → B (sylvanite_reduce.dummy.accepts cx y src resp) (Of.sylvanite_reduce.dummy.accepts.tr d cx y src resp) _ _
bound_theorem dummy_verified : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key info req,
  ctx.post d hb cx → load_short.post d hb (.Ok key) → B (sylvanite_reduce.dummy.verified cx key info req) (Of.sylvanite_reduce.dummy.verified.tr d cx key info req) _ _
bound_theorem dummy_again : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b info req,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.again cx b info req) (Of.sylvanite_reduce.dummy.again.tr d cx b info req) _ _
bound_theorem dummy_permit : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx r info n,
  ctx.post d hb cx → B (sylvanite_reduce.dummy.permit cx r info n) (Of.sylvanite_reduce.dummy.permit.tr d cx r info n) _ _
bound_theorem guess_make : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) w,
  B (sylvanite_reduce.guess.make (num(id_V192T)#u8) w) (Of.sylvanite_reduce.guess.make.tr d (num(id_V192T)#u8) w) _ _
bound_theorem guess_mint : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) w,
  B (sylvanite_reduce.guess.mint (num(id_V192T)#u8) w) (Of.sylvanite_reduce.guess.mint.tr d (num(id_V192T)#u8) w) _ _
bound_theorem guess_own3 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) sk pk (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 3#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 3#u8 msg) _ _
bound_theorem guess_own4 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) sk pk (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 4#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 4#u8 msg) _ _
bound_theorem guess_own5 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) sk pk (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 5#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 5#u8 msg) _ _
bound_theorem guess_own7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) sk pk (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.own (num(id_V192T)#u8) sk pk 7#u8 msg) (Of.sylvanite_reduce.guess.own.tr d (num(id_V192T)#u8) sk pk 7#u8 msg) _ _
bound_theorem guess_answer3 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) k r (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  guess_mint.post d hb (some (k, r)) → All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 3#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 3#u8 msg) _ _
bound_theorem guess_answer4 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) k r (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  guess_mint.post d hb (some (k, r)) → All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 4#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 4#u8 msg) _ _
bound_theorem guess_answer5 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) k r (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  guess_mint.post d hb (some (k, r)) → All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 5#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 5#u8 msg) _ _
bound_theorem guess_answer7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) k r (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  guess_mint.post d hb (some (k, r)) → All (fun v => v.val.length ≤ l) msg.val → B (sylvanite_reduce.guess.answer (num(id_V192T)#u8) k 7#u8 msg) (Of.sylvanite_reduce.guess.answer.tr d (num(id_V192T)#u8) k 7#u8 msg) _ _
bound_le dummy_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) key, dummy_load.post d hb (some key) → load_short.post d hb (.Ok key)
bound_le vetted_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) key, dummy_vet.post d hb (some key) → load_short.post d hb (.Ok key)
bound_le stored_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) key, dummy_stored.post d hb (some key) → load_short.post d hb (.Ok key)
bound_le renewed_key : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) key, dummy_renew.post d hb key → load_short.post d hb (.Ok key)
bound_le prepared : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) tw, dummy_prepare.post d hb (some tw) → tweak.post d hb (.Ok tw)
end Sylvanite.Leak.Bounds.V192T
