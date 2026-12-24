import Sylvanite.Proof.Leak.Bounds.P192T.Round
import Sylvanite.Proof.Leak.Bounds.ForgerLight
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.P192T.Forger
bound_inline transcript.grind_range
bound_open sylvanite_reduce.forger.step sylvanite_reduce.forger.ready sylvanite_reduce.forger.call sylvanite_reduce.forger.point sylvanite_reduce.forger.answered sylvanite_reduce.forger.evaluated sylvanite_reduce.forger.repeated sylvanite_reduce.forger.on_eval sylvanite_reduce.forger.on_value sylvanite_reduce.forger.tested sylvanite_reduce.forger.on_request sylvanite_reduce.forger.vetted sylvanite_reduce.forger.blinded sylvanite_reduce.forger.closing sylvanite_reduce.forger.finishing sylvanite_reduce.forger.verdict sylvanite_reduce.layer.down
bound_theorem kept : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (b : Bool) req y,
  dummy_blind.post d hb (some (req, y)) → B (if b then Result.ok (some y) else Result.ok none) (if b then [.op] else [.op]) _ _
bound_theorem evaluated : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.forger.step cx u (.Evaluated s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Evaluated s m) op x w) (fun _ => True) _
bound_theorem tested : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → All (fun v => v.val.length ≤ num(digestBytes)) (vals s.fun.table) → w.val.length ≤ num(digestWords) → B (sylvanite_reduce.forger.step cx u (.Tested s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Tested s m) op x w) (fun _ => True) _
bound_theorem ready5 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → x.val.length ≤ 3 → All (fun v => v.val.length ≤ l) x.val → All (fun v => v.val.length ≤ 1048576) (vals s.cl.replies) → B (sylvanite_reduce.forger.step cx u (.Ready s) 5#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 5#u8 x w) (fun _ => True) _
bound_theorem ready6 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 6#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 6#u8 x w) (fun _ => True) _
bound_theorem ready8 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 8#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 8#u8 x w) (fun _ => True) _
bound_theorem ready9 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 9#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 9#u8 x w) (fun _ => True) _
bound_theorem made : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) whole key a (r : alloc.vec.Vec U8) req y (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → load_short.post d hb (.Ok key) → r.val.length ≤ 16777216 → dummy_blind.post d hb (some (req, y)) → B (sylvanite_reduce.forger.step cx u (.Made s m whole key a r y) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Made s m whole key a r y) op x w) (fun _ => True) _
bound_theorem picking : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) m ans y (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → B (sylvanite_reduce.forger.step cx u (.Picking s m ans y) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Picking s m ans y) op x w) (fun _ => True) _
bound_theorem opening : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) m (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → B (sylvanite_reduce.forger.step cx u (.Opening s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Opening s m) op x w) (fun _ => True) _
bound_theorem closing : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) m (ans : alloc.vec.Vec (alloc.vec.Vec U8)) req y src (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → ans.val.length ≤ 4 → dummy_blind.post d hb (some (req, y)) → dummy_pick.post d hb src → B (sylvanite_reduce.forger.step cx u (.Closing s m ans y src) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Closing s m ans y src) op x w) (fun _ => True) _
bound_theorem finishing : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) src (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → All (fun v => kept.post d hb v) (vals s.cl.sessions) → dummy_pick.post d hb src → B (sylvanite_reduce.forger.step cx u (.Finishing s m src) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Finishing s m src) op x w) (fun _ => True) _
end Sylvanite.Leak.Bounds.P192T.Forger
