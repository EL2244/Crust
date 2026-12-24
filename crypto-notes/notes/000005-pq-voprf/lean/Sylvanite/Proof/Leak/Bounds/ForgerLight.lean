import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.More
/-! The steps of forger.rs whose cost does not depend on the suite. -/
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.Forger
bound_open sylvanite_reduce.forger.step sylvanite_reduce.forger.ready sylvanite_reduce.forger.call sylvanite_reduce.forger.label sylvanite_reduce.forger.point sylvanite_reduce.forger.checked sylvanite_reduce.forger.pay sylvanite_reduce.forger.forge sylvanite_reduce.forger.valued sylvanite_reduce.forger.out sylvanite_reduce.forger.patch sylvanite_reduce.forger.relay sylvanite_reduce.forger.on_finish
  sylvanite_reduce.layer.down
bound_theorem short : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (m : alloc.vec.Vec (alloc.vec.Vec U8)),
  m.val.length ≤ 5 → All (fun v => v.val.length ≤ 65535) m.val → B (sylvanite_reduce.forger.copy m) (Of.sylvanite_reduce.forger.copy.tr m) _ _
bound_theorem hash : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) b,
  B (sylvanite_reduce.forger.hash b) (Of.sylvanite_reduce.forger.hash.tr d b) (fun _ => True) _
bound_theorem parse : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b, B (sylvanite_reduce.books.parse cx b) (Of.sylvanite_reduce.books.parse.tr cx b) _ _
bound_theorem down : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) op (m : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), m.val.length ≤ 4 → All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.layer.down op m 0#usize) (Of.sylvanite_reduce.layer.down.tr op m 0#usize) (fun _ => True) _
bound_theorem one : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) v,
  B (sylvanite_reduce.forger.one v) (Of.sylvanite_reduce.forger.one.tr v) (fun _ => True) _
bound_theorem two : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) v y,
  B (sylvanite_reduce.forger.two v y) (Of.sylvanite_reduce.forger.two.tr v y) (fun _ => True) _
bound_theorem idle : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (z : Unit),
  B (sylvanite_reduce.forger.idle ) (Of.sylvanite_reduce.forger.idle.tr ) _ _
bound_theorem label : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) t (m : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.forger.label t m) (Of.sylvanite_reduce.forger.label.tr t m) (fun _ => True) _
bound_theorem enliven : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) t n (m : alloc.vec.Vec (alloc.vec.Vec U8)),
  All (fun v => v.val.length ≤ 67108864) m.val → B (sylvanite_reduce.forger.enliven t n m) (Of.sylvanite_reduce.forger.enliven.tr t n m) (fun _ => True) _
bound_theorem fresh : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  B (sylvanite_reduce.forger.step cx u .Fresh op x w) (Of.sylvanite_reduce.forger.step.tr d cx u .Fresh op x w) (fun _ => True) _
bound_theorem making : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) k n (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ 67108864) x.val → B (sylvanite_reduce.forger.step cx u (.Making k n) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Making k n) op x w) (fun _ => True) _
bound_theorem relay : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  B (sylvanite_reduce.forger.step cx u (.Relay s) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Relay s) op x w) (fun _ => True) _
bound_theorem checked : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.forger.step cx u (.Checked s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Checked s m) op x w) (fun _ => True) _
bound_theorem patch : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (k v : alloc.vec.Vec U8) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ num(digestBytes)) (vals s.fun.table) → v.val.length ≤ 136 → w.val.length ≤ num(digestWords) → B (sylvanite_reduce.forger.step cx u (.Patch s k v) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Patch s k v) op x w) (fun _ => True) _
bound_theorem valued : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → All (fun v => v.val.length ≤ num(digestBytes)) (vals s.fun.table) → w.val.length ≤ num(digestWords) → B (sylvanite_reduce.forger.step cx u (.Valued s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Valued s m) op x w) (fun _ => True) _
bound_theorem outs : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (ans ys : alloc.vec.Vec (alloc.vec.Vec U8)) j (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → All (fun v => v.val.length ≤ num(digestBytes)) (vals s.fun.table) → w.val.length ≤ num(digestWords) → ys.val.length ≤ 1027 → All (fun v => v.val.length ≤ num(digestBytes)) ys.val → ans.val.length ≤ 4 → B (sylvanite_reduce.forger.step cx u (.Outs s m ans ys j) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Outs s m ans ys j) op x w) (fun _ => True) _
bound_theorem last : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (m : alloc.vec.Vec (alloc.vec.Vec U8)) (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  short.post d hb m → B (sylvanite_reduce.forger.step cx u (.Last s m) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Last s m) op x w) (fun _ => True) _
bound_theorem rest : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) (p : alloc.vec.Vec U8) n (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  p.val.length ≤ 65568 → All (fun v => short.post d hb v) (vals s.fun.found) → B (sylvanite_reduce.forger.step cx u (.Rest s p n) op x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Rest s p n) op x w) (fun _ => True) _
bound_theorem ready3 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  x.val.length ≤ 1 → All (fun v => v.val.length ≤ 16) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 3#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 3#u8 x w) (fun _ => True) _
bound_theorem ready4 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  x.val.length ≤ 1 → All (fun v => v.val.length ≤ 16) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 4#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 4#u8 x w) (fun _ => True) _
bound_theorem ready7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  B (sylvanite_reduce.forger.step cx u (.Ready s) 7#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 7#u8 x w) (fun _ => True) _
bound_theorem ready10 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St)  (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ l) x.val → B (sylvanite_reduce.forger.step cx u (.Ready s) 10#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready s) 10#u8 x w) (fun _ => True) _
bound_theorem forged1 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) ks bk cl fn f (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  All (fun v => v.val.length ≤ l) x.val → B (sylvanite_reduce.forger.step cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 1#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 1#u8 x w) (fun _ => True) _
bound_theorem forged2 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) ks bk cl fn f (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  B (sylvanite_reduce.forger.step cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 2#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 2#u8 x w) (fun _ => True) _
bound_theorem forged255 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) ks bk cl fn f (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  short.post d hb f → B (sylvanite_reduce.forger.step cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 255#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, some f⟩) 255#u8 x w) (fun _ => True) _
bound_theorem plain255 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx u (s : sylvanite_reduce.forger.St) ks bk cl fn (op : U8) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (w : alloc.vec.Vec U64) (l : ℕ),
  B (sylvanite_reduce.forger.step cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 255#u8 x w) (Of.sylvanite_reduce.forger.step.tr d cx u (.Ready ⟨ks, bk, cl, fn, none⟩) 255#u8 x w) (fun _ => True) _
bound_theorem done : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s m,
  B (sylvanite_reduce.forger.done s m) (Of.sylvanite_reduce.forger.done.tr s m) (fun _ => True) _
bound_theorem num : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) n, B (sylvanite_reduce.layer.num n) (Of.sylvanite_reduce.layer.num.tr n) _ _
bound_theorem leak2 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) a, B (sylvanite_reduce.forger.leak 2#usize a) (Of.sylvanite_reduce.forger.leak.tr 2#usize a) (fun _ => True) _
bound_theorem reply : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) v, B (sylvanite_reduce.layer.reply v none none false) (Of.sylvanite_reduce.layer.reply.tr v none none false) (fun _ => True) _
bound_theorem unstarted : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s whole m, B (sylvanite_reduce.forger.unstarted s whole m) (Of.sylvanite_reduce.forger.unstarted.tr s whole m) (fun _ => True) _
end Sylvanite.Leak.Bounds.Forger
