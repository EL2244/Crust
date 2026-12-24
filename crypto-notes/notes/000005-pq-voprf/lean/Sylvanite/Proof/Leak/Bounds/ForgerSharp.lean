import Sylvanite.Proof.Leak.Bounds.ForgerLight
/-! The parts of the step of forger.rs that follows a test. -/
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.Forger
bound_open sylvanite_reduce.forger.pay sylvanite_reduce.forger.forge
bound_theorem has : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) m j,
  B (sylvanite_reduce.layer.has m j) (Of.sylvanite_reduce.layer.has.tr m j) (fun _ => True) _
bound_theorem isLive : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s i,
  B (sylvanite_reduce.forger.is_live s i) (Of.sylvanite_reduce.forger.is_live.tr s i) (fun _ => True) _
bound_theorem pair : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) i t,
  B (sylvanite_reduce.books.pair i t) (Of.sylvanite_reduce.books.pair.tr i t) (fun _ => True) _
bound_theorem join : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) a b,
  B (sylvanite_reduce.books.join a b) (Of.sylvanite_reduce.books.join.tr a b) (fun _ => True) _
bound_theorem member : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) t k,
  B (sylvanite_reduce.books.member t k) (Of.sylvanite_reduce.books.member.tr t k) (fun _ => True) _
bound_theorem count : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) t k,
  B (sylvanite_reduce.books.count t k) (Of.sylvanite_reduce.books.count.tr t k) (fun _ => True) _
bound_theorem pay : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) f (p : alloc.vec.Vec U8) k n (m : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.forger.pay f p k n m) (Of.sylvanite_reduce.forger.pay.tr f p k n m) (fun _ => True) _
bound_theorem forge : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) s (m : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ),
  All (fun v => v.val.length ≤ l) m.val → B (sylvanite_reduce.forger.forge s m) (Of.sylvanite_reduce.forger.forge.tr s m) (fun _ => True) _
end Sylvanite.Leak.Bounds.Forger
