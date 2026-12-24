import Sylvanite.Proof.Leak.Bounds.V192T.Generate
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.HintsReduce
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open omu.step omu.ready omu.on_pair omu.on_eval omu.asking omu.coins omu.putting serve.enter
bound_theorem omu_undone : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx st o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Undone st) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Undone st) o m w) (fun _ => True) ⟨2 ^ 25 + 128 * l, 2 ^ 30 + 0 * l, 0, 0⟩
bound_theorem omu_coins : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx st (cs : alloc.vec.Vec (alloc.vec.Vec U64)) o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → cs.val.length ≤ 3 → B (omu.step cf cx (.Coins st cs) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Coins st cs) o m w) (fun _ => True) ⟨2 ^ 25 + 128 * l, 2 ^ 30 + 0 * l, 0, 0⟩
bound_theorem omu_put : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx st (p : publish.Published) i o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → All (fun v => v.1.val.length ≤ 16777216) p.entries.val → B (omu.step cf cx (.Putting st p i) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Putting st p i) o m w) (fun _ => True) ⟨2 ^ 25 + 128 * l, 2 ^ 30 + 0 * l, 0, 0⟩
bound_theorem omu_publish : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (st : keys.Start) (cs : alloc.vec.Vec (alloc.vec.Vec U64)) o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → cs.val.length ≤ 4 → cf.cs.val.length ≤ 64 → st.a.val.length ≤ 262144 → st.b.val.length ≤ 262144 → st.u.val.length ≤ 524288 → st.v.val.length ≤ 524288 → B (omu.step cf cx (.Coins st cs) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Coins st cs) o m w) (fun _ => True) ⟨2 ^ 40 + 128 * l, 2 ^ 30 + 0 * l, 2 ^ 33, 2 ^ 39⟩
end Sylvanite.Leak.Bounds.V192T
