import Meta.Num
import Sylvanite.Proof.Leak.Bounds.V192T.Verify
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.HintsReduce
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open omu.step omu.ready omu.on_pair omu.on_eval omu.asking omu.coins omu.putting serve.enter
bound_theorem slots : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key tw u v (w : Slice U64),
  ctx.post d hb cx → load_short.post d hb (.Ok key) → tweak.post d hb (.Ok tw) → B (serve.slots_of cx key tw u v w) (Of.sylvanite_reduce.serve.slots_of.tr cx key tw u v w) _ _
bound_theorem omu_hash : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready sv) 1#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 1#u8 m w) (fun _ => True) ⟨2 ^ 16 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 0 + l⟩
bound_theorem omu_late : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx k0 s tag (left : U128) inputs right (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → left.val ≤ 0 → B (omu.step cf cx (.Ready ⟨k0, s, tag, ⟨true, left, inputs⟩, right⟩) 5#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready ⟨k0, s, tag, ⟨true, left, inputs⟩, right⟩) 5#u8 m w) (fun _ => True) ⟨2 ^ 16 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 0 + l⟩
bound_theorem omu_refused : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx k0 s tag left inputs right (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready ⟨k0, s, tag, ⟨false, left, inputs⟩, right⟩) 5#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready ⟨k0, s, tag, ⟨false, left, inputs⟩, right⟩) 5#u8 m w) (fun _ => True) ⟨2 ^ 16 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 0 + l⟩
bound_theorem omu_done : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready sv) 6#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 6#u8 m w) (fun _ => True) ⟨2 ^ 16 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 0 + l⟩
bound_theorem omu_dead : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Dead) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Dead) o m w) (fun _ => True) ⟨2 ^ 16 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 0 + l⟩
bound_theorem omu_check : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready sv) 3#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 3#u8 m w) (fun _ => True) ⟨2 ^ 29 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 7, 2 ^ 23⟩
bound_theorem omu_tag : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → B (omu.step cf cx (.Ready sv) 4#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 4#u8 m w) (fun _ => True) ⟨2 ^ 29 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 7, 2 ^ 23⟩
bound_theorem omu_pair : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → sv.tag.val.length ≤ 65534 → B (omu.step cf cx (.Ready sv) 5#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 5#u8 m w) (fun _ => True) ⟨2 ^ 29 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 7, 2 ^ 23⟩
bound_theorem omu_judge : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (info input : alloc.vec.Vec U8) out last o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → info.val.length ≤ 65534 → input.val.length ≤ 65534 → B (omu.step cf cx (.Judging sv info input out last) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Judging sv info input out last) o m w) (fun _ => True) ⟨2 ^ 18 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 2 ^ 18⟩
bound_theorem omu_symbol : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) msg sl (pts : alloc.vec.Vec (alloc.vec.Vec U8)) (ans : alloc.vec.Vec U8) (j : Usize) o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → ans.val.length ≤ num(1024 * fpBytes) → All (fun v => v.val.length ≤ num(fpBytes)) pts.val → 40 ≤ pts.val.length → j.val ≤ 39 → B (omu.step cf cx (.Asking sv msg sl pts ans j) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Asking sv msg sl pts ans j) o m w) (fun _ => True) ⟨2 ^ 23 + 128 * l, 2 ^ 30 + 16 * l, 0, 0⟩
bound_theorem omu_reply : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) msg sl (pts : alloc.vec.Vec (alloc.vec.Vec U8)) (ans : alloc.vec.Vec U8) (j : Usize) o (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → ans.val.length ≤ num(1024 * fpBytes) → All (fun v => v.val.length ≤ num(fpBytes)) pts.val → B (omu.step cf cx (.Asking sv msg sl pts ans j) o m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Asking sv msg sl pts ans j) o m w) (fun _ => True) ⟨2 ^ 32 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 0, 2 ^ 18⟩
bound_theorem omu_request : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (cf : omu.Conf) cx (sv : omu.Server) (m : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ l) m.val → load_short.post d hb (.Ok sv.s.key) → All (fun v => slots.post d hb v) (vals sv.s.seen) → B (omu.step cf cx (.Ready sv) 2#u8 m w) (Of.sylvanite_reduce.omu.step.tr d cf cx (.Ready sv) 2#u8 m w) (fun _ => True) ⟨2 ^ 35 + 128 * l, 2 ^ 30 + 16 * l, 2 ^ 19, 2 ^ 25⟩
end Sylvanite.Leak.Bounds.V192T
