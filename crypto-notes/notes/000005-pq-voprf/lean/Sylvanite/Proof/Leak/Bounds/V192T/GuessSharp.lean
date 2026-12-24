import Sylvanite.Spec.ParShape
import Sylvanite.Proof.Leak.Bounds.V192T.Guess
import Sylvanite.Spec.ParSteps
/-! A test in guess.rs on strings of at most 2^k bytes, and a corruption. -/
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open sylvanite_reduce.guess.ready sylvanite_reduce.guess.on_key sylvanite_reduce.guess.on_call sylvanite_reduce.guess.answer sylvanite_reduce.guess.tested sylvanite_reduce.layer.down
bound_theorem quick7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 128) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 7, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 7⟩
bound_theorem quick8 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 256) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 8, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 8⟩
bound_theorem quick9 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 512) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 9, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 9⟩
bound_theorem quick10 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 1024) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 10, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 10⟩
bound_theorem quick11 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 2048) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 11, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 11⟩
bound_theorem quick12 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 4096) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 12, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 12⟩
bound_theorem quick13 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 8192) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 13, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 13⟩
bound_theorem quick14 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 16384) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 14, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 14⟩
bound_theorem quick15 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 32768) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 15, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 15⟩
bound_theorem quick16 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 65536) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickT) + 270 * 2 ^ 16, 0 + 262144, 67, num(bytesQuick + bytesTags) + 69 * 2 ^ 16⟩
bound_theorem quick_long : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨num(stepsQuickLongT) + 203 * l, l + 262144, 67, num(bytesQuick + bytesTags + 67 * 65534) + 2 * l⟩
bound_theorem quick_reply : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 1073741824) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    _ _
bound_theorem quick_corrupt : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 16) msg.val →
  B (guess.ready (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 3#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_V192T)#u8) col ⟨c, t, n, ks, ls⟩ 3#u8 msg)
    _ ⟨1052000, 1048576, 0, 0⟩
end Sylvanite.Leak.Bounds.V192T
