import Sylvanite.Spec.ParShape
import Sylvanite.Proof.Leak.Bounds.P192T.Round
/-! The steps of code/reduce/src/guess.rs. -/
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.P192T
bound_inline transcript.grind_range
bound_open sylvanite_reduce.guess.ready sylvanite_reduce.guess.on_key sylvanite_reduce.guess.on_call sylvanite_reduce.guess.answer sylvanite_reduce.guess.tested sylvanite_reduce.guess.own sylvanite_reduce.guess.loaded sylvanite_reduce.guess.evaluated sylvanite_reduce.guess.test sylvanite_reduce.layer.down
bound_theorem kept : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (k sk pk ek : alloc.vec.Vec U8), k.val.length ≤ 16 → sk.val.length ≤ 1048576 →
  pk.val.length ≤ 1048576 → ek.val.length ≤ 1048576 →
  B (trie.set .Empty k (⟨sk, pk, ek⟩ : guess.Kept)) (Of.sylvanite_reduce.trie.set.tr .Empty k (⟨sk, pk, ek⟩ : guess.Kept)) _ _
bound_theorem guess_ready2 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 2#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 2#u8 msg)
    (fun _ => True) ⟨2 ^ 27 + 2 ^ 11 * l, 2 ^ 25 + 2 * l, 0, 0⟩
bound_theorem guess_ready3 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 3#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 3#u8 msg)
    (fun _ => True) ⟨2 ^ 21 + 2 ^ 11 * l, 2 ^ 25 + l, 0, 0⟩
bound_theorem guess_ready4 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 4#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 4#u8 msg)
    (fun _ => True) ⟨2 ^ 21 + 2 ^ 11 * l, 2 ^ 25 + l, 0, 0⟩
bound_theorem guess_ready5 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 5#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 5#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready7 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 7#u8 msg)
    (fun _ => True) ⟨2 ^ 29 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 7, 2 ^ 23 + 2 ^ 11 * l⟩
bound_theorem guess_ready0 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 0#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 0#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready1 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 1#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 1#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready6 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 6#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 6#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready8 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 8#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 8#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready9 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 9#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 9#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_ready10 : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ l) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 10#u8 msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ 10#u8 msg)
    (fun _ => True) ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩
bound_theorem guess_any : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) op col (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls
    (msg : alloc.vec.Vec (alloc.vec.Vec U8)), kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → msg.val.length ≤ 5 → All (fun v => v.val.length ≤ 1073741824) msg.val →
  B (guess.ready (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ op msg) (Of.sylvanite_reduce.guess.ready.tr d (num(id_P192T)#u8) col ⟨c, t, n, ks, ls⟩ op msg)
    _ _
bound_theorem guess_seeded : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) (c : alloc.vec.Vec (alloc.vec.Vec U8)) t n ks ls w,
  kept.post d hb ks → c.val.length ≤ 5 →
  All (fun v => v.val.length ≤ 16777216) c.val → B (guess.seeded (num(id_P192T)#u8) ⟨c, t, n, ks, ls⟩ w) (Of.sylvanite_reduce.guess.seeded.tr d (num(id_P192T)#u8) ⟨c, t, n, ks, ls⟩ w)
    _ ⟨2 ^ 50, 2 ^ 25, 2 ^ 41, 2 ^ 47⟩
end Sylvanite.Leak.Bounds.P192T
