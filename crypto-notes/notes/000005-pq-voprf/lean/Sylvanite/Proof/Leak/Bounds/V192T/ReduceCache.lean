import Sylvanite.Proof.Leak.Bounds.V192T.Verify
import Sylvanite.Proof.Leak.Bound.HintsTrie
open sylvanite_core sylvanite_reduce Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace Sylvanite.Leak.Bounds.V192T
bound_inline transcript.grind_range
bound_open cache.step cache.advance cache.ready cache.on_eval cache.answered cache.again layer.down
bound_theorem cache_load : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx b,
  ctx.post d hb cx → B (cache.load cx b) (Of.sylvanite_reduce.cache.load.tr d cx b) _ _
bound_theorem cache_start : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx  (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → All (fun v => v.val.length ≤ 16777216) msg.val → B (cache.step cx .Fresh 0#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx .Fresh 0#u8 msg w) (fun _ => True) ⟨536870912, 16777216, 1048576, 83886080⟩
bound_theorem cache_eval : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (pk : alloc.vec.Vec U8) (seen : trie.Trie (alloc.vec.Vec U8)) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → cache_load.post d hb (some key) → pk.val.length ≤ 16777216 → All (fun v => v.val.length ≤ 16777216) (vals seen) → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx (.Ready ⟨key, pk, seen⟩) 5#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx (.Ready ⟨key, pk, seen⟩) 5#u8 msg w) (fun _ => True) ⟨199 * l + 1207959552, l + 16777216, 262144, l + 33554432⟩
bound_theorem cache_upkeep : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx key (pk : alloc.vec.Vec U8) (seen : trie.Trie (alloc.vec.Vec U8)) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → cache_load.post d hb (some key) → pk.val.length ≤ 16777216 → All (fun v => v.val.length ≤ 16777216) (vals seen) → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx (.Ready ⟨key, pk, seen⟩) 4#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx (.Ready ⟨key, pk, seen⟩) 4#u8 msg w) (fun _ => True) ⟨199 * l + 1207959552, l + 16777216, 262144, l + 33554432⟩
bound_theorem cache_check : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx h (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx (.Ready h) 7#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx (.Ready h) 7#u8 msg w) (fun _ => True) ⟨3 * l + 181, l + 512, 0, 0⟩
bound_theorem cache_echo : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx s (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx s 8#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx s 8#u8 msg w) (fun _ => True) ⟨3 * l + 181, l + 512, 0, 0⟩
bound_theorem cache_end : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx s (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx s 255#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx s 255#u8 msg w) (fun _ => True) ⟨3 * l + 181, l + 512, 0, 0⟩
bound_theorem cache_waiting : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx h (k : alloc.vec.Vec U8) (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx (.Waiting h k) 0#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx (.Waiting h k) 0#u8 msg w) (fun _ => True) ⟨3 * l + 501 * k.val.length + 181, l + 512, 0, 0⟩
bound_theorem cache_checking : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx h (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx (.Checking h) 0#u8 msg w) (Of.sylvanite_reduce.cache.step.tr d cx (.Checking h) 0#u8 msg w) (fun _ => True) ⟨3 * l + 181, l + 512, 0, 0⟩
bound_theorem cache_dead : ∀ [Wt] [H : Hasher] (d : HDict H) (hb : HB H d) cx op (msg : alloc.vec.Vec (alloc.vec.Vec U8)) w (l : ℕ),
  ctx.post d hb cx → msg.val.length ≤ 3 → All (fun v => v.val.length ≤ l) msg.val → B (cache.step cx .Dead op msg w) (Of.sylvanite_reduce.cache.step.tr d cx .Dead op msg w) (fun _ => True) ⟨3 * l + 181, l + 512, 0, 0⟩
end Sylvanite.Leak.Bounds.V192T
