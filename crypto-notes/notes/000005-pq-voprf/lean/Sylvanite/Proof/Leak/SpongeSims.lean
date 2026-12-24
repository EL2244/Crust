import Sylvanite.Spec.Traced.AnyPerm
import Sylvanite.Proof.Leak.Shake
import Sylvanite.Proof.Impl.HashView
/-! src/sponge.rs shows lengths and the position in the block, whatever permutation it calls. -/
open sylvanite_core Aeneas.Std
namespace Sylvanite.Leak.SpongeSims
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

sim_theorem absorb : ∀ p : Perms, Simulates (X := sponge.Shake256 × Slice U8)
  (fun (h, x) => (h.n, lenS x))
  (fun (h, x) => @sponge.Shake256.absorb p.left h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256.absorb.tr p.left p.d h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256.absorb.sim p.right p.d' p.sd h x)

sim_theorem absorb_word : ∀ p : Perms, Simulates (X := sponge.Shake256 × U64)
  (fun (h, x) => h.n)
  (fun (h, x) => @sponge.Shake256.absorb_word p.left h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256.absorb_word.tr p.left p.d h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256.absorb_word.sim p.right p.d' p.sd h x)

sim_theorem finish : ∀ p : Perms, Simulates (X := sponge.Shake256)
  (fun h => h.n)
  (fun h => @sponge.Shake256.finish p.left h)
  (fun h => @Of.sylvanite_core.sponge.Shake256.finish.tr p.left p.d h)
  (fun h => @Of.sylvanite_core.sponge.Shake256.finish.sim p.right p.d' p.sd h)

sim_theorem block : ∀ p : Perms, Simulates (X := sponge.Shake256)
  (fun h => h.n)
  (fun h => @sponge.Shake256.block p.left h)
  (fun h => @Of.sylvanite_core.sponge.Shake256.block.tr p.left p.d h)
  (fun h => @Of.sylvanite_core.sponge.Shake256.block.sim p.right p.d' p.sd h)

sim_theorem squeeze : ∀ p : Perms, Simulates (X := sponge.Shake256Reader × Slice U8)
  (fun (h, x) => (h.n, lenS x))
  (fun (h, x) => @sponge.Shake256Reader.squeeze p.left h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256Reader.squeeze.tr p.left p.d h x)
  (fun (h, x) => @Of.sylvanite_core.sponge.Shake256Reader.squeeze.sim p.right p.d' p.sd h x)

sim_theorem hash_block : ∀ p : Perms, Simulates (X := U64 × Slice U64 × Slice U64)
  (fun (t, a, b) => (lenS a, lenS b))
  (fun (t, a, b) => @sponge.hash_block p.left t a b)
  (fun (t, a, b) => @Of.sylvanite_core.sponge.hash_block.tr p.left p.d t a b)
  (fun (t, a, b) => @Of.sylvanite_core.sponge.hash_block.sim p.right p.d' p.sd t a b)

sim_theorem hash4 : ∀ p : Perms, Simulates (X := Array U64 4#usize × Slice (Array U64 4#usize))
  (fun (t, m) => lenS m)
  (fun (t, m) => @sponge.hash4 p.left t m)
  (fun (t, m) => @Of.sylvanite_core.sponge.hash4.tr p.left p.d t m)
  (fun (t, m) => @Of.sylvanite_core.sponge.hash4.sim p.right p.d' p.sd t m)

sim_theorem block4 : ∀ p : Perms, Simulates (X := U64 × Array U64 num(digestWords)#usize × Array U64 4#usize × Array U64 4#usize)
  (fun (t, s, a, b) => ())
  (fun (t, s, a, b) => @sponge.block4 p.left t s a b)
  (fun (t, s, a, b) => @Of.sylvanite_core.sponge.block4.tr p.left p.d t s a b)
  (fun (t, s, a, b) => @Of.sylvanite_core.sponge.block4.sim p.right p.d' p.sd t s a b)

end Sylvanite.Leak.SpongeSims
