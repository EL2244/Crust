import Refine.Gyre.Statement.Bound
/-! # The link seed of the code is that of the game -/
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre
theorem linkSeedIs : LinkSeedIs := by
  intro X p κ g ids t fresh j me u v hx ht hme hv
  unfold gyre.task.Identity.link_seed
  refine spec_bind (hx.digest _ _) fun a ha => ?_
  have ten : gyre.message.OF_IDENTITY.val = 10 := by unfold gyre.message.OF_IDENTITY; rfl
  rw [ten] at ha
  have len : (bytes me.coins.val ++ bytes a.val ++ bytes u.val ++ bytes v.val).length < 2 ^ 64 := by
    simp [bytes]
  refine spec_mono (ht me.coins a u v len) fun r hr => ?_
  rw [hr]
  unfold Party.Linked.seedOf
  simp only [← hme, ← hv]
  have e : (identity me []).coins ++ (Party.oracles κ g).digest 10 (identity me []).vk ++ bytes u.val ++ bytes v.val =
      bytes me.coins.val ++ bytes a.val ++ bytes u.val ++ bytes v.val := by
    rw [ha, show me.public.deref.val = me.public.val by simp [alloc.vec.Vec.deref]]; rfl
  simp only [e, dif_pos len]
end Refine.Gyre
