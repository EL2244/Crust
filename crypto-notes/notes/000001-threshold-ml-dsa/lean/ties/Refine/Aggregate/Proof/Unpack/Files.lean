import Refine.Aggregate.Proof.Unpack.Join
import Refine.Aggregate.Statement.Packed.Dumped
/-! # From the twelve tests to the pins of the crate -/

namespace Refine.Aggregate.Unpack

open Packed Aggregate.Kernel aggregate_verify.pins.two_layer

theorem pin_rows : ∀ p ∈ TWO_LAYER.val, p.pin.files.val < 12 ∧ ∃ x ∈ pinned.zipIdx, x.1.1 = p.class.val ∧ x.2 = p.pin.files.val := by
  unfold TWO_LAYER
  decide +kernel

theorem dumped_of {d : Dump}
    (h : ∀ x ∈ pinned.zipIdx, packedTest x.1.1 (d.list (500 + x.2)) (d.list (600 + x.2)) (d.listOf x.1.1) = true) : Dumped d :=
  ⟨h, fun files rows _ p hp => by
    obtain ⟨lt, x, hx, e₁, e₂⟩ := pin_rows p hp
    show packedTest _ (u8s (files p.pin.files).1.val) (u8s (files p.pin.files).2.1.val) _ = true
    rw [(rows _ lt).1, (rows _ lt).2, ← e₁, ← e₂]
    exact h x hx⟩

/-- The claim fails on the empty dump. -/
theorem empty_fails : ¬ Dumped ⟨fun _ => [], fun _ => []⟩ := fun h =>
  Bool.noConfusion (h.1 _ List.mem_cons_self)

end Refine.Aggregate.Unpack
