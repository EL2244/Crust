import Refine.GlazeLasting.Proof.Setup.Boxed
import Refine.GlazeLasting.Proof.Setup.Request
import Refine.GlazeJoined.Proof.Gates.Expand
/-! # The lattice engine under a set-up -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Seat calls holds_spec')
open Refine.MoulinUnaided.Met (Claims)
open Boxes
variable [X : Ext]

theorem expands : Expands := fun w q a L c hq e ex room => by
  have hL := (layout_is hq.1 e).1; have few := hq.1.2.2.2.2.2.2
  unfold setup.Request.expand
  refine spec_bind (seed_spec hq) fun s hs => spec_bind (task_spec hq) fun t ⟨_, _, ht⟩ => ?_
  simp only [e, bind_tc_ok]
  have mem {i} (hi : i ∈ t.signers.val) : i.val ∈ a.indices := ht ▸ List.mem_map_of_mem hi
  have inside (i) (hi : i ∈ t.signers.val) : 1 ≤ i.val ∧ i.val ≤ 128 := by have := List.mem_range'_1.1 (mem hi); omega
  have len : t.signers.val.length ≤ 128 := by
    have e := congrArg List.length ht
    rw [nats, List.length_map, Ask.indices, List.length_range'] at e
    omega
  refine spec_mono (JoinedGates.Boxes.expand_grows w ex (some s) (l := t.signers.deref) (by simpa using inside) (by simpa using len)
    (hL.cts_eq ▸ hL.small.1) room) fun d ⟨d1, d2, d3, d4, d5, d6⟩ => ⟨d1, ⟨d2, fun i hi => ?_⟩,
      fun L s S ⟨a, b⟩ => ⟨a.trans d3, fun i hi => let ⟨k, hk, x⟩ := b i hi; ⟨k, d4.subset hk, x⟩⟩, d5⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ht ▸ hi)
  obtain ⟨k, hk, a, b⟩ := d6 x (by simpa using hx)
  exact ⟨k, hk, by rw [a, ← hs]; rfl, b⟩
omit X in
theorem Engine.claim : Engine.Claim := ⟨seats, boxed, expands⟩
end Refine.GlazeLasting.Setup
