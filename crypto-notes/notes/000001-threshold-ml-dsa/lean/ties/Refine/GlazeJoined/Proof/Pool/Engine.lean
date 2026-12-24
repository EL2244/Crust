import Refine.GlazeJoined.Proof.Gates.Box
import Refine.GlazeJoined.Proof.Gates.Expand
import Refine.GlazeJoined.Proof.Pool.Request
/-! # The lattice engine under a pool -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Seat calls holds_spec')
open Refine.MoulinUnaided.Met (Claims)
open Refine.JoinedGates.Boxes

theorem seats' : Seats := JoinedGates.Boxes.seats
variable [X : glaze_joined.Ext]
theorem boxed' : Boxed := fun wide q pl e built G D j σ S => by
  obtain ⟨ok', hp, n, hn, new⟩ := placed wide e
  have C : Claims := ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.pads, Engine.strings⟩
  have m := JoinedGates.Prog.meet wide _ _ _ q.far pl new ok'.2.2.2.2.2.2.2.2.1.2.2.1 built.2.2.1
  rw [hn] at m
  replace m := m _ _ _ _ _ σ Met.read (latticeBox hp.fits S hp.layout C wide) fun p seen _ w => weighs_as hp.fits S w
  refine ⟨latticeBox hp.fits S hp.layout C wide, fun c' ex sv s h => ?_, m⟩
  have one := ((C.strings calls rfl).2 c' ex).1 G _ _ (in_place hp.fits S hp.layout wide h _) (congrArg (Engine.strOf calls) (congrArg Seat.crs h.2))
  obtain ⟨y, y1, y2⟩ := Runs.same one (holds_spec' wide c' s.seed s.parties.deref s.layout ⟨0, 0, [], σ.signers, [], []⟩ (by
    rw [deref_val]; exact (congrArg Seat.signers h.2).symm))
  exact y1 (y2.2 (by rw [h.1, ← show σ.crs = s.seed.map (bytes ·.val) from congrArg Seat.crs h.2]; exact sv))
theorem expands' : Expands := fun w q pl c e ex room => by
  obtain ⟨ok', hp, -⟩ := placed w e
  have inside' := ok'.2.2.2.2.2.2.2.1
  unfold pool.Request.expand
  simp only [e, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, pool.Plan.layout, place.Placement.impl.layout]
  refine spec_bind (seed_spec w q) fun s hs => spec_bind (task_spec w ok' pl) fun t ⟨_, _, ht⟩ => ?_
  have mem {i} (hi : i ∈ t.signers.val) : i.val ∈ (askOf q).indices := ht ▸ List.mem_map_of_mem hi
  have inside (i) (hi : i ∈ t.signers.val) : 1 ≤ i.val ∧ i.val ≤ 128 := by
    obtain ⟨j, hj, ej⟩ := List.mem_map.1 (mem hi)
    have := (inside' j hj).1; omega
  have len : t.signers.val.length ≤ 128 := by
    have sub : (askOf q).set.toFinset ⊆ Finset.range 128 := fun i hi => Finset.mem_range.2 (inside' i (List.mem_toFinset.1 hi)).1
    have := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.1 ok'.2.2.2.2.2.2.1).nodup, Finset.card_range] at this
    have e := congrArg List.length ht
    rw [nats, List.length_map, Ask.indices, List.length_map] at e
    omega
  refine spec_bind (expand_grows w ex (some s) (l := t.signers.deref) (by simpa using inside) (by simpa using len)
    (hp.layout.cts_eq ▸ hp.layout.small.1) room) fun d ⟨d1, d2, d3, d4, d5, d6⟩ => spec.ret ⟨rfl, d1, ⟨d2, fun i hi => ?_⟩,
      fun L s S ⟨a, b⟩ => ⟨a.trans d3, fun i hi => let ⟨k, hk, x⟩ := b i hi; ⟨k, d4.subset hk, x⟩⟩, d5⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ht ▸ hi)
  obtain ⟨k, hk, a, b⟩ := d6 x (by simpa using hx)
  exact ⟨k, hk, by rw [a, ← hs]; rfl, b⟩
end Refine.GlazeJoined.Pooled
