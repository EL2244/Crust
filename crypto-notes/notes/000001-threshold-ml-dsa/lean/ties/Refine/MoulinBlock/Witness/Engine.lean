import Refine.MoulinBlock.Proof.BoxesMet
import Refine.MoulinUnaided.Witness.Engine
import Refine.MoulinUnaided.Proof.Hand
/-! # The premises on the engine of a block can be met -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open Refine.MoulinUnaided.Engine (strings reply)

theorem able [moulin_unaided.Ext] : Able := fun w m seed pos few long => by
  obtain ⟨a, rfl⟩ := exists_bytes (N := 64#usize) seed long
  have := usize_big
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (strings _ rfl).1
  obtain ⟨t, e, -⟩ := spec_imp_exists (Prog.tables_new (c := c₀) w)
  obtain ⟨-, hL, A⟩ := Prog.built w e
  obtain ⟨n, hn⟩ : ∃ n : Usize, n.val = m := ⟨.ofNatCore m (by scalar_tac), by simp⟩
  obtain ⟨v, hv⟩ : ∃ v : alloc.vec.Vec U8, nats v.val = List.range' 1 m :=
    ⟨.from ((List.range' 1 m).map fun i => ⟨BitVec.ofNat _ i⟩) (by simp; omega), by
      simp only [nats, alloc.vec.Vec.from_val, List.map_map]
      exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (by rw [List.mem_range'_1] at hi; show i < 256; omega)).trans (List.map_id _)⟩
  have mem (i : U8) (hi : i ∈ v.val) : 1 ≤ i.val ∧ i.val ≤ 128 := by
    have : i.val ∈ nats v.val := List.mem_map_of_mem hi
    rw [hv, List.mem_range'_1] at this; omega
  have len : v.val.length = m := by simpa [nats] using congrArg List.length hv
  let σ : Seat := ⟨List.range' 1 m, 0, some (bytes a.val)⟩
  let s : engine.Setting := ⟨some a, t.placement.layout, v, 0#usize⟩
  have at' : MoulinUnaided.Met.At t.placement.layout σ s := ⟨rfl, by simp [σ, s, hv]⟩
  obtain ⟨G, D, j, S⟩ := seats σ (List.isChain_iff_pairwise.2 (List.pairwise_lt_range' ..))
    (fun i hi => by rw [List.mem_range'_1] at hi; omega) (by simpa [σ] using pos)
  have here := in_place S hL A w at' (Engine.strOf calls (some (bytes a.val)))
  let B := latticeBox S hL A claims w
  obtain ⟨c₁, e₁, h₁⟩ := spec_imp_exists ((strings _ rfl).2 c₀ h₀).2.1
  have none' : c₁.keys.val = [] := by
    rw [← Result.ok_injective e₁]; rfl
  obtain ⟨u, eu, hu⟩ := spec_imp_exists here.laid.sizes.1
  obtain ⟨c, -, hc, holds⟩ := spec_imp_exists (((strings _ rfl).2 c₁ h₁).2.2 (some a) v.deref t.placement.layout u (by simpa using mem) eu
    (hu ▸ here.laid.caps.1) (by simp [none', len]; omega))
  have crs : c.holds (some a) v.deref t.placement.layout ⦃ b => b = true → Engine.CrsIs _ _ c ⦄ := Engine.strings _ rfl c hc G _ _ here rfl
  have stock := holds_spec' w c (some a) v.deref t.placement.layout ⟨0, 0, [], _, [], []⟩ rfl
  rw [holds] at crs stock
  have S' (x) : Sits (scene D x) j σ := ⟨S.layout, S.signers, S.place⟩
  refine ⟨c₀, t, e, G, signer D j s, scene D (Engine.strOf calls (some (bytes a.val))), c, at'.1, S' _, here, hc,
    by
      have := ((spec_ok _).1 stock).1 rfl
      rwa [show List.map (·.val) v.deref.val = List.range' 1 m by simpa [nats] using hv] at this, (spec_ok true).1 crs rfl, fun e => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, Wire.stepOf z = e := by
    cases e; exacts [⟨.Upload, rfl⟩, ⟨.JointKey, rfl⟩, ⟨.Multiply, rfl⟩, ⟨.Commit, rfl⟩, ⟨.Respond, rfl⟩]
  have hp' : PartiesAre ⟨.Batch, v, 0#usize⟩ ⟨false, List.range' 1 m, 0⟩ :=
    ⟨by simp [partiesOf, hv], by simp [Parties.Fine]; omega⟩
  obtain ⟨x, -, hx⟩ := spec_imp_exists (B.fields z n _ (by simp [σ, hn]) (by simp [hn]) hp'.fine)
  obtain ⟨L, l, h⟩ := reply w hp' hx
  exact ⟨L, 0#usize, l, came S (by simpa [σ, hn] using h)⟩
end Refine.MoulinBlock.Met
