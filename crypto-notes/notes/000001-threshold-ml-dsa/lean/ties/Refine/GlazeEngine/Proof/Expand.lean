import Refine.GlazeEngine.Statement.Met
import Refine.GlazeEngine.Proof.Request
import Refine.MoulinUnaided.Proof.Engine.Crs
/-! # expand keeps what the reference string held -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire hiding Request
variable [X : glaze_engine.Ext] {c : crs.Crs}

theorem cts_grow (h : Expanded calls c) {L} (few : L.ciphertexts.val ≤ 656) :
    c.expand_ciphertexts L ⦃ d => Expanded calls d ∧ d.keys = c.keys ∧ L.ciphertexts.val ≤ d.a.val.length ∧ c.a.val.length ≤ d.a.val.length ⦄ := by
  obtain ⟨d, e, h1, h2, h3⟩ := spec_imp_exists (expand_cts_spec rfl h (L := L) rfl few)
  refine e ▸ (spec_ok _).2 ⟨h1, h2, h3, ?_⟩
  by_cases z : c.a.val.length ≤ L.ciphertexts.val
  · omega
  have still : c.expand_ciphertexts L ⦃ d => d.a = c.a ⦄ := by
    unfold crs.Crs.expand_ciphertexts crs.Crs.expand_ciphertexts_loop layout.Layout.impl.ciphertexts
    rw [bind_tc_ok]
    refine spec_bind (span_loop stepsSize _ (fun _ v => v = c.a) (· = c.a) _ _ _ rfl ?_ ?_) fun v hv => spec.ret hv
    · intro k it it' v lo hk
      simp at lo hk; omega
    · intro it it' v e hv
      simp only [crs.Crs.expand_ciphertexts_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨v, rfl, hv⟩
  rw [e, spec_ok] at still
  rw [still]
theorem expand_grows (w : Wide) (h : Expanded calls c) (seed) {l : Slice U8} {L} (hl : ∀ i ∈ l.val, 1 ≤ i.val ∧ i.val ≤ 128) (len : l.val.length ≤ 128)
    (few : L.ciphertexts.val ≤ 656) (room : c.keys.val.length < 2 ^ 63) : c.expand_for seed l L ⦃ d => Expanded calls d ∧
      L.ciphertexts.val ≤ d.a.val.length ∧ c.a.val.length ≤ d.a.val.length ∧ c.keys.val <+: d.keys.val ∧
      d.keys.val.length ≤ c.keys.val.length + 128 ∧ ∀ x ∈ l.val, HasKey d seed x.val ⦄ := by
  unfold Wide at w
  unfold crs.Crs.expand_for crs.Crs.expand_for_loop
  refine spec_bind (cts_grow h few) fun d ⟨hd, ek, many, more⟩ => ?_
  refine index_loop _ (fun i (e : crs.Crs) => Expanded calls e ∧ e.a = d.a ∧ c.keys.val <+: e.keys.val ∧ e.keys.val.length ≤ c.keys.val.length + i ∧
    ∀ x ∈ l.val.take i, HasKey e seed x.val) _ _ _ _ (by simp) ⟨hd, rfl, ek ▸ List.prefix_rfl, by simp [ek], by simp⟩ ?_ ?_
  · rintro i it it' e hi e' ⟨h1, h2, h0, h3, h4⟩
    replace hi : i.val < l.val.length := by simpa using hi
    simp only [crs.Crs.expand_for_loop.body, e', bind_tc_ok, Std.lift]
    step as ⟨x, ex⟩
    have cast : (UScalar.cast .U16 x).val = x.val := by scalar_tac
    refine spec_bind (expand_keys_spec rfl h1 _ (cast ▸ hl x (ex ▸ List.getElem_mem hi)) (by omega)) fun f ⟨f1, f2, f3, f4, f5⟩ =>
      spec.ret ⟨f, rfl, f1, f2.trans h2, h0.trans f3, by omega, fun y hy => ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← ex] at hy
    rcases List.mem_append.1 hy with z | z
    · obtain ⟨k, hk, a⟩ := h4 y z
      exact ⟨k, f3.subset hk, a⟩
    · rw [List.mem_singleton.1 z, ← cast]; exact f5
  · rintro it it' e e' ⟨h1, h2, h0, h3, h4⟩
    simp only [crs.Crs.expand_for_loop.body, e', bind_tc_ok]
    exact spec.ret ⟨e, rfl, h1, h2 ▸ many, h2 ▸ more, h0, by simp at h3; omega, by simpa using h4⟩
theorem expands : Expands := fun w q pl c e ex room => by
  obtain ⟨ok', -, hp⟩ := placed w e
  unfold pool.Request.expand
  simp only [e, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, place.Placement.impl.layout]
  refine spec_bind (seed_spec w q) fun s hs => spec_bind (task_spec w ok') fun t ⟨_, _, ht⟩ => ?_
  have mem {i} (hi : i ∈ t.signers.val) : i.val ∈ (askOf q).indices := ht ▸ List.mem_map_of_mem hi
  have inside (i) (hi : i ∈ t.signers.val) : 1 ≤ i.val ∧ i.val ≤ 128 := by
    obtain ⟨j, hj, ej⟩ := List.mem_map.1 (mem hi)
    have := (ok'.2.2.2.1 j hj).1; omega
  have len : t.signers.val.length ≤ 128 := by
    have sub : (askOf q).set.toFinset ⊆ Finset.range 128 := fun i hi => Finset.mem_range.2 (ok'.2.2.2.1 i (List.mem_toFinset.1 hi)).1
    have := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.1 ok'.2.2.1).nodup, Finset.card_range] at this
    have e := congrArg List.length ht
    rw [nats, List.length_map, Ask.indices, List.length_map] at e
    omega
  refine spec_bind (expand_grows w ex (some s) (l := t.signers.deref) (by simpa using inside) (by simpa using len)
    (hp.layout.cts_eq ▸ hp.layout.small.1) room) fun d ⟨d1, d2, d3, d4, d5, d6⟩ => spec.ret ⟨rfl, d1, ⟨d2, fun i hi => ?_⟩,
      fun L s S ⟨a, b⟩ => ⟨a.trans d3, fun i hi => let ⟨k, hk, x⟩ := b i hi; ⟨k, d4.subset hk, x⟩⟩, d5⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ht ▸ hi)
  obtain ⟨k, hk, a, b⟩ := d6 x (by simpa using hx)
  exact ⟨k, hk, by rw [a, ← hs]; rfl, b⟩
end Refine.GlazeEngine
