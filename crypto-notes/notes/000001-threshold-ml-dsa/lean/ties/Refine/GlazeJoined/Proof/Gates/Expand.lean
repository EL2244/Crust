import Refine.GlazeJoined.Statement.PoolCalls
import Refine.MoulinUnaided.Proof.Driver
import Refine.MoulinUnaided.Proof.Engine.Crs
/-! # The growth of the reference string -/
noncomputable section
namespace Refine.JoinedGates.Boxes
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire hiding Request Fits
variable [X : glaze_joined.Ext] {c : crs.Crs}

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
end Refine.JoinedGates.Boxes
