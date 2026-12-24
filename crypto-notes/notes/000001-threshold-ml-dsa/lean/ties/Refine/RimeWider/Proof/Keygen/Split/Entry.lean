import Refine.RimeWider.Proof.Keygen.Lengths
/-! # Draws and entries -/
noncomputable section
namespace Refine.RimeWider.Lengths
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem draw_of (x : keygen.KeyGen) {u : Run} (h : bytes x.run.val = u.run) (title : Slice U8) (t : String)
    (ht : bytes title.val = Rime.ascii t) (k : U64) :
    keygen.KeyGen.draw x title k 32#usize ⦃ v => v.val.length = 32 ∧ bytes v.val = u.draw φ t k.val ⦄ := by
  unfold keygen.KeyGen.draw
  refine spec_mono (hX.draw x.run title k 32#usize (by simp)) fun v hv => ?_
  have e : bytes v.val = u.draw φ t k.val := by rw [hv, h, ht]; rfl
  exact ⟨by rw [← bytes_length, e, Run.draw, H_length], e⟩
omit [rime_wider.Ext] hX in
theorem over_spec {x : keygen.KeyGen} {w : Run} (h : Core φ x w w.round) (r : U8) (hr : r.val = w.round)
    (hv : bytes x.view.val = w.view φ (w.round - 1)) : keygen.KeyGen.over x r ⦃ a => bytes a.val = w.under φ ⦄ := by
  unfold keygen.KeyGen.over Run.under
  by_cases c : w.round = 8
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [hr, c]; rfl)), if_pos c]
    exact (spec_ok _).2 (h.made c).2.1
  · rw [if_neg fun e => c (by rw [← hr, e]; rfl), if_neg c]
    exact (spec_ok _).2 hv
/-- The entry of the round that is due. -/
theorem entry_spec {x : keygen.KeyGen} {w : Run} (h : Core φ x w w.round) (r : U8) (hr : r.val = w.round ∧ x.round = r ∧ r.val ≤ 8)
    (hv : bytes x.view.val = w.view φ (w.round - 1)) (body : alloc.vec.Vec U8) (hb : body.val.length < 2 ^ 31) :
    keygen.KeyGen.entry x r body
      ⦃ y x' => Gives (fun m z => IsRun φ x' z.1 ∧ Same m z.2) y (w.entry φ (bytes body.val)) ⦄ := by
  have big := usize_big
  unfold keygen.KeyGen.entry Run.entry
  simp only [lift, wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (show keygen.KeyGen.over { x with body := body } r ⦃ _ ⦄ from over_spec h r hr.1 hv) fun a ea => ?_
  refine spec_bind (hX.entry _ _ _ _ _) fun msg em => ?_
  have em : bytes msg.val = w.d.signed φ (w.under φ) w.round w.i (bytes body.val) := by
    rw [em, h.setup.did, ea, hr.1, h.party.1, deref_val]; rfl
  refine spec_bind (hX.drawOn _ _ _) fun rnd er => ?_
  have er : bytes rnd.val = w.drawOn φ "sig" (w.d.signed φ (w.under φ) w.round w.i (bytes body.val)) := by
    rw [er, h.run, em]; rfl
  refine spec_bind (hX.sign _ _ _ _ (by simp)) fun o ⟨lo, eo⟩ => ?_
  rw [to_slice_val, to_slice_val, CONTEXT_val, h.id, em, er] at eo
  rw [← eo]
  cases o with
  | none => exact (spec_ok _).2 rfl
  | some sig =>
    have ls : sig.val.length = 4627 := lo sig rfl
    refine spec_bind (both_spec _ _ (by rw [deref_val, deref_val]; omega)) fun out eout => (spec_ok _).2 ⟨⟨?_, ?_, ?_, rfl⟩, ?_⟩
    · exact h.with x.round x.view body (bytes body.val)
    · exact ⟨by show x.round.val = w.round; rw [hr.2.1, hr.1], by show w.round ≤ 8; omega⟩
    · exact hv.trans (view_same (u := w) (u' := { w with mine := bytes body.val }) rfl rfl _).symm
    · show bytes out.val = _
      rw [eout, bytes_append, deref_val, deref_val]
end Refine.RimeWider.Lengths
