-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Keys
import Refine.FlatRegistered.Proof.Same.Words
import Refine.Aggregate.Proof.Check.MathOpen
/-! # The name of a list of keys -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)
open Fips204 (real)
open Aggregate.Reader (wordsOf)
open Aggregate.Flat (Addr)
open Aggregate.Flat.Ring (Stream)
variable {T : Addr → Stream} {pks : List Bytes}

theorem hashes_spec (ks : Slice keys.Key) (hk : List.Forall₂ (KeyIs T) pks ks.val) (hl : pks.length ≤ 2 ^ 14) :
    keys.hashes ks ⦃ v => wds v.val = (pks.flatMap fun pk => wordsOf (real.h pk 64)) ∧ v.val.length ≤ 2 ^ 17 ⦄ := by
  have l := hk.length_eq
  have := Rust.usize_big
  unfold keys.hashes keys.hashes_loop
  refine Rust.range_loop _ ks.val.length (fun u (v : alloc.vec.Vec U64) =>
    wds v.val = ((pks.take u).flatMap fun pk => wordsOf (real.h pk 64)) ∧ v.val.length = 8 * u) _ _ _ (by simp) (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi' : i.val < pks.length := l ▸ hi
    have hx : KeyIs T pks[i.val] ks.val[i.val] := (List.forall₂_iff_get.1 hk).2 i hi' hi
    simp only [keys.hashes_loop.body, e, bind_tc_ok, lift]
    step as ⟨k, e1⟩
    have l64 : k.tr.to_slice.length = 64 := by simp
    step with put_words_spec v k.tr.to_slice (by rw [l64]; decide) (by rw [l64]; simp only [alloc.vec.Vec.length]; omega) as ⟨v1, hv1⟩
    rw [Rust.to_slice_val, e1, hx.1] at hv1
    refine ⟨_, rfl, by rw [hv1, h1, List.take_succ_eq_append_getElem hi', List.flatMap_append]; simp, ?_⟩
    have lw : (wordsOf (real.h pks[i.val] 64)).length = 8 := by
      rw [← hx.1, Math.Check.length_wordsOf]; simp
    rw [← wds_length, hv1, List.length_append, wds_length, h2, lw]; omega
  · rintro it v e ⟨h1, h2⟩
    simp only [keys.hashes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← l, List.take_length] at h1, by omega⟩

theorem name_spec [X : Ext] (ws : Slice U64) (hl : ws.val.length ≤ 2 ^ 20) : oracle.plain.list_name ws ⦃ d =>
    Hashes (begun "aggregate/flat-name" 0 ++ le 8 (wds ws.val).length ++ bytesOf (wds ws.val)) d ⦄ := by
  unfold oracle.plain.list_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (call_spec _ "aggregate/flat-name" (by unfold Spells oracle.plain.NAME; decide) _ _ ws hl) fun d hd => ?_
  rw [fn_noKey, cast64] at hd
  simpa using hd

end Refine.FlatRegistered.Code
