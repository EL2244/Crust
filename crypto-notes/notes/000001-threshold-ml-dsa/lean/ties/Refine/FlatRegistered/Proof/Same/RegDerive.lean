-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Hashes
import Refine.FlatRegistered.Proof.Same.RegDigests
import Refine.FlatRegistered.Proof.Same.RegColumns
import Refine.FlatRegistered.Proof.Same.RegLabels
import Refine.FlatRegistered.Proof.Same.RegIndices
/-! # Registration -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Flat203 (TreeBy)
open Refine.Flat203.Reg (leaf_eq columnOf_lt registers_of)
open Refine.FlatRegistered.Listed (suite tag frames IsTable Derives DerivesBytes)
open Common (Bytes)
open Fips204 (real)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Aggregate.Flat3 (Val cv)
open Aggregate.Reader (wordsOf)

variable {T : Addr → Stream} {pks : List Bytes}

theorem forall_get {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {i : ℕ}
    (hi : i < b.length) : ∃ h' : i < a.length, R a[i] b[i] :=
  ⟨h.length_eq ▸ hi, List.forall₂_iff_get.1 h |>.2 i _ hi⟩
theorem forall_push {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} {i : ℕ} (hi : i < a.length)
    (h : List.Forall₂ R (a.take i) b) {y : β} (hy : R a[i] y) : List.Forall₂ R (a.take (i + 1)) (b ++ [y]) := by
  rw [List.take_succ_eq_append_getElem hi]
  exact List.rel_append h (.cons hy .nil)

theorem derive_addresses_spec (ks : Slice keys.Key) (hk : List.Forall₂ (KeyIs T) pks ks.val) :
    registered.derive.addresses ks ⦃ v => List.Forall₂ (fun pk (a : U64) => le 8 a.val = List.ofFn (addr pk)) pks v.val ⦄ := by
  have l := hk.length_eq
  have := ks.property
  unfold registered.derive.addresses registered.derive.addresses_loop
  refine Rust.range_loop _ ks.val.length (fun u (v : alloc.vec.Vec U64) =>
    List.Forall₂ (fun pk (a : U64) => le 8 a.val = List.ofFn (addr pk)) (pks.take u) v.val) _ _ _ (by simp) (by simp) .nil ?_ ?_
  · intro i it it' v hi e h
    have lv := h.length_eq
    rw [List.length_take] at lv
    obtain ⟨hi', hx⟩ := forall_get hk hi
    simp only [registered.derive.addresses_loop.body, e, bind_tc_ok, keys.Key.address]
    step as ⟨k, e1⟩
    step with address_spec k.tr _ (e1 ▸ hx.1) as ⟨a, ha⟩
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, hv1 ▸ forall_push hi' h ha⟩
  · intro it v e h
    simp only [registered.derive.addresses_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← l, List.take_length] at h⟩

theorem derive_listed_spec (ks : Slice keys.Key) (hk : List.Forall₂ (KeyIs T) pks ks.val) :
    registered.derive.listed ks ⦃ v => List.Forall₂ (fun pk (x : registered.derive.Listed) =>
      bytes x.tr.val = real.h pk 64 ∧ x.absent = (pairsOf T (addr pk)).isNone) pks v.val ⦄ := by
  have l := hk.length_eq
  have := ks.property
  unfold registered.derive.listed registered.derive.listed_loop
  refine Rust.range_loop _ ks.val.length (fun u (v : alloc.vec.Vec registered.derive.Listed) => List.Forall₂
    (fun pk (x : registered.derive.Listed) => bytes x.tr.val = real.h pk 64 ∧ x.absent = (pairsOf T (addr pk)).isNone)
    (pks.take u) v.val) _ _ _ (by simp) (by simp) .nil ?_ ?_
  · intro i it it' v hi e h
    have lv := h.length_eq
    rw [List.length_take] at lv
    obtain ⟨hi', hx⟩ := forall_get hk hi
    simp only [registered.derive.listed_loop.body, e, bind_tc_ok]
    step as ⟨k, e1⟩
    step as ⟨k1, e2⟩
    rw [e2, hx.2.2.1, bind_tc_ok]
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv1]
    exact forall_push hi' h ⟨by rw [← hx.1, e1], by simp only [Registration.pairsOf]⟩
  · intro it v e h
    simp only [registered.derive.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← l, List.take_length] at h⟩

variable [X : Ext] {G : Aggregate.Registered.In suite → Val}

theorem streamed_of_frames (hU : frames.Frames X.sha512 (both G T)) : Streamed T := fun α w =>
  (show T α w = padded (T α) w.val by rw [padded, dif_pos w.2]).trans (hU (.inr α) w w.2)
/-- Calls on tree 0 carry the name. -/
theorem name_tree (hU : frames.Frames X.sha512 (both G T)) (k nm : Fin 8 → Word) :
    TreeBy (F := Aggregate.Registered.frame suite) X.sha512 listLabel nm (G ∘ Aggregate.Outer.twoKeys k nm) 0 := by
  have h8 : suite.hw ≤ 8 := Fact.out
  have word (c : Aggregate.Registered.In suite) (hc : (cells suite tag).width c = 8) (j : Fin suite.hw) :
      Aggregate.Flat3.dig (F := Aggregate.Registered.frame suite) (G c) j =
        wordAt (X.sha512 (slice ((cells suite tag).frame c 0))) j := by
    have hj : j.val < 8 := j.2.trans_le h8
    have := hU (.inl c) j (hj.trans_eq hc.symm)
    rw [Framing.read, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at this
    exact (dif_pos (show j.val < 216 by omega)).symm.trans this
  refine ⟨fun index row hr j => ?_, fun height index left right h0 j => ?_⟩
  · exact word (some (.inr nm), .leaf 0 index row) (if_pos hr) j
  · refine (word (some (.inr nm), .node ⟨0, height, index⟩ left right) (if_neg h0) j).trans ?_
    simp only [Refine.Flat203.treeBytes, List.length_append, List.length_ofFn, ← Nat.two_mul]
    rfl

theorem build_spec {R : Type} (rn : run.Runner R) (u : R) (hU : frames.Frames X.sha512 (both G T)) (ks : Slice keys.Key)
    (hk : List.Forall₂ (KeyIs T) pks ks.val) (hl : Listable pks) (n : Usize) (hn : n.val = (Registration.listOf pks).n) (h14 : n.val ≤ 14)
    (hr : pks.length ≤ 2 ^ n.val) : registered.derive.KeyTable.build rn ks n u ⦃ t => IsTable G T pks t ⦄ := by
  let _ := Aggregate.Registered.frame suite
  have e6 : registered.derive.KEPT.val = 6 := by simp [registered.derive.KEPT, registered.LOG_PLACES]
  have e23 : registered.DEPTH.val = 23 := by simp [registered.DEPTH]
  unfold registered.derive.KeyTable.build
  step with columns_new_spec _ u ks hk n h14 hr as ⟨cols, hc⟩
  step with hashes_spec ks hk hl.2.1 as ⟨v, hv, lv⟩
  step with list_name_cell hU _ (by rw [Slice.length, Rust.deref_val]; exact lv) as ⟨nm, hnm⟩
  rw [Rust.deref_val, hv] at hnm
  rw [list_start_eq, bind_tc_ok]
  have hT : TreeBy X.sha512 (labelOf ⟨true, nm⟩) (fn nm) (G ∘ Aggregate.Outer.twoKeys 0 (fn nm)) (byte registered.TREE) := by
    rw [show byte registered.TREE = 0 from Fin.ext TREE_val]; exact name_tree hU 0 (fn nm)
  step with block_level_spec (start := ⟨true, nm⟩) rfl hT cols hc (Nat.pow_le_pow_right (by omega) (by omega))
    (columnOf_lt T pks) (funext (leaf_eq T pks n.val)) _ u as ⟨v1, h1⟩
  step with levels_spec (start := ⟨true, nm⟩) rfl hT v1 h1 as ⟨lv', l17, h17⟩
  step with derive_addresses_spec ks hk as ⟨v2, h2⟩
  step as ⟨i, hi⟩
  have ei : i.val = 17 := by omega
  step as ⟨v3, h3⟩
  simp only [ei] at h3
  rw [← h3] at h17
  have l1 := h17.1
  step as ⟨a, ha⟩
  have hroot := h17.2 0 (by omega)
  rw [getElem!_pos _ _ (by omega), ← ha, hn] at hroot
  obtain ⟨h, eh, hh⟩ := spec_imp_exists (header_new_spec (pks := pks) (alloc.vec.Vec.deref v2) (by rw [Rust.deref_val]; exact h2)
    hl.1 hl.2.1 n hn nm a)
  have lab := header_labels_spec (pks := pks) (alloc.vec.Vec.deref v2) (by rw [Rust.deref_val]; exact h2) hl.2.1 n nm a
    (wds nm.val ++ wds a.val)
  rw [eh, spec_ok, show (wds nm.val ++ wds a.val).length = 8 + suite.hw by simp; rfl] at lab
  rw [eh, bind_tc_ok]
  step with derive_listed_spec ks hk as ⟨ls, hls⟩
  obtain ⟨w, ew, hw1, hw2⟩ := spec_imp_exists hh
  have reg := registers_of suite G T pks
  rw [← show fn nm = cv (G (none, .keys (Registration.listOf pks).hashes)) from hnm] at reg
  have hid : h.id ⦃ i => bytes i.val = idOf suite G (wds w.val) ⦄ := by
    unfold registered.header.Header.id
    rw [ew, bind_tc_ok]
    exact spec_mono (header_digest_spec hU _ (by rw [Slice.length, Rust.deref_val]; exact hw2.trans (by norm_num)))
      fun i hi => by rwa [Rust.deref_val] at hi
  have hby : h.bytes ⦃ b => bytes b.val = bytesOf (wds w.val) ⦄ := by
    unfold registered.header.Header.bytes
    rw [ew, bind_tc_ok]
    exact spec_mono (bytes_of_spec _ (by rw [Slice.length, Rust.deref_val]; exact hw2.trans (by norm_num)))
      fun i hi => by rwa [Rust.deref_val] at hi
  step with hid as ⟨id, hi'⟩
  refine ⟨hl, ⟨wds w.val, ?_, hby, hid, hi', lab.1, lab.2.1 ▸ hn, hw1 ▸ lab.2.2⟩, rfl, rfl, rfl, rfl, hls, hn ▸ hc⟩
  rw [hw1, ← Oracle.ofFn_fn (k := 8) nm rfl, ← Oracle.ofFn_fn (k := suite.hw) a rfl]
  exact (show fn a = _ from hroot) ▸ reg

theorem derives : Derives := by
  intro X G T hU R rn r list
  unfold registered.derive.KeyTable.derive
  step with log_indices_spec list.len (Registration.listOf (list.val.map fun k => bytes k.val)) (by simp [Registration.listOf]) as ⟨o, ho⟩
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, fun h => by
      have h1 := h.1
      have h2 := h.2.1
      rw [List.length_map] at h1 h2
      replace ho : list.val.length = 0 ∨ 2 ^ 14 < list.val.length := ho
      omega⟩
  | some n =>
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := ho
    simp only [ext.tables_hold, bind_tc_ok, if_true]
    step with expand_spec (streamed_of_frames hU.2.2) rn r list as ⟨out, hout⟩
    cases out with
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with build_spec rn r hU.2.2 _ (by rw [Rust.deref_val]; exact hout.2) ⟨by simpa using h1, by simpa using h2, by
        simp only [List.mem_map]
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨by simp, hout.1 k hk⟩⟩ n h3 h5 (by simpa using h6) as ⟨t, ht⟩
      exact ht
    | Err e =>
      obtain ⟨rfl, hn⟩ := hout
      simp only [branch_err, residual_err, bind_tc_ok]
      refine (spec_ok _).2 ?_
      exact ⟨rfl, fun h => hn fun k hk => (h.2.2 _ (List.mem_map_of_mem hk)).2⟩

theorem derivesBytes : DerivesBytes := by
  intro X G T hU R K rn r view f hf list pks
  unfold registered.derive.KeyTable.derive_bytes
  step with wrong_length_spec view f hf list as ⟨o, ho⟩
  change _ = pks.findIdx? _ at ho
  cases o with
  | some i =>
    refine (spec_ok _).2 ⟨fun h => ?_, by rw [← ho]; exact ⟨i, rfl, rfl⟩⟩
    have : pks.findIdx? (·.length ≠ 1952) = none := List.findIdx?_eq_none_iff.2 fun pk hp => by simp [(h.2.2 pk hp).1]
    rw [this] at ho
    cases ho
  | none =>
    have all : ∀ k ∈ list.val, (f k).length = 1952 := fun k hk => by
      simpa using List.findIdx?_eq_none_iff.1 ho.symm _ (List.mem_map_of_mem (f := fun k => bytes (f k).val) hk)
    rw [← ho]
    dsimp only
    step with log_indices_spec list.len (Registration.listOf pks) (by simp [Registration.listOf, pks]) as ⟨o1, h1⟩
    cases o1 with
    | none => exact (spec_ok _).2 ⟨fun h => by
        have h3 := h.1
        have h2 := h.2.1
        rw [List.length_map] at h3 h2
        replace h1 : list.val.length = 0 ∨ 2 ^ 14 < list.val.length := h1
        omega, rfl⟩
    | some n =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      step with copied_spec view f hf list all as ⟨v, hv⟩
      refine spec_mono (derives G T hU R rn r _) fun out h => ?_
      rw [Rust.deref_val, hv] at h
      cases out with
      | Ok t => exact h
      | Err e => exact ⟨h.2, h.1⟩

end Refine.FlatRegistered.Code
