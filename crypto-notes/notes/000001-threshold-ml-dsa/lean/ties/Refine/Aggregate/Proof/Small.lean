import Refine.Aggregate.Proof.Check.ModSystems
import Refine.Aggregate.Proof.Keys
import Refine.Aggregate.Proof.Load.Main
import Refine.Aggregate.Proof.OracleBytes
open Aggregate.Iop.KeyLists aggregate_verify.header.Header.impl

namespace Refine.Aggregate
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate

theorem to_bytes_spec (c : header.Header) (h : c.words.val.length ≤ 2 ^ 20) :
    c.to_bytes ⦃ b => bytes b.val = bytesOf (wds c.words.val) ⦄ := by
  have := Rust.usize_big
  unfold header.Header.to_bytes header.Header.to_bytes_loop
  step as ⟨n, hn⟩
  refine Rust.range_loop _ c.words.val.length (fun i s => bytes s.val = bytesOf (wds (c.words.val.take i))) _ _ _
    (by simp) (by simp) (by simp [wds, bytes, bytesOf, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' s hi e hI
    have hl := congrArg List.length hI
    simp only [bytes_length, Oracle.bytesOf_length, wds_length, List.length_take] at hl
    simp only [header.Header.to_bytes_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    simp only [lift, bind_tc_ok]
    step with Rust.extend_spec as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, Oracle.bytes_append, hI, List.take_succ_eq_append_getElem hi, Oracle.wds_append, Oracle.bytesOf_append, ← hw]
    congr 1
    rw [Rust.to_slice_val]
    exact (Rust.u64_to_le w).trans (Oracle.bytesOf_one (wd w)).symm
  · intro it s e hI
    simp only [header.Header.to_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

theorem load_none [aggregate_verify.Ext] (wanted : Slice U8) (hw : wanted.val = []) : systems.load .Module wanted ⦃ s =>
    SystemsOk keyed (fun _ => False) systems.Systems.Insts.Aggregate_verifySystemsSource s ⦄ := by
  unfold systems.load systems.load_loop
  refine spec_bind pins_of_spec fun pins hP => ?_
  have l12 : pins.val.length = 12 := by rw [hP]; simp
  have hd : (alloc.vec.Vec.deref pins).val = pins.val := Rust.deref_val _
  refine spec_bind (Rust.range_loop _ pins.val.length (fun i s => s.val = List.replicate i none)
    (fun s => s.val = List.replicate pins.val.length none) _ _ (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun there ht => ?_
  · intro i it it' s hi e hI
    simp only [systems.load_loop.body, e, bind_tc_ok, systems.decode_wanted]
    step with Slice.index_usize_spec pins.deref i (by rw [Slice.length, hd]; exact hi) as ⟨p, hp⟩
    simp only [core.slice.Slice.contains, hw, List.anyM, pure, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (alloc.vec.Vec.push_spec s _ (by have := Rust.usize_big; rw [hI]; simp; omega)) fun v e1 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e1, hI, List.replicate_succ']
  · intro it s e hI
    simp only [systems.load_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  refine (spec_ok _).2 ⟨_, rfl, ?_, fun i p hp => ?_⟩
  · rw [hd, hP]
    exact numbers crateKey_ok
  · have hi : i.val < there.val.length := by
      rw [ht, List.length_replicate, ← hd]
      exact (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨r, er, hr⟩ := spec_imp_exists (ready_spec ⟨.Module, pins, .new _, there⟩ i hi)
    obtain rfl : r = none := by simp [hr, ht]
    exact ⟨none, er, by simp, by simp⟩

theorem serves_iff {F : Mod.Scheme.Fixed Nw} {g c com} (h0 : HeaderIs g c com) {x p} (hx : x ∈ table) (hp : PinOk F x p) :
    Serves (byte p.class) (listSize com) ↔ p.pin.version = 125#u8 ∧ p.pin.lc = c.lc ∧ p.pin.ln = c.ln := by
  obtain ⟨⟨-, -, n1, n2, -⟩, -, -, -, hcl, -⟩ := h0
  obtain ⟨a1, a2, a3, a4, -⟩ := hp
  have look : table.lookup (byte p.class).val = some x.2 := by
    have : ∀ x ∈ table, table.lookup x.1 = some x.2 := by decide
    exact (congrArg (table.lookup ·) a1).trans (this x hx)
  unfold Serves shape
  rw [look, ← hcl]
  simp only [Option.map_some, Option.getD_some, Mod.Indices.Class.mk.injEq, ← a3, ← a4]
  exact ⟨fun h => ⟨UScalar.eq_of_val_eq a2, UScalar.eq_of_val_eq h.2.1.1, UScalar.eq_of_val_eq h.2.1.2⟩,
    fun h => ⟨by simp, ⟨by rw [h.2.1], by rw [h.2.2]⟩, n1, n2⟩⟩

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    ∀ x ∈ l₁, ∃ p ∈ l₂, R x p := by
  induction h with
  | nil => simp
  | cons r _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨p, hp, e⟩ := ih x hx
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem all_ready_spec {F : Mod.Scheme.Fixed Nw} {ready g c com} (h0 : HeaderIs g c com) {S : Type} {inst : systems.Source S} {s : S}
    (hs : SystemsOk F ready inst s) :
    systems.all_ready inst s c ⦃ r => r = true ↔ ∀ b, Serves b (listSize com) → ready b ⦄ := by
  obtain ⟨pins, hp, hf, hr⟩ := hs
  unfold systems.all_ready systems.all_ready_loop
  simp only [hp, bind_tc_ok]
  refine Messages.range_scan _ _ (fun k => ∀ p ∈ pins.val.take k, Serves (byte p.class) (listSize com) →
    ready (byte p.class)) _ ?_ ?_ _ (by simp)
  · intro i it it' hi hI e
    have hi' : i.val < pins.val.length := by simpa using hi
    simp only [systems.all_ready_loop.body, e, bind_tc_ok]
    step with Slice.index_usize_spec pins i hi' as ⟨p, hq⟩
    obtain ⟨x, hx, ok⟩ := forall₂_exists hf p (hq ▸ List.getElem_mem hi')
    obtain ⟨r, er, iff, -⟩ := hr i p (by rw [hq]; exact List.getElem?_eq_getElem hi')
    have next : (Serves (byte p.class) (listSize com) → ready (byte p.class)) → ∀ q ∈ pins.val.take (i.val + 1),
        Serves (byte q.class) (listSize com) → ready (byte q.class) := fun a q hq' => by
      rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton, ← hq] at hq'
      exact hq'.elim (hI q) fun e => e ▸ a
    rw [serves_spec c h0.2.1, bind_tc_ok]
    split
    · rename_i sv
      have sv := (serves_iff h0 hx ok).2 (by simpa using sv)
      simp only [er, bind_tc_ok]
      cases r with
      | none => exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun a => by simpa using iff.2 (a _ sv)⟩)
      | some t => exact (spec_ok _).2 (.inl ⟨rfl, next fun _ => iff.1 rfl⟩)
    · rename_i sv
      exact (spec_ok _).2 (.inl ⟨rfl, next fun a => (sv (by simpa using (serves_iff h0 hx ok).1 a)).elim⟩)
  · intro it it' k hk hI e
    simp only [systems.all_ready_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, iff_of_true rfl fun b hb => ?_⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hb.1
    obtain ⟨p, hp', ok⟩ := forall₂_left hf (b.val, y) (by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hy
      simp [e])
    obtain rfl : byte p.class = b := Fin.ext ok.1
    exact hI p (by rwa [List.take_of_length_le (by simpa using hk)]) hb

theorem accessors : Read := by
  intro X g c com h0
  refine ⟨rfl, ?_, ?_, fun F ready s fit => ?_⟩
  · have e := h0.2.2.1
    rw [← e]
    exact to_bytes_spec c (by rw [← wds_length, e]; exact com.2.trans (by decide))
  · unfold header.Header.max_len systems.max_len
    simp only [version, h0.2.1, header.Version.wide, bind_tc_ok, if_true, lift]
    exact spec_bind (load_none _ rfl) fun s hs => Check.Mod.max_len_in_spec (.of h0) hs
  · unfold systems.Systems.serves
    simp only [version, h0.2.1, fit.2.1, bind_tc_ok]
    exact spec_bind (Pₘ := (· = true)) ((spec_ok _).2 (decide_eq_true rfl)) fun _ e => by rw [if_pos e]; exact all_ready_spec h0 fit.2.2

end Refine.Aggregate
