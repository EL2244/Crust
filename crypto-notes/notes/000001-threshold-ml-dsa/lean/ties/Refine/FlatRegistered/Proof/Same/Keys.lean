-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Expand
import Refine.FlatRegistered.Proof.Same.Matrix
import Refine.FlatRegistered.Proof.Same.Packing
import Refine.Mldsa.Proof.Hash
import Rust.FlatVerifyRegistered.Funs.Keys
/-! # Keys in packed form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Aggregate.Oracle Refine.Flat aggregate_flat_verify_registered
open Common (Bytes)
open Fips204 (real)
open Aggregate.Flat (Addr addr half)
open Aggregate.Flat.Ring (Stream)

/-- The key gives the hash of pk, the values of its rows, and the pair at its address under the streams T. -/
def KeyIs (T : Addr → Stream) (pk : Bytes) (key : keys.Key) : Prop :=
  bytes key.tr.val = real.h pk 64 ∧
  (∀ (k m i : Usize) (hk : k.val < 6) (hi : i.val < 256), m.val < 6 →
    key.value k m i ⦃ x => x.val = (entryOf pk ⟨k, hk⟩ m ⟨i, hi⟩).val ⦄) ∧
  key.has_short_matrix = ok (Aggregate.Flat.Ring.read (T (addr pk))).isNone ∧
  ∀ M ∈ Aggregate.Flat.Ring.read (T (addr pk)), ∀ (h t : Usize) (hh : h.val < 2) (ht : t.val < 4096),
    key.matrix_value h t ⦃ x => x.val = (M (half ⟨h, hh⟩) 0 ⟨t, ht⟩).val ⦄

theorem le_number : ∀ (x : Bytes) {n : ℕ}, x.length = n → Rust.le n (Rust.number x) = x
  | [], _, rfl => rfl
  | a :: x, _, rfl => by
    rw [List.length_cons, Rust.le_succ, Rust.number_cons, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt a.2,
      Nat.zero_add, le_number x rfl]
    congr 1
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left])

theorem address_spec (tr : Array U8 64#usize) (pk : Bytes) (h : bytes tr.val = real.h pk 64) :
    keys.address tr ⦃ a => le 8 a.val = List.ofFn (addr pk) ⦄ := by
  have hl : tr.val.length = 64 := by simp
  unfold keys.address
  step*
  rw [Rust.u64_from_le, show le 8 = Rust.le 8 from rfl, le_number _ (by simp)]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < 8 := by simpa using h2
  rw [List.getElem_ofFn, addr, ← h, List.getD_eq_getElem _ _ (by simp; omega)]
  interval_cases j <;> simp [Rust.bytes, bytes, *] <;> rfl

theorem wrong_length_spec {K : Type} (view : core.convert.AsRef K (Slice U8)) (f : K → Slice U8)
    (hf : ∀ k, view.as_ref k = ok (f k)) (list : Slice K) : keys.wrong_length view list ⦃ o =>
      o.map (·.val) = (list.val.map fun k => bytes (f k).val).findIdx? (·.length ≠ 1952) ⦄ := by
  have kb : mldsa.KEY_BYTES.val = 1952 := by simp [mldsa.KEY_BYTES, aggregate_hash.frame.KEY_BYTES]
  unfold keys.wrong_length keys.wrong_length_loop
  refine Rust.span_scan Rust.stepsSize _ (fun n => ∀ j (hj : j < list.val.length), j < n → (f list.val[j]).val.length = 1952)
    _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    have hi : i.val < list.val.length := by simpa using hi
    simp only [keys.wrong_length_loop.body, e, bind_tc_ok, hf]
    step as ⟨k, hk⟩
    have c' : ((f k).len != mldsa.KEY_BYTES) = true ↔ (f k).val.length ≠ 1952 := by
      rw [bne_iff_ne, Ne, UScalar.eq_equiv, kb]; simp
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [Option.map_some, eq_comm, List.findIdx?_eq_some_iff_getElem]
      exact ⟨by simpa using hi, by simpa [← hk] using c'.1 ‹_›, fun j hj => by simpa using hI j (by omega) hj⟩
    · refine (spec_ok _).2 (.inl ⟨rfl, fun j hj h => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | rfl
      · exact hI j hj c
      · rw [← hk]; exact not_not.1 fun c => ‹¬ _› (c'.2 c)
  · intro it it' e hI
    simp only [keys.wrong_length_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Option.map_none, eq_comm, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    simpa using hI j hj (by simpa using hj)
theorem copied_spec {K : Type} (view : core.convert.AsRef K (Slice U8)) (f : K → Slice U8)
    (hf : ∀ k, view.as_ref k = ok (f k)) (list : Slice K) (h : ∀ k ∈ list.val, (f k).length = 1952) :
    keys.copied view list ⦃ v => v.val.map (fun k => bytes k.val) = list.val.map fun k => bytes (f k).val ⦄ := by
  unfold keys.copied keys.copied_loop
  refine Rust.range_loop _ list.val.length (fun n (v : alloc.vec.Vec (Array U8 1952#usize)) =>
    v.val.map (fun k => bytes k.val) = (list.val.take n).map fun k => bytes (f k).val) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hI
    have hl : v.val.length = i.val := by simpa [hi.le] using congrArg List.length hI
    have := list.property
    simp only [keys.copied_loop.body, e, bind_tc_ok, hf, lift, Array.to_slice_mut]
    step as ⟨k, hk⟩
    have lk : (f k).val.length = 1952 := h k (hk ▸ List.getElem_mem hi)
    step as ⟨s, hs⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.map_append, hI, List.take_succ_eq_append_getElem hi, List.map_append, ← hk, hs]
    simp [Array.from_slice, lk]
  · intro it v e hI
    simp only [keys.copied_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

variable [X : Ext]
theorem key_spec {T : Addr → Stream} (h : Streamed T) (pk : Array U8 1952#usize) : keys.plain.key pk ⦃ key =>
    (key.rows.val.isEmpty = true ↔ ¬ Expands (bytes pk.val)) ∧ (Expands (bytes pk.val) → KeyIs T (bytes pk.val) key) ⦄ := by
  unfold keys.plain.key
  simp only [lift, bind_tc_ok]
  step with Refine.Mldsa.tr_spec as ⟨tr, htr⟩
  have htr : bytes tr.val = real.h (bytes pk.val) 64 := by rw [← Rust.to_slice_val pk]; exact htr
  step with expand_key_spec as ⟨o, ho⟩
  rcases o with _ | ⟨a, t⟩
  · exact (spec_ok _).2 ⟨by simpa [alloc.vec.Vec.new] using ho, fun c => absurd c ho⟩
  obtain ⟨ex, ho⟩ := ho
  dsimp only at ho ⊢
  step with address_spec tr _ htr as ⟨i, hi⟩
  step with matrix_of_spec h i _ hi as ⟨s, hs⟩
  unfold keys.Key.pack
  have small : ∀ x : ZMod 8380417, x.val < 2 ^ 24 := fun x => x.val_lt.trans (by norm_num)
  step with pack_rows_spec a t (fun k m i => if c : k < 6 ∧ i < 256 then (entryOf (bytes pk.val) ⟨k, c.1⟩ m ⟨i, c.2⟩).val else 0)
    (fun k hk m _ i hi => by rw [dif_pos ⟨hk, hi⟩]; exact small _)
    (fun k hk m hm i hi => by rw [dif_pos ⟨hk, hi⟩]; exact (ho ⟨k, hk⟩ ⟨i, hi⟩).1 m hm)
    (fun k hk i hi => by rw [dif_pos ⟨hk, hi⟩]; exact (ho ⟨k, hk⟩ ⟨i, hi⟩).2) as ⟨rows, r1, r2⟩
  have full : rows.val.isEmpty = false := by rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
  have values : ∀ (b : alloc.vec.Vec U8) (k m i : Usize) (hk : k.val < 6) (hi : i.val < 256), m.val < 6 →
      keys.Key.value ⟨rows, b, tr⟩ k m i ⦃ x => x.val = (entryOf (bytes pk.val) ⟨k, hk⟩ m ⟨i, hi⟩).val ⦄ :=
    fun b k m i hk hi hm => spec_mono (key_value_spec _ k m i hk hm hi (r1 ▸ by decide : 27648 ≤ rows.val.length))
      fun x hx => by rw [hx, r2 _ hk _ hm _ hi, dif_pos ⟨hk, hi⟩]
  unfold PairIs at hs
  rcases s with _ | s <;> rcases e : Aggregate.Flat.Ring.read (T (addr (bytes pk.val))) with _ | M <;> rw [e] at hs
  · simp only [keys.pack_matrix, bind_tc_ok]
    exact (spec_ok _).2 ⟨by simp [full, ex], fun _ => ⟨htr, values _, by rw [e]; rfl, by simp [e]⟩⟩
  · exact hs.elim
  · exact hs.elim
  · obtain ⟨la, lb, hs⟩ := hs
    have small : ∀ x : ZMod (2 ^ 41 - 1318911), x.val < 2 ^ 41 := fun x => x.val_lt.trans (by norm_num)
    step with pack_pair_spec s la lb (fun t ht => (hs ⟨t, ht⟩).1 ▸ small _) (fun t ht => (hs ⟨t, ht⟩).2 ▸ small _)
      as ⟨b, b1, b2⟩
    have : b.val.isEmpty = false := by rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
    refine ⟨by simp [full, ex], fun _ => ⟨htr, values _, ?_, fun M' hM h t hh ht => ?_⟩⟩
    · rw [e, keys.Key.has_short_matrix, alloc.vec.Vec.is_empty, this]; rfl
    · obtain rfl : M = M' := by simpa [e] using hM
      refine spec_mono (matrix_value_spec _ h t hh ht (b1 ▸ by decide : 82 * 512 ≤ b.val.length)) fun x hx => ?_
      have := b2 (t.val % 512) (by omega) (t.val / 512) (by omega)
      rw [show t.val % 512 + 512 * (t.val / 512) = t.val by omega] at this
      have c : h.val = 0 ∨ h.val = 1 := by omega
      rcases c with c | c <;> simp only [hx, c]
      · exact this.1.trans (hs ⟨t, ht⟩).1
      · exact this.2.trans (hs ⟨t, ht⟩).2

omit X in
theorem expanded_spec (v : Slice keys.Key) :
    keys.plain.expanded v ⦃ b => b = true ↔ ∀ k ∈ v.val, k.rows.val.isEmpty = false ⦄ := by
  unfold keys.plain.expanded keys.plain.expanded_loop
  refine Rust.span_scan Rust.stepsSize _ (fun n => ∀ j (hj : j < v.val.length), j < n → v.val[j].rows.val.isEmpty = false)
    _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    have hi : i.val < v.val.length := by simpa using hi
    simp only [keys.plain.expanded_loop.body, e, bind_tc_ok, alloc.vec.Vec.is_empty]
    step as ⟨k, hk⟩
    split
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      refine ⟨fun c => (by cases c), fun c => ?_⟩
      rw [c k (hk ▸ List.getElem_mem hi)] at *
      contradiction
    · refine (spec_ok _).2 (.inl ⟨rfl, fun j hj h => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | rfl
      · exact hI j hj c
      · rw [← hk]; exact Bool.eq_false_iff.2 ‹_›
  · intro it it' e hI
    simp only [keys.plain.expanded_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun _ k hk => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    exact hI j hj (by simpa using hj)

theorem expand_spec {T : Addr → Stream} (h : Streamed T) {R : Type} (runner : run.Runner R) (r : R)
    (list : Slice (Array U8 1952#usize)) : keys.plain.expand runner list r ⦃ out => match out with
      | .Ok v => (∀ k ∈ list.val, Expands (bytes k.val)) ∧ List.Forall₂ (KeyIs T) (list.val.map fun k => bytes k.val) v.val
      | .Err e => e = .Unsupported ∧ ¬ ∀ k ∈ list.val, Expands (bytes k.val) ⦄ := by
  let P (pk : Array U8 1952#usize) (key : keys.Key) : Prop :=
    (key.rows.val.isEmpty = true ↔ ¬ Expands (bytes pk.val)) ∧ (Expands (bytes pk.val) → KeyIs T (bytes pk.val) key)
  unfold keys.plain.expand keys.plain.expand_loop
  refine spec_bind (Rust.range_loop _ list.val.length (fun n (v : alloc.vec.Vec keys.Key) => List.Forall₂ P (list.val.take n) v.val)
    (fun v => List.Forall₂ P list.val v.val) _ _ (by simp) (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi e hI
    have hl : v.val.length = i.val := by simpa [hi.le] using hI.length_eq.symm
    have := list.property
    simp only [keys.plain.expand_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with key_spec h a as ⟨k, k1, k2⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, List.take_succ_eq_append_getElem hi, ← ha]
    exact List.rel_append hI (.cons ⟨k1, k2⟩ .nil)
  · intro it v e hI
    simp only [keys.plain.expand_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩
  · step with expanded_spec as ⟨b, hb⟩
    rw [Rust.deref_val] at hb
    have key : (∀ k ∈ v.val, k.rows.val.isEmpty = false) ↔ ∀ k ∈ list.val, Expands (bytes k.val) := by
      generalize v.val = l, list.val = l' at hv
      induction hv with
      | nil => simp
      | cons c _ ih => rw [List.forall_mem_cons, List.forall_mem_cons, ih, ← Bool.not_eq_true, c.1, not_not]
    rw [key] at hb
    split
    · have all := hb.1 ‹_›
      refine (spec_ok _).2 ⟨all, ?_⟩
      generalize v.val = l, list.val = l' at hv all
      induction hv with
      | nil => exact .nil
      | cons c _ ih => exact .cons (c.2 (all _ List.mem_cons_self)) (ih fun k hk => all k (List.mem_cons_of_mem _ hk))
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (hb.2 c)⟩

end Refine.FlatRegistered.Code
