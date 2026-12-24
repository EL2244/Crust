import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.Std.More
import MoulinMajority.Proof.Packed.Base
open _root_.Rust MoulinMajority
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Common (Bytes Dig)

theorem spells_short (s : String) (h : s.toList.length ≤ 200) : Spells (shortStr s h) s := by
  simp [Spells, hash.spelled, shortStr, bytes, text, Rust.byte, Fin.ext_iff, UScalar.val]
theorem spells_toStr (s : String) (h : s.toList.length ≤ 200 ∧ s.toList.all (fun c => Nat.ble c.toNat 127) = true) :
    Spells (Rust.toStr s) s := by
  have one : ∀ l : List Char, (∀ c ∈ l, c.toNat ≤ 127) → l.flatMap String.utf8EncodeChar = l.map fun c => c.val.toUInt8 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.flatMap_cons, List.map_cons, ih fun d hd => hl d (List.mem_cons_of_mem _ hd),
        String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.2 (UInt32.le_iff_toNat_le.2 (hl c List.mem_cons_self)))]; rfl
  have big : 200 ≤ Usize.max := by scalar_tac
  simp only [Spells, hash.spelled, Rust.toStr, Slice.from_val, one _ fun c hc => Nat.le_of_ble_eq_true (List.all_eq_true.1 h.2 c hc)]
  rw [List.take_of_length_le (by simp only [List.length_map]; omega)]
  simp only [bytes, text, List.map_map]
  exact List.map_congr_left fun c _ => Fin.ext rfl
theorem Spells.labelled {l s} (h : Spells l s) : hash.labelled l = label s := by
  rw [hash.labelled, h, label, text, text, text, String.toList_append, List.map_append]
theorem opened_is (rate : Usize) (h : 8 ≤ rate.val) (t : Xof) : StreamIs (hash.opened rate t) t := by
  have e : (hash.opened rate t).held.val.length = rate.val := by simp [hash.opened]
  exact ⟨e.ge, e ▸ h, (congrArg (ahead _ · t) e.symm).trans (ahead_end ..)⟩
theorem Unread.is {s t} (h : Unread s t) : StreamIs s t := h ▸ opened_is _ (by decide) t
theorem Opens.at {s g} (h : Opens s g) : ReadsAt s g 0 := h.imp fun _ h => ⟨h.1.is, h.2⟩

variable [X : MoulinMajority.Rust.Ext] {l : Str} {s : String}
@[step] theorem hash_spec (h : Spells l s) (p : Slice (Slice U8)) :
    hash.hash l p ⦃ r => r = arr 64#usize (X.hashOf s (parts p.val)) ⦄ := by
  rw [hash.hash, h.labelled, hash.digestOf, X.calls.hash_eq]; exact (spec_ok _).2 rfl
@[step] theorem hash_owned_spec (h : Spells l s) (p : Slice (alloc.vec.Vec U8)) :
    hash.hash_owned l p ⦃ r => r = arr 64#usize (X.hashOf s (owned p.val)) ⦄ := by
  rw [hash.hash_owned, h.labelled, hash.digestOf, X.calls.hash_eq]; exact (spec_ok _).2 rfl
@[step] theorem hash_encoded_spec (h : Spells l s) (y : Slice U8) :
    hash.hash_encoded l y ⦃ r => r = arr 64#usize (X.call (.hash (encode [label s] ++ bytes y.val))) ⦄ := by
  rw [hash.hash_encoded, h.labelled, hash.digestOf, X.calls.hash_eq]; exact (spec_ok _).2 rfl
theorem hash_encoded_parts (h : Spells l s) (y : Slice U8) {p : List Bytes} (e : bytes y.val = encode p) :
    hash.hash_encoded l y ⦃ r => r = arr 64#usize (X.hashOf s p) ⦄ :=
  spec_mono (hash_encoded_spec h y) fun r er => by
    rw [er, e, Tables.hashOf, show encode (label s :: p) = encode [label s] ++ encode p by simp [encode]]
@[step] theorem g_spec (h : Spells l s) (p : Slice (Slice U8)) : hash.g l p ⦃ r => Opens r (X.gOf s (parts p.val)) ⦄ := by
  rw [hash.g, h.labelled, X.calls.g_eq]; exact (spec_ok _).2 ⟨_, rfl, reads_join _ _⟩
@[step] theorem g_under_spec (key : Slice U8) (h : Spells l s) (p : Slice (Slice U8)) :
    hash.g_under key l p ⦃ r => Opens r (X.gOf s (bytes key.val :: parts p.val)) ⦄ := by
  rw [hash.g_under, h.labelled, X.calls.g_eq]; exact (spec_ok _).2 ⟨_, rfl, reads_join _ _⟩
@[step] theorem prf_spec (key : Slice U8) (h : Spells l s) (p : Slice (Slice U8)) :
    hash.prf key l p ⦃ r => Opens r (X.prfOf (bytes key.val) s (parts p.val)) ⦄ := by
  rw [hash.prf, h.labelled, X.calls.prf_eq]; exact (spec_ok _).2 ⟨_, rfl, reads_join _ _⟩
theorem shake256_spec (p : Slice (Slice U8)) :
    hash.shake 136#usize p ⦃ r => StreamIs r (X.shake256 (parts p.val).flatten) ⦄ := by
  rw [hash.shake, X.calls.shake256_eq, if_pos (by decide)]; exact (spec_ok _).2 (opened_is _ (by decide) _)
theorem shake128_spec (p : Slice (Slice U8)) :
    hash.shake 168#usize p ⦃ r => StreamIs r (X.shake128 (parts p.val).flatten) ⦄ := by
  rw [hash.shake, X.calls.shake128_eq, if_neg (by decide), if_pos (by decide)]; exact (spec_ok _).2 (opened_is _ (by decide) _)
@[step] theorem hash_long_spec (h : Spells l s) (y : Slice U8) :
    hash.hash_long l y ⦃ r => r = arr 64#usize (X.hashOf s (X.longParts (bytes y.val))) ⦄ := by
  unfold hash.hash_long
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  have e : n.val = y.val.length / 544 := by scalar_tac
  rw [hash.lanes, X.calls.shake256_eq, if_pos (by omega)]
  refine spec_bind (vec_spec _ (by have := Code.usize_big; simp [List.length_flatMap]; omega)) fun v hv => ?_
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨z, hz, _⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hash_spec h _) fun r er => ?_
  rw [er, Tables.longParts, bytes_length, ← e, ← hv, ← bytes_drop, show 544 * n.val = c.val by scalar_tac, ← hz]
  simp [parts, Array.make, Code.deref_val]

omit X in
theorem ReadsAt.fill {s g start} (h : ReadsAt s g start) (out : Slice U8) (hn : start + out.val.length ≤ 2 ^ 25) :
    hash.Stream.fill s out ⦃ r => Rust.bytes r.2.val = g.read start out.val.length ∧ ReadsAt r.1 g (start + out.val.length) ⦄ := by
  obtain ⟨t, h1, h2⟩ := h
  exact spec_mono (fill_spec h1 out) fun r e => ⟨e.1.trans (h2.first hn), _, e.2, h2.past _⟩
omit X in
theorem ReadsAt.bytes {s g start} (h : ReadsAt s g start) (N : Usize) (hn : start + N.val ≤ 2 ^ 25) :
    hash.Stream.bytes N s ⦃ r => Rust.bytes r.1.val = g.read start N.val ∧ ReadsAt r.2 g (start + N.val) ⦄ := by
  obtain ⟨t, h1, h2⟩ := h
  exact spec_mono (bytes_spec N h1) fun r e => ⟨e.1.trans (h2.first hn), _, e.2, h2.past _⟩

theorem join_spec (v : Slice hash.Stream) (t : ℕ → Xof) (hn : v.val.length ≤ 4) (h : ∀ l (hl : l < v.val.length), Unread v.val[l] (t l)) :
    hash.Four.join v ⦃ f => FourIs f fun l => if l < v.val.length then t l else X.shake256 [] ⦄ := by
  rw [hash.Four.join, X.calls.shake256_eq, if_pos ⟨hn, fun x hx => by obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx; rw [h l hl]; rfl⟩, spec_ok]
  intro l hl
  dsimp only
  rw [if_pos hl]
  split
  · next c => rw [List.getElem?_eq_getElem c, h l c]; rfl
  · next c => rw [List.getElem?_eq_none (by omega)]; rfl
theorem four_new_spec (v : Std.Array hash.Stream 4#usize) (t : ℕ → Xof) (h : ∀ l (hl : l < v.val.length), Unread v.val[l] (t l)) :
    hash.Four.new v ⦃ f => FourIs f t ⦄ := by
  have e : v.val.length = 4 := v.property
  simp only [hash.Four.new, Std.lift, bind_tc_ok]
  refine spec_mono (join_spec v.to_slice t (by simp [e]) (by simpa using h)) fun f hf l hl => ?_
  rw [hf l hl]; simp [e, hl]
theorem four_of_spec (v : alloc.vec.Vec hash.Stream) (t : ℕ → Xof) (hn : v.val.length ≤ 4)
    (h : ∀ l (hl : l < v.val.length), Unread v.val[l] (t l)) :
    hash.Four.of v ⦃ f => FourIs f fun l => if l < v.val.length then t l else X.shake256 [] ⦄ := by
  unfold hash.Four.of
  step
  have e : v.deref.val = v.val := Code.deref_val v
  exact e ▸ join_spec v.deref t (e ▸ hn) (e ▸ h)
omit X in
theorem words_four_spec {f t} (h : FourIs f t) (out : Slice U64) : hash.Four.words f out ⦃ r =>
    FourIs r.1 (fun l => (t l).past (8 * (out.val.length / 4))) ∧ r.2.val.length = out.val.length ∧
      ∀ j < out.val.length, r.2.val[j]!.val = if j < 4 * (out.val.length / 4) then wordOfFour t j else out.val[j]!.val ⦄ := by
  rw [hash.Four.words, spec_ok]
  refine ⟨fun l hl => by dsimp only; rw [h l hl], by simp, fun j hj => ?_⟩
  rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
  simp only [Slice.from_val, List.getElem_mapIdx]
  split
  · show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, wordOfFour, h _ (Nat.mod_lt _ (by decide)), ← wordOfFour]
    exact Nat.mod_eq_of_lt (lead_lt 8 _)
  · rfl
end Refine.MoulinMajorityFull
