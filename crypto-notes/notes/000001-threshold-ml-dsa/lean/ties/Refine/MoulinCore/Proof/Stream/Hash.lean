import Refine.MoulinCore.Proof.Encode.Std
import Refine.MoulinCore.Proof.Hash.Spec
import Refine.MoulinCore.Proof.Stream.Base
open MoulinMajority
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core
open Common (Bytes Dig)

/-- A literal of at most 200 characters below 128 spells its text. Both premises fall to decide. -/
theorem spells_toStr (s : String) (h : s.toList.length ≤ 200 := by decide +kernel)
    (ha : s.toList.all (fun c => c.toNat < 128) = true := by decide +kernel) : Spells (Rust.toStr s) s := by
  replace ha : ∀ c ∈ s.toList, c.toNat < 128 := by simpa using ha
  have e : ∀ l : List Char, (∀ c ∈ l, c.toNat < 128) →
      l.flatMap String.utf8EncodeChar = l.map fun c => UInt8.ofNat c.toNat := by
    intro l hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hc : c.val.toNat ≤ 127 := by have := hl c (by simp); change c.val.toNat < 128 at this; omega
      rw [List.flatMap_cons, ih fun x hx => hl x (by simp [hx]), List.map_cons]
      simp only [String.utf8EncodeChar]
      rw [if_pos (by simpa [UInt32.le_iff_toNat_le] using hc)]
      rfl
  unfold Spells hash.spelled
  refine (toStr_bytes s (by rw [e _ ha, List.length_map]; omega)).trans ?_
  rw [e _ ha, List.map_map, text]
  refine List.map_congr_left fun c hc => Fin.ext ?_
  have := ha c hc
  simp [Fin.ofNat]
/-- The label of a name is its text after "moulin-". -/
theorem Spells.labelled {l s} (h : Spells l s) : hash.labelled l = text ("moulin-" ++ s) := by
  rw [hash.labelled, h, text, text, String.toList_append, List.map_append]; rfl
theorem opened_is (rate : Usize) (h : 8 ≤ rate.val) (t : Xof) : StreamIs (hash.opened rate t) t := by
  have e : (hash.opened rate t).held.val.length = rate.val := by simp [hash.opened]
  exact ⟨e.ge, e ▸ h, (congrArg (ahead _ · t) e.symm).trans (ahead_end ..)⟩
theorem Unread.is {s t} (h : Unread s t) : StreamIs s t := h ▸ opened_is _ (by decide) t
theorem Opens.at {s g} (h : Opens s g) : ReadsAt s g 0 := h.imp fun _ h => ⟨h.1.is, h.2⟩

variable [X : moulin_core.Ext] {l : Str}
/-- Each hash gives X.hash on the encoded label and parts. -/
theorem hash_spec (p : Slice (Slice U8)) :
    hash.hash l p ⦃ r => r = arr 64#usize (X.hash (encode (hash.labelled l :: parts p.val))) ⦄ := (spec_ok _).2 rfl
theorem hash_owned_spec (p : Slice (alloc.vec.Vec U8)) :
    hash.hash_owned l p ⦃ r => r = arr 64#usize (X.hash (encode (hash.labelled l :: owned p.val))) ⦄ := (spec_ok _).2 rfl
theorem hash_encoded_spec (y : Slice U8) :
    hash.hash_encoded l y ⦃ r => r = arr 64#usize (X.hash (encode [hash.labelled l] ++ Rust.bytes y.val)) ⦄ := (spec_ok _).2 rfl
theorem hash_encoded_parts (y : Slice U8) {p : List Bytes} (e : Rust.bytes y.val = encode p) :
    hash.hash_encoded l y ⦃ r => r = arr 64#usize (X.hash (encode (hash.labelled l :: p))) ⦄ :=
  spec_mono (hash_encoded_spec y) fun r er => by
    rw [er, e, show encode (hash.labelled l :: p) = encode [hash.labelled l] ++ encode p by simp [encode]]
/-- g, g_under, prf and seeded give unread streams of X.g and X.prf. -/
theorem g_spec (p : Slice (Slice U8)) : hash.g l p ⦃ r => Unread r (X.g (hash.labelled l) (encode (parts p.val))) ⦄ :=
  (spec_ok _).2 rfl
theorem g_under_spec (key : Slice U8) (p : Slice (Slice U8)) :
    hash.g_under key l p ⦃ r => Unread r (X.g (hash.labelled l) (encode (Rust.bytes key.val :: parts p.val))) ⦄ :=
  (spec_ok _).2 rfl
theorem prf_spec (key : Slice U8) (p : Slice (Slice U8)) :
    hash.prf key l p ⦃ r => Unread r (X.prf (Rust.bytes key.val) (hash.labelled l) (encode (parts p.val))) ⦄ :=
  (spec_ok _).2 rfl
theorem prf_owned_spec (key : Slice U8) (p : Slice (alloc.vec.Vec U8)) :
    hash.prf_owned key l p ⦃ r => Unread r (X.prf (Rust.bytes key.val) (hash.labelled l) (encode (owned p.val))) ⦄ :=
  (spec_ok _).2 rfl
theorem seeded_spec (new hedge : Slice U8) (calls : U64) : hash.seeded new hedge calls ⦃ r =>
    Unread r (X.g (text "moulin-core/seed") (encode [Rust.bytes new.val, Rust.bytes hedge.val, MoulinMajority.le 8 calls.val])) ⦄ := by
  rw [hash.seeded, (spells_toStr "core/seed").labelled]; exact (spec_ok _).2 rfl
theorem shake256_spec (p : Slice (Slice U8)) :
    hash.shake 136#usize p ⦃ r => StreamIs r (X.shake256 (parts p.val).flatten) ⦄ := by
  rw [hash.shake, if_pos (by decide)]; exact (spec_ok _).2 (opened_is _ (by decide) _)
theorem shake128_spec (p : Slice (Slice U8)) :
    hash.shake 168#usize p ⦃ r => StreamIs r (X.shake128 (parts p.val).flatten) ⦄ := by
  rw [hash.shake, if_neg (by decide), if_pos (by decide)]; exact (spec_ok _).2 (opened_is _ (by decide) _)
/-- hash_long hashes the digests of four lanes and the bytes that fill no round of four blocks. -/
theorem hash_long_spec (y : Slice U8) :
    hash.hash_long l y ⦃ r => r = arr 64#usize (X.hash (encode (hash.labelled l :: X.longParts (Rust.bytes y.val)))) ⦄ := by
  unfold hash.hash_long
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  have e : n.val = y.val.length / 544 := by scalar_tac
  rw [hash.lanes, if_pos (by omega)]
  refine spec_bind (vec_spec _ (by have := Code.usize_big; simp [List.length_flatMap]; omega)) fun v hv => ?_
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨z, hz, _⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hash_spec _) fun r er => ?_
  change Rust.bytes v.val = List.flatMap (fun j => Rust.le 8 _) _ at hv
  rw [er, Ext.longParts, Rust.bytes_length, ← e, ← hv, ← Rust.bytes_drop, show 544 * n.val = c.val by scalar_tac, ← hz]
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
  rw [hash.Four.join, if_pos ⟨hn, fun x hx => by obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx; rw [h l hl]; rfl⟩, spec_ok]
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
end Refine.Moulin
