import Refine.RimeEarned.Proof.Pieces.Keygen.Board
/-! # Cells of 32 bytes, and the pieces that a party deals -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : keygen.KeyGen} {u : Run}

omit [rime_earned.Ext] in section
theorem cell_set (w : alloc.vec.Vec U8) {n : ℕ} {k : List U8} (hk : k.length = 32) (h : 32 * n + 32 ≤ w.val.length) :
    (w.setSlice! (32 * n) k).val.length = w.val.length ∧ part (bytes (w.setSlice! (32 * n) k).val) (32 * n) 32 = bytes k ∧
      ∀ m ≠ n, part (bytes (w.setSlice! (32 * n) k).val) (32 * m) 32 = part (bytes w.val) (32 * m) 32 := by
  rw [vec_setSlice_val, setSlice_fit _ _ _ (by omega), hk]
  refine ⟨by simp [hk]; omega, ?_, fun m hm => ?_⟩
  · rw [← bytes_part, part, List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hk]
  · rw [← bytes_part, ← bytes_part]
    congr 1
    refine List.ext_getElem? fun p => ?_
    simp only [part, List.getElem?_take, List.getElem?_drop]
    split_ifs with c
    · rcases Nat.lt_or_gt_of_ne hm with l | l
      · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos (by omega)]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        congr 1; simp; omega
    · rfl
theorem erase_flat {α : Type} (l : List ℕ) (i : ℕ) (f : ℕ → List α) (h : f i = []) : (l.erase i).flatMap f = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.erase_cons]
    split_ifs with c
    · rw [List.flatMap_cons, show a = i by simpa using c, h, List.nil_append]
    · rw [List.flatMap_cons, List.flatMap_cons, ih]
theorem place_among : ∀ N ≤ 19, ∀ i ≤ N, ∀ j ≤ N, 1 ≤ i → 1 ≤ j → j ≠ i →
    ((List.range' 1 N).erase j).idxOf i = i - 1 - if j < i then 1 else 0 := by
  have : ∀ N ∈ List.range 20, ∀ i ∈ List.range 20, ∀ j ∈ List.range 20, i ≤ N ∧ j ≤ N ∧ 1 ≤ i ∧ 1 ≤ j ∧ j ≠ i →
    ((List.range' 1 N).erase j).idxOf i = i - 1 - if j < i then 1 else 0 := by decide +kernel
  exact fun N hN i hi j hj a b c => this N (by simp; omega) i (by simp; omega) j (by simp; omega) ⟨hi, hj, a, b, c⟩
theorem xor_le (a b : Bytes) : (xorBytes a b).length ≤ a.length := by simp [xorBytes]
theorem take_flat {α : Type} (l : List ℕ) (f : ℕ → List α) {k : ℕ} (h : k < l.length) :
    (l.take (k + 1)).flatMap f = (l.take k).flatMap f ++ f l[k]! := by rw [take_succ_get l k h, List.flatMap_append]; simp
theorem flat_bound {α : Type} (l : List ℕ) {f : ℕ → List α} {n : ℕ} (h : ∀ m, (f m).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => have := h a; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem get_idxOf {l : List ℕ} {m : ℕ} (h : m ∈ l) : l[l.idxOf m]! = m := by
  rw [getElem!_pos l _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
theorem idxOf_get {l : List ℕ} (hn : l.Nodup) {a : ℕ} (h : a < l.length) : l.idxOf l[a]! = a := by
  rw [getElem!_pos l a h]; exact hn.idxOf_getElem _ _
theorem mem_dealt {i l m : ℕ} : m ∈ ρ.dealt i l ↔ m ∈ ρ.held l ∧ l ≠ i ∧ ρ.holders[m]!.head? = some i := by
  simp [Row.dealt]
theorem dealt_nodup (ρ : Row) (i l : ℕ) : (ρ.dealt i l).Nodup := (held_nodup ρ l).filter _
theorem dealt_held {i l m : ℕ} (h : m ∈ ρ.dealt i l) : m ∈ ρ.held i :=
  mem_held.2 ⟨(mem_held.1 (mem_dealt.1 h).1).1, List.mem_of_mem_head? (mem_dealt.1 h).2.2⟩
theorem holder_mem {m : ℕ} (h : m < ρ.holders.length) :
    ρ.holders[m]!.Pairwise (· < ·) ∧ ∀ j ∈ ρ.holders[m]!, 1 ≤ j ∧ j ≤ ρ.N := (mem_sets.1 (get_mem h)).2
/-- The dealer of a held piece is a party from 1 on and at most the holder. -/
theorem dealer {i m : ℕ} (h : m ∈ ρ.held i) :
    ρ.holders[m]!.head? = some ρ.holders[m]!.head! ∧ 1 ≤ ρ.holders[m]!.head! ∧ ρ.holders[m]!.head! ≤ i := by
  obtain ⟨h1, h2⟩ := mem_held.1 h
  obtain ⟨p, r⟩ := holder_mem h1
  generalize ρ.holders[m]! = U at *
  cases U with
  | nil => cases h2
  | cons a U =>
    refine ⟨rfl, (r a (by simp)).1, ?_⟩
    rcases List.mem_cons.1 h2 with e | e
    exacts [e.ge, ((List.pairwise_cons.1 p).1 i e).le]
theorem nats_at (v : List Usize) {a : ℕ} (h : a < v.length) : (v[a]!).val = (nats v)[a]! := by
  rw [getElem!_pos v a h, getElem!_pos _ a (by simpa using h)]; simp [nats]
theorem closed_at {t : Board} (v : Slice transcript.Entry) (hv : IsClosed t v.val) (a : Usize) (h : a.val < t.d.ρ.N) :
    v.index_usize a ⦃ e => bytes e.body.deref.val = t.body (t.round - 1) (a.val + 1) ⦄ := by
  have l := hv.1
  step as ⟨e, he⟩
  rw [deref_val, he]; exact hv.2 _ _
end
theorem vec_part {s : alloc.vec.Vec U8} {x : Bytes} (h : bytes s.val = x) (a e : Usize) {n : ℕ} (hn : e.val = a.val + n)
    (he : e.val ≤ x.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := a, «end» := e }
      ⦃ r => bytes r.val = part x a.val n ⦄ := by
  have := length_of h
  step as ⟨r, hr⟩
  rw [hr, ← h, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hn]
theorem full_mut {T : Type} {N : Usize} (z : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]
/-- The pad of a seal, xor 32 bytes. -/
theorem pad_xor (a : Array U8 32#usize) (s : Slice U8) {p b : Bytes} (ha : bytes a.val = p) (hs : bytes s.val = b) (hb : b.length = 32) :
    wipe.xor a.to_slice s ⦃ r => bytes (a.from_slice r).to_slice.val = xorBytes p b ∧ (a.from_slice r).to_slice.val.length = 32 ⦄ := by
  have := length_of hs
  refine spec_mono (xor_spec _ _ (by simp [Slice.length]; omega)) fun r ⟨e, l⟩ => ⟨?_, by simp⟩
  rw [Array.val_to_slice, Array.from_slice_val _ _ (by simpa [Slice.length] using l), e, Array.val_to_slice, ha, hs]
theorem Core.withPairs (h : Core φ y u) (w : alloc.vec.Vec U8) (l : w.val.length = 32 * u.t.d.ρ.N) : Core φ { y with pairs := w } u :=
  ⟨h.board, h.seed, h.party, h.root, h.held, l, h.lens.2⟩
theorem Core.withSeeds (h : Core φ y u) (w : alloc.vec.Vec U8) (l : w.val.length = 32 * u.held.length) : Core φ { y with seeds := w } u :=
  ⟨h.board, h.seed, h.party, h.root, h.held, h.lens.1, l⟩
/-- The place of a held piece among the held ones. -/
theorem held_place (h : Core φ y u) (m : Usize) (hm : m.val ∈ u.held) :
    family.place_in y.held.deref m ⦃ a => a.val = u.held.idxOf m.val ∧ a.val < u.held.length ⦄ :=
  spec_mono (place_in_spec _ m (L := u.held) (by rw [deref_val, h.held]) (holding_sorted _ _) hm (h.held_le.trans (by norm_num)))
    fun a ha => ⟨ha, ha ▸ List.idxOf_lt_length_of_mem hm⟩
end Refine.RimeEarned.Pieces.Keygen
