import Refine.GyreHelpedBatch.Statement.Links
import Refine.GyreHelpedBatch.Proof.Shows
import Refine.GyreHelped.Proof.Key
import Refine.GyreHelped.Proof.Links
/-! # The parts of the links' steps -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

/-! ## Lists by party -/
section Cells
variable {α : Type} {g : α → Bytes} {l : List α} {n : ℕ} {f : ℕ → Bytes}
theorem cells_len (h : l.map g = (List.range n).map f) : l.length = n := by simpa using congrArg List.length h
theorem cells_get [Inhabited α] (h : l.map g = (List.range n).map f) {i : ℕ} (hi : i < n) : g l[i]! = f i := by
  have hl := cells_len h
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hi : i < l.length), List.getElem?_range hi, Option.map_some,
    Option.some.injEq] at this
  rwa [getElem!_pos l i (hl ▸ hi)]
theorem cells_set (h : l.map g = (List.range n).map f) (i : ℕ) (a : α) {f' : ℕ → Bytes} (ha : g a = f' i)
    (hf : ∀ j < n, j ≠ i → f' j = f j) : (l.set i a).map g = (List.range n).map f' := by
  rw [List.map_set, h, ha]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < n := by simpa using h2
  rw [List.getElem_set]
  split_ifs with c
  · simp [c]
  · simp [hf j hj (Ne.symm c)]
theorem cells_congr (h : l.map g = (List.range n).map f) {f' : ℕ → Bytes} (hf : ∀ j < n, f' j = f j) :
    l.map g = (List.range n).map f' := h.trans (List.map_congr_left fun j hj => (hf j (List.mem_range.1 hj)).symm)
end Cells

/-- The other parties below k. -/
def before (me k : ℕ) : List ℕ := (List.range k).filter (· ≠ me)
theorem before_succ (me k : ℕ) : before me (k + 1) = if k = me then before me k else before me k ++ [k] := by
  unfold before
  rw [List.range_succ, List.filter_append]
  split_ifs with c <;> simp [c]
theorem mem_before {me k p : ℕ} : p ∈ before me k ↔ p < k ∧ p ≠ me := by simp [before]
theorem before_length (me : ℕ) : ∀ k, (before me k).length = if me < k then k - 1 else k
  | 0 => by simp [before]
  | k + 1 => by
    have := before_length me k
    rw [before_succ]
    split_ifs at * <;> (try rw [List.length_append, List.length_singleton]) <;> omega
theorem before_idx {me p : ℕ} (h : p ≠ me) : ∀ k, p < k → (before me k).idxOf p = if p < me then p else p - 1
  | k + 1, hk => by
    rw [before_succ]
    by_cases c : p = k
    · subst c
      rw [if_neg h, List.idxOf_append_of_notMem (by simp [mem_before]), before_length]
      simp only [List.idxOf_cons_self]
      split_ifs <;> omega
    · have ih := before_idx h k (by omega)
      split_ifs with d
      all_goals first
        | simpa [*] using ih
        | (rw [List.idxOf_append_of_mem (mem_before.2 ⟨by omega, h⟩)]; simpa [*] using ih)
/-- New values at the other parties below k. -/
def upTo (me k : ℕ) (old new : ℕ → Bytes) : ℕ → Bytes := fun p => if p < k ∧ p ≠ me then new p else old p
theorem upTo_all (y : Linking) (old new : ℕ → Bytes) : upTo y.me y.n old new = y.put old new :=
  funext fun p => if_congr (mem_before (me := y.me)).symm rfl rfl
theorem upTo_me (me : ℕ) (old new : ℕ → Bytes) : upTo me (me + 1) old new = upTo me me old new :=
  funext fun p => if_congr (by omega) rfl rfl
theorem upTo_set {α : Type} {g : α → Bytes} {l : List α} {n me k : ℕ} {old new : ℕ → Bytes}
    (h : l.map g = (List.range n).map (upTo me k old new)) (hk : k ≠ me) {a : α} (ha : g a = new k) :
    (l.set k a).map g = (List.range n).map (upTo me (k + 1) old new) :=
  cells_set h k a (by rw [ha, upTo, if_pos ⟨by omega, hk⟩]) fun j _ hj => if_congr (by omega) rfl rfl

/-! ## Small calls -/
theorem c_key : ext.KEY_BYTES.val = 1568 := by simp [ext.KEY_BYTES]
theorem c_ct : ext.CIPHERTEXT_BYTES.val = 1568 := by simp [ext.CIPHERTEXT_BYTES]
theorem full_vec (v : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice := rfl
theorem full_array {N : Usize} (a : Array U8 N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem le_cast (u : Usize) (h : u.val < 2 ^ 32) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 u)).val = le 4 u.val := by
  rw [u32_to_le, UScalar.cast_val_eq]; exact congrArg _ (Nat.mod_eq_of_lt h)
theorem link_place_spec (y : Linking) (me p : Usize) (hm : me.val = y.me) (h : y.me < y.n) (hp : p.val < y.n) (ne : p.val ≠ y.me) :
    links.place me p ⦃ r => r.val = y.peers.idxOf p.val ∧ r.val + 1 < y.n ⦄ := by
  have e : y.peers.idxOf p.val = _ := before_idx ne y.n hp
  unfold links.place
  split
  · rw [if_pos (by scalar_tac)] at e
    exact (spec_ok _).2 ⟨e.symm, by scalar_tac⟩
  · rw [if_neg (by scalar_tac)] at e
    step as ⟨r, hr⟩
    omega
theorem part_spec (y : Linking) (b : Slice U8) (i j : Usize) {w a len p : ℕ} (hi : i.val = w * y.peers.idxOf p + a) (hj : j.val = i.val + len)
    (hb : j.val ≤ b.val.length) : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨i, j⟩ b ⦃ s =>
      bytes s.val = y.part (bytes b.val) w a len p ∧ s.val.length = len ⦄ := by
  step as ⟨s, h1, h2⟩
  refine ⟨?_, by scalar_tac⟩
  rw [h1, List.slice, Linking.part, bytes_take, bytes_drop, hj, Nat.add_sub_cancel_left, hi]
theorem zeros (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) n ⦃ v =>
    Strings v.val ((List.range n.val).map fun _ => List.replicate 32 0) ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (array_clone _)) fun v hv => ?_
  unfold Strings
  rw [hv.1, List.map_replicate, List.map_const', List.length_range]
  rfl
theorem wipe_bytes {N : Usize} (a : Array U8 N) : Array.Insts.ZeroizeZeroize.zeroize
    (gyre_helped.zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a = ok (.repeat N 0#u8) := wipe_eq (fun _ => rfl) a

variable [Wide] [X : Streams] {O : Oracles} (hX : Plays X.toExt O) (y : Linking)
include hX
theorem short_parts (l : Slice U8) {m : Usize} {p : List (Slice U8)} {hp} {L P} (hl : l.val ≠ [] ∧ Small l.val) (e1 : bytes l.val = L)
    (e2 : parts p = P) (hs : ∀ s ∈ P, s.length ≤ 1568) :
    hash.short l (Array.make m p hp).to_slice ⦃ r => bytes r.val = ofFn (O.short L P) ⦄ := by
  have e : (Array.make m p hp).to_slice.val = p := (to_slice_val _).trans (made _ _ _)
  refine spec_mono (hX.short l _ ⟨hl, fun s h => ?_⟩) fun r h => by rw [h, e, e1, e2]
  have := hs (bytes s.val) (e2 ▸ List.mem_map_of_mem (e ▸ h))
  rw [bytes_length] at this
  unfold GyreHelped.Small
  omega
omit hX in
theorem named {n : Usize} {l : List U8} {h} (s : String) (e : bytes l = label s) (hn : n.val < 100) :
    ((Array.make n l h).to_slice.val ≠ [] ∧ Small (Array.make n l h).to_slice.val) ∧ bytes (Array.make n l h).to_slice.val = label s := by
  have e' : (Array.make n l h).to_slice.val = l := (to_slice_val _).trans (made _ _ _)
  have hl : (Array.make n l h).to_slice.val.length = n.val := by rw [to_slice_val]; exact (Array.make n l h).property
  refine ⟨⟨fun c => ?_, by unfold GyreHelped.Small; omega⟩, by rw [e', e]⟩
  rw [e'] at c
  simp [c, label] at e
theorem link_mac_spec (k run) (a b : Usize) (e e' c : Slice U8) (hr : bytes run.val = y.run) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32)
    (he : e.val.length ≤ 1568) (he' : e'.val.length ≤ 1568) (hc : c.val.length ≤ 1568) : links.link_mac k run (a, b) (e, e') c ⦃ r =>
      bytes r.val = y.mac O (bytes k.val) a.val b.val (bytes e.val) (bytes e'.val) (bytes c.val) ⦄ := by
  unfold links.link_mac
  simp only [Std.lift, bind_tc_ok]
  refine short_parts hX _ (named "link" rfl (by simp)).1 (named "link" rfl (by simp)).2 ?_ (by simp [← hr]; omega)
  simp only [parts, List.map_cons, List.map_nil, to_slice_val, hr, le_cast a ha, le_cast b hb]
theorem pair_key_spec (l : Slice U8) (run) (a b : Usize) (s t) (hl : l.val ≠ [] ∧ Small l.val) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    links.pair_key l run a b (s, t) ⦃ r =>
      bytes r.val = ofFn (O.short (bytes l.val) [bytes run.val, le 4 a.val, le 4 b.val, bytes s.val, bytes t.val]) ⦄ := by
  unfold links.pair_key
  simp only [Std.lift, bind_tc_ok]
  refine short_parts hX _ hl rfl ?_ (by simp)
  simp only [parts, List.map_cons, List.map_nil, to_slice_val, le_cast a ha, le_cast b hb]
theorem ordered_spec (l : Slice U8) (s : String) (run) (me p : Usize) (a b) (hl : l.val ≠ [] ∧ Small l.val) (hs : bytes l.val = label s)
    (hr : bytes run.val = y.run) (hm : me.val = y.me) (h1 : me.val < 2 ^ 32) (h2 : p.val < 2 ^ 32) :
    links.ordered l run (me, p) a b ⦃ r => bytes r.val = y.ordered O s p.val (bytes a.val) (bytes b.val) ⦄ := by
  unfold Linking.ordered
  show (if me < p then links.pair_key l run me p (a, b) else links.pair_key l run p me (b, a)) ⦃ _ ⦄
  split
  · rename_i c
    have c : y.me < p.val := by scalar_tac
    refine spec_mono (pair_key_spec hX l run me p a b hl h1 h2) fun r h => ?_
    rw [h, hs, hr, hm, if_pos c, if_pos c, min_eq_left c.le, max_eq_right c.le]
  · rename_i c
    have c : ¬ y.me < p.val := by scalar_tac
    refine spec_mono (pair_key_spec hX l run p me b a hl h2 h1) fun r h => ?_
    rw [h, hs, hr, hm, if_neg c, if_neg c, min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]
theorem coin_spec (x : links.Linking) (pass : U8) (q : Usize) (e : Bytes) (h1 : bytes x.coins.val = y.coins) (h2 : bytes x.own.val = y.own)
    (hq : q.val < 2 ^ 32) (hl : q.val < (if pass = 0#u8 then x.keys else x.fresh_keys).val.length)
    (he : bytes (if pass = 0#u8 then x.keys else x.fresh_keys).val[q.val]!.val = e) (hs : e.length ≤ 1568) :
    x.coin pass q ⦃ r => bytes r.val = ofFn (O.short (label "link-coins") [y.coins, y.own, e, [byte pass], le 4 q.val]) ⦄ := by
  have fin (v : alloc.vec.Vec U8) (hv : bytes v.val = e) : hash.short (Array.to_slice (Array.make 22#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8, 101#u8, 100#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8])) (Array.to_slice (Array.make 5#usize [x.coins.to_slice, x.own.to_slice, v.deref,
        Array.to_slice (Array.make 1#usize [pass]), (core.num.U32.to_le_bytes (UScalar.cast .U32 q)).to_slice])) ⦃ r =>
      bytes r.val = ofFn (O.short (label "link-coins") [y.coins, y.own, e, [byte pass], le 4 q.val]) ⦄ := by
    refine short_parts hX _ (named "link-coins" rfl (by simp)).1 (named "link-coins" rfl (by simp)).2 ?_ (by simp [← h1, ← h2, hs])
    simp only [parts, List.map_cons, List.map_nil, to_slice_val, h1, h2, le_cast q hq, deref_val, hv]
    rw [made]
    rfl
  unfold links.Linking.coin
  simp only [Std.lift, full_array, alloc.vec.Vec.index_slice_index]
  split <;> rename_i c <;> simp only [c, if_true, if_false] at hl he
  · step with vec_get x.keys q hl as ⟨v, hv⟩
    exact fin v (hv ▸ he)
  · step with vec_get x.fresh_keys q hl as ⟨v, hv⟩
    exact fin v (hv ▸ he)
end Refine.GyreHelpedBatch
