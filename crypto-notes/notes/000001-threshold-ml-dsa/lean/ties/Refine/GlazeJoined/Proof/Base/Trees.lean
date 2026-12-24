import Refine.GlazeJoined.Proof.Base.Hash
import Refine.Glaze.Proof.Tree
/-! # Trees of sums and of leaves -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

namespace Base
theorem up_iter (node : Bytes → Bytes → Bytes) (l : List Bytes) (d : ℕ) (h : l.length = 2 ^ d) (j : ℕ) (hj : j ≤ d) :
    ((up node)^[j] l).length = 2 ^ (d - j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', up, List.length_map, List.length_range, ih (by omega), show d - j = d - (j + 1) + 1 by omega, pow_succ]; omega
def filled (n : ℕ) (x : List Bytes) : List Bytes := x ++ .replicate (2 ^ Glaze.depth x.length - x.length) (zeros n)
theorem filled_length (n : ℕ) (x : List Bytes) : (filled n x).length = 2 ^ Glaze.depth x.length := by
  have := Glaze.le_pow_depth x.length
  simp only [filled, List.length_append, List.length_replicate]; omega
theorem map_at {α β : Type} [Inhabited β] (f : α → β) (l : List α) (i : ℕ) (h : i < l.length) : (l.map f)[i]! = f l[i] := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
/-- The leaves with zero digests after them, up to a power of two. -/
theorem fill_spec (w64 : Words64) (f : Digest → Bytes) (n : ℕ) (hf : f (Array.repeat 64#usize 0#u8) = zeros n) (x : Slice Digest) (h : x.length ≤ 2 ^ 16)
    {γ : Type} (k : alloc.vec.Vec Digest → Result γ) (post : γ → Prop) (hk : ∀ v, v.val.map f = filled n (x.val.map f) → k v ⦃ post ⦄) :
    (do let level ← alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize core.clone.CloneU8) x
        let i1 ← blocks.depth x.len
        let i2 ← 1#usize <<< i1
        let level1 ← alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8) level i2 (Array.repeat 64#usize 0#u8)
        k level1) ⦃ post ⦄ := by
  have nb : System.Platform.numBits = 64 := w64
  step with alloc.slice.Slice.to_vec_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) x (fun y _ => array_clone y) as ⟨l0, e0⟩
  unfold blocks.depth
  step with Glaze.depth_spec w64 x.len (by scalar_tac) as ⟨d, hd, hd'⟩
  step as ⟨w, ew⟩
  have ew : w.val = 2 ^ Glaze.depth x.val.length := by
    rw [ew, Nat.one_shiftLeft, hd, Usize.size, Usize.numBits, UScalarTy.numBits, nb]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by rw [← hd]; omega))
  step with alloc.vec.Vec.resize_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) l0 w _ (array_clone _) as ⟨l1, e1⟩
  refine hk _ ?_
  have := Glaze.le_pow_depth x.val.length
  have v0 : l0.val = x.val := by rw [e0]; rfl
  rw [e1, v0, filled, List.length_map, List.resize, if_pos (by omega), List.take_of_length_le (by omega), ew, List.map_append, List.map_replicate, hf]
theorem sum_up (last : alloc.vec.Vec Digest) (n : Usize) (hn : n.val = last.val.length / 2) (next) (h0 : next.val = []) :
    wire.sum_tree_loop0_loop0 ⟨0#usize, n⟩ last next ⦃ v => strs v.val = up (sumNode cshake) (strs last.val) ⦄ := by
  unfold wire.sum_tree_loop0_loop0
  refine index_loop _ (fun k v => strs v.val = (List.range k).map fun i =>
    sumNode cshake (strs last.val)[2 * i]! (strs last.val)[2 * i + 1]!) _ _ _ _ (by simp) (by simp [h0, strs]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa [strs] using congrArg List.length hv
    simp only [wire.sum_tree_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩; step as ⟨a, ha⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨b, hb⟩
    step with sum_node_spec a b as ⟨c, hc⟩
    step as ⟨v1, h1⟩
    refine ⟨v1, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hv, h1, List.map_singleton, Glaze.strs_index _ _ (by omega), Glaze.strs_index _ _ (by omega)]
    simp [strs, hc, ha, hb, e1, e2, e3]
  · intro it it' v e hv
    simp only [wire.sum_tree_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨v, rfl, by rw [hv, hn]; simp [up, strs]⟩
theorem one_lt {d j : ℕ} (hj : j ≤ d) : 1 < 2 ^ (d - j) ↔ j < d :=
  ⟨fun c => by by_contra z; rw [show d - j = 0 by omega] at c; omega, fun c => Nat.one_lt_two_pow (by omega)⟩
end Base
open Base

theorem sum_tree_spec (w64 : Words64) (x : Slice Digest) (h : x.length ≤ 2 ^ 16) :
    wire.sum_tree x ⦃ r => r.val.map (strs ·.val) = levels (sumNode cshake) 64 (strs x.val) ⦄ := by
  have hm := w64.max
  unfold wire.sum_tree
  refine fill_spec w64 (bytes ·.val) 64 (by simp [zeros, bytes]; rfl) x h _ _ fun v hv => ?_
  set L := filled 64 (strs x.val); set d := Glaze.depth (strs x.val).length
  have hd : d ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by simpa [strs] using h)
  have hL : L.length = 2 ^ d := filled_length ..
  refine spec_bind (Pₘ := fun r => strs r.1.val = (up (sumNode cshake))^[d] L ∧
    r.2.val.map (strs ·.val) = (List.range d).map fun j => (up (sumNode cshake))^[j] L) ?_ ?_
  · unfold wire.sum_tree_loop0
    refine loop.spec_decr_nat (fun s => d - s.2.val.length) (fun s => ∃ j ≤ d, strs s.1.val = (up (sumNode cshake))^[j] L ∧
      s.2.val.map (strs ·.val) = (List.range j).map fun j => (up (sumNode cshake))^[j] L) _ _ _ ?_ ⟨0, by simp, by exact hv, by simp⟩
    rintro ⟨a, ls⟩ ⟨j, hj, top, hs⟩
    dsimp only at top hs ⊢
    have hl : ls.val.length = j := by simpa using congrArg List.length hs
    have tl : a.val.length = 2 ^ (d - j) := by rw [← up_iter _ L d hL j hj, ← top]; simp [strs]
    unfold wire.sum_tree_loop0.body
    dsimp only
    split
    · have hj' : j < d := (one_lt hj).1 (by rw [← tl]; scalar_tac)
      step as ⟨i2, e2⟩; step as ⟨i4, e4⟩
      step with sum_up a i4 (by simpa using e4) (alloc.vec.Vec.with_capacity _ i2) rfl as ⟨nx, hn⟩
      step as ⟨v1, h1⟩
      refine ⟨⟨j + 1, hj', by rw [hn, top, Function.iterate_succ_apply'], ?_⟩, by rw [h1]; simp; omega⟩
      rw [h1, List.map_append, hs, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, top]
    · have : ¬ j < d := fun c => by have := (one_lt hj).2 c; rw [← tl] at this; scalar_tac
      obtain rfl : j = d := by omega
      exact (spec_ok _).2 ⟨top, hs⟩
  · rintro ⟨a, ls⟩ ⟨top, hs⟩
    dsimp only at top hs ⊢
    have hl : ls.val.length = d := by simpa using congrArg List.length hs
    step as ⟨r, hr⟩
    rw [hr, List.map_append, hs, List.map_singleton, top, levels, List.range_succ, List.map_append]; rfl
theorem sum_root_spec (leaf : Digest) (k : Usize) (path : Slice Digest) :
    wire.sum_root leaf k path ⦃ r => bytes r.val = climb (sumNode cshake) (bytes leaf.val) k.val (strs path.val) ⦄ := by
  unfold wire.sum_root wire.sum_root_loop climb
  refine index_loop _ (fun j s => (bytes s.1.val, s.2.val) = (strs (path.val.take j)).foldl
    (fun (h, j) s => (if j % 2 = 0 then sumNode cshake h s else sumNode cshake s h, j / 2)) (bytes leaf.val, k.val)) _ _ _ _ (by simp) (by simp [strs]) ?_ ?_
  · rintro j it it' ⟨x, a⟩ hj e hy
    have hj : j.val < path.val.length := by simpa using hj
    simp only [wire.sum_root_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    refine spec_bind (Pₘ := fun h => bytes h.val = if a.val % 2 = 0 then sumNode cshake (bytes x.val) (bytes path.val[j.val].val)
      else sumNode cshake (bytes path.val[j.val].val) (bytes x.val)) ?_ fun h hh => ?_
    · split
      · rw [if_pos (by scalar_tac)]; step as ⟨y, hy⟩; exact hy ▸ sum_node_spec x y
      · rw [if_neg (by scalar_tac)]; step as ⟨y, hy⟩; exact hy ▸ sum_node_spec y x
    · step as ⟨a1, h1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hj, strs, List.map_append, List.foldl_append, ← strs, ← hy, hh, h1]; rfl
  · rintro it it' ⟨x, a⟩ e hy
    simp only [wire.sum_root_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using congrArg Prod.fst hy⟩

variable (n : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 64) (c : Slice U8) (hc : c.length < 2 ^ 32)
include hn hc
theorem Base.pair_spec (s : Slice U8) (l : String) (hs : bytes s.val = Glaze.label l) (h0 : Glaze.label l ≠ []) (hl : s.length < 2 ^ 30) (a b : Digest) :
    blocks.pair s n c a b ⦃ r => Padded r (short cshake n.val l (Fips204.Keccak.encodeString (bytes c.val) ++ used n.val a ++ used n.val b)) ⦄ := by
  unfold blocks.pair
  step with Glaze.Argument.labelled_after s l hs h0 hl as ⟨x, hx⟩
  step with Glaze.Argument.after_string x c hx hc as ⟨x1, h1⟩
  step as ⟨u, u1, u2⟩
  step with Glaze.Argument.after_absorb x1 u h1 as ⟨x2, h2⟩
  step as ⟨v, v1, v2⟩
  step with Glaze.Argument.after_absorb x2 v h2 as ⟨x3, h3⟩
  step with Glaze.Argument.after_finish x3 h3 as ⟨t, ht⟩
  rw [Glaze.Argument.head_of u1, Glaze.Argument.head_of v1, List.nil_append] at ht
  step as ⟨o, back, o1, o2, o3⟩
  step with Mldsa.squeeze_spec t o ht as ⟨t', y, g1, g2, g3⟩
  have ly : y.val.length = n.val := by scalar_tac
  rw [Padded, o3, Glaze.Argument.setSlice_zero _ _ (by simp; omega), bytes_append, g2, ly, Glaze.Argument.zeros_drop, short, Glaze.Argument.read_length]
  congr 2 <;> scalar_tac
theorem node_spec (a b : Digest) : blocks.node n c a b ⦃ r => Padded r (blockNode cshake n.val (bytes c.val) (used n.val a) (used n.val b)) ⦄ := by
  unfold blocks.node
  simp only [lift, bind_tc_ok]
  exact pair_spec n hn c hc _ "glaze-joined/block" (by rw [to_slice_val]; decide) (by decide) (by simp) a b
theorem Base.parent_spec (a b : Digest) : blocks.parent n c a b ⦃ r => used n.val r = leafNode cshake n.val (bytes c.val) (used n.val a) (used n.val b) ⦄ := by
  unfold blocks.parent
  simp only [lift, bind_tc_ok]
  refine spec_mono (pair_spec n hn c hc _ "glaze-joined/leaf-tree" (by rw [to_slice_val]; decide) (by decide) (by simp) a b) fun r hr => ?_
  rw [used, hr]; exact List.take_left' (Glaze.Argument.read_length ..)
theorem climb_spec (leaf : Digest) (i : Usize) (path : Slice Digest) : blocks.climb n c leaf i path ⦃ r =>
    used n.val r = climb (leafNode cshake n.val (bytes c.val)) (used n.val leaf) i.val (path.val.map (used n.val)) ⦄ := by
  unfold blocks.climb blocks.climb_loop climb
  generalize hN : leafNode cshake n.val (bytes c.val) = node
  refine index_loop _ (fun j s => (used n.val s.1, s.2.val) = ((path.val.take j).map (used n.val)).foldl
    (fun (h, j) s => (if j % 2 = 0 then node h s else node s h, j / 2)) (used n.val leaf, i.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨x, a⟩ hj e hy
    have hj : j.val < path.val.length := by simpa using hj
    simp only [blocks.climb_loop.body, e, bind_tc_ok]
    step as ⟨m, hm⟩
    refine spec_bind (Pₘ := fun h => used n.val h = if a.val % 2 = 0 then node (used n.val x) (used n.val path.val[j.val])
      else node (used n.val path.val[j.val]) (used n.val x)) ?_ fun h hh => ?_
    · split
      · rw [if_pos (by scalar_tac)]; step as ⟨y, hy⟩; exact hy ▸ hN ▸ parent_spec n hn c hc x y
      · rw [if_neg (by scalar_tac)]; step as ⟨y, hy⟩; exact hy ▸ hN ▸ parent_spec n hn c hc y x
    · step as ⟨a1, h1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hj, List.map_append, List.foldl_append, ← hy, hh, h1]; rfl
  · rintro it it' ⟨x, a⟩ e hy
    simp only [blocks.climb_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using congrArg Prod.fst hy⟩
theorem Base.leaf_up (last : alloc.vec.Vec Digest) (m : Usize) (hm : m.val = last.val.length / 2) (next) (h0 : next.val = []) :
    blocks.root_and_path_loop0_loop0 ⟨0#usize, m⟩ n c last next ⦃ v =>
      v.val.map (used n.val) = up (leafNode cshake n.val (bytes c.val)) (last.val.map (used n.val)) ⦄ := by
  unfold blocks.root_and_path_loop0_loop0
  refine index_loop _ (fun k v => v.val.map (used n.val) = (List.range k).map fun i => leafNode cshake n.val (bytes c.val)
    (last.val.map (used n.val))[2 * i]! (last.val.map (used n.val))[2 * i + 1]!) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [blocks.root_and_path_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩; step as ⟨a, ha⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨b, hb⟩
    step with parent_spec n hn c hc a b as ⟨y, hy⟩
    step as ⟨v1, h1⟩
    refine ⟨v1, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hv, h1, List.map_singleton, map_at _ _ _ (by omega), map_at _ _ _ (by omega)]
    simp [hy, ha, hb, e1, e2, e3]
  · intro it it' v e hv
    simp only [blocks.root_and_path_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨v, rfl, by rw [hv, hm]; simp [up]⟩
theorem root_and_path_spec (w64 : Words64) (x : Slice Digest) (i : Usize) (h : i.val < x.length ∧ x.length ≤ 2 ^ 16) :
    let lv := levels (leafNode cshake n.val (bytes c.val)) n.val (x.val.map (used n.val))
    blocks.root_and_path n c x i ⦃ r => used n.val r.1 = Glaze.root lv ∧ r.2.val.map (used n.val) = Glaze.path lv i.val ∧ r.2.length = Glaze.depth x.length ⦄ := by
  intro lv
  have hm := w64.max
  unfold blocks.root_and_path
  refine fill_spec w64 (used n.val) n.val (by rw [used, Array.repeat_val, bytes, List.map_replicate, List.take_replicate, Nat.min_eq_left (b := (64#usize).val) hn.2]; rfl) x h.2 _ _ fun v hv => ?_
  set node := leafNode cshake n.val (bytes c.val); set L := filled n.val (x.val.map (used n.val)); set d := Glaze.depth (x.val.map (used n.val)).length
  have ed : d = Glaze.depth x.length := by simp [d]
  have hd : d ≤ 16 := ed ▸ (Nat.clog_le_iff_le_pow (by norm_num)).2 h.2
  have hL : L.length = 2 ^ d := filled_length ..
  have hi : i.val < 2 ^ d := ed ▸ h.1.trans_le (Glaze.le_pow_depth _)
  have ll : lv.length = d + 1 := by simp [lv, levels, d]
  have lj (j : ℕ) (hj : j ≤ d) : lv[j]! = (up node)^[j] L := by
    rw [getElem!_pos _ _ (by omega)]; simp only [lv, levels, List.getElem_map, List.getElem_range]; rfl
  refine spec_bind (Pₘ := fun r => r.1.val.map (used n.val) = (up node)^[d] L ∧
    r.2.val.map (used n.val) = (List.range d).map fun j => ((up node)^[j] L)[(i.val / 2 ^ j) ^^^ 1]!) ?_ ?_
  · unfold blocks.root_and_path_loop0
    refine loop.spec_decr_nat (fun s => d - s.2.1.val.length) (fun s => ∃ j ≤ d, s.1.val.map (used n.val) = (up node)^[j] L ∧ s.2.2.val = i.val / 2 ^ j ∧
      s.2.1.val.map (used n.val) = (List.range j).map fun j => ((up node)^[j] L)[(i.val / 2 ^ j) ^^^ 1]!) _ _ _ ?_ ⟨0, by simp, by exact hv, by simp, by simp⟩
    rintro ⟨a, p, t⟩ ⟨j, hj, top, ht, hs⟩
    dsimp only at top ht hs ⊢
    have hl : p.val.length = j := by simpa using congrArg List.length hs
    have tl : a.val.length = 2 ^ (d - j) := by rw [← up_iter _ L d hL j hj, ← top]; simp
    unfold blocks.root_and_path_loop0.body
    dsimp only
    split
    · have hj' : j < d := (one_lt hj).1 (by rw [← tl]; scalar_tac)
      have b : t.val < 2 ^ (d - j) := by rw [ht, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]; exact hi
      step as ⟨u, hu⟩
      have eu : u.val = t.val ^^^ 1 := by rw [hu, UScalar.val_xor]; rfl
      have bu : u.val < a.val.length := by rw [eu, tl]; exact Nat.xor_lt_two_pow b ((one_lt hj).2 hj')
      step as ⟨y, hy⟩; step as ⟨p1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i4, e4⟩
      step with leaf_up n hn c hc a i4 (by simpa using e4) (alloc.vec.Vec.with_capacity _ i2) rfl as ⟨nx, hnx⟩
      step as ⟨t1, et⟩
      refine ⟨⟨j + 1, hj', by rw [hnx, top, Function.iterate_succ_apply'], by rw [et, ht, Nat.div_div_eq_div_mul, pow_succ], ?_⟩, by rw [e1]; simp; omega⟩
      rw [e1, List.map_append, hs, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ← top, ← ht, ← eu, map_at _ _ _ bu, hy]
    · have : ¬ j < d := fun c => by have := (one_lt hj).2 c; rw [← tl] at this; scalar_tac
      obtain rfl : j = d := by omega
      exact (spec_ok _).2 ⟨top, hs⟩
  · rintro ⟨a, p⟩ ⟨top, hs⟩
    dsimp only at top hs ⊢
    have tl : a.val.length = 1 := by rw [← List.length_map (used n.val), top, up_iter _ L d hL d le_rfl]; simp
    step as ⟨r, hr⟩
    refine ⟨?_, ?_, by rw [← ed]; simpa using congrArg List.length hs⟩
    · rw [Glaze.root, ll, Nat.add_sub_cancel, lj d le_rfl, ← top, map_at _ _ _ (by omega), hr]
    · rw [hs, Glaze.path, ll, Nat.add_sub_cancel]
      exact List.map_congr_left fun j hj => by rw [lj j (List.mem_range.1 hj).le]

end Refine.GlazeJoined
