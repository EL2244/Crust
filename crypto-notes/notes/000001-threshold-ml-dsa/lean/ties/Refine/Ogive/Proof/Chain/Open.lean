import Refine.Ogive.Proof.Chain.Hashes
import Refine.Ogive.Proof.Chain.Tools
import Refine.Ogive.Proof.Lists.Hashes
/-! # The test of the coin and the start of a chain -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext] {φ : Fns}

omit X in
theorem full {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
omit X in
theorem full_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok (a.to_slice, fun o => a.from_slice o) := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
omit X in
theorem four {τ : Terms} (h : τ.form ≠ .three) {S : ℕ} (hS : τ.Serves S) :
    (τ.places S).length = 4 ∧ ∀ i ∈ τ.places S, 1 ≤ i ∧ i ≤ 16 := by
  have := hS.2.1
  rw [Terms.width, if_neg h, size] at this
  rw [Terms.places, if_neg h]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [List.length_append, ← this, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter,
      List.length_eq_countP_add_countP (fun i => decide (has τ.team i))]
    simp
  · have : i ∈ members S := by rcases List.mem_append.1 hi with k | k <;> exact (List.mem_filter.1 k).1
    have := (List.mem_filter.1 this).1
    simp only [List.mem_range'_1] at this; omega
theorem word_at (v : alloc.vec.Vec U16) {l : List ℕ} (h : nats v.val = l) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) v i ⦃ x => x.val = l[i.val]! ⦄ := by
  subst h
  have hi : i.val < v.val.length := by simpa using hi
  refine spec_mono (vec_index v i hi) fun x hx => ?_
  rw [hx]; simp [nats, hi]
theorem only_at (i : U16) (h : 1 ≤ i.val ∧ i.val ≤ 16) : sets.only i ⦃ r => r.val = single i.val ⦄ := by
  unfold sets.only
  step as ⟨j, hj⟩
  step as ⟨r, hr⟩
  have : 2 ^ j.val < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [hr, single, ← hj, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega)
theorem xor_into {N : Usize} (a w : Array U8 N) :
    wipe.xor a.to_slice w.to_slice ⦃ s => bytes (a.from_slice s).val = xor (bytes a.val) (bytes w.val) ⦄ :=
  spec_mono (xor_spec _ _ (by simp)) fun s hs => by
    rw [Array.from_slice_val _ _ (by simpa using hs.1), hs.2, to_slice_val, to_slice_val]

variable (hX : Computes φ) {xg : group.Group} {g : Group} (hg : IsGroup xg g) {own : link.Link} {G : Link} (hG : IsLink own G)
  {v : alloc.vec.Vec U16} {places : List ℕ} (hv : nats v.val = places) (h4 : places.length = 4) (first : Usize)
  (hf : first.val = 0 ∨ first.val = 2)
include hX hg hG hv h4 hf
theorem far_loop (d1 : Array U8 64#usize) (c : chain.Chain) (hc : c.far.val = []) (a : Array U8 32#usize) :
    chain.open_chain_loop0 xg { start := 0#usize, «end» := 2#usize } v d1 c own first a ⦃ c' a' =>
      let L (m : ℕ) := G.H φ "link" [le 2 places[2 - first.val + m]!] 32
      c'.ch = c.ch ∧ c'.places = c.places ∧ c'.far.val.map (bytes ·.val) = [L 0, L 1] ∧
      bytes a'.val = xor (xor (bytes a.val) (across φ g.τ.form (L 0) (bytes d1.val))) (across φ g.τ.form (L 1) (bytes d1.val)) ⦄ := by
  unfold chain.open_chain_loop0
  refine index_loop _ (fun k (s : chain.Chain × Array U8 32#usize) =>
    let L (m : ℕ) := G.H φ "link" [le 2 places[2 - first.val + m]!] 32
    s.1.ch = c.ch ∧ s.1.places = c.places ∧ s.1.far.val.map (bytes ·.val) = upTo k L ∧
      bytes s.2.val = (upTo k L).foldl (fun y z => xor y (across φ g.τ.form z (bytes d1.val))) (bytes a.val)) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp [hc, upTo], rfl⟩ ?_ ?_
  · rintro i it it' ⟨c', a'⟩ hi e ⟨h1, h2, h3, h5⟩
    have hi : i.val < 2 := hi
    have hl : c'.far.val.length = i.val := by simpa using congrArg List.length h3
    unfold chain.open_chain_loop0.body
    simp only [e, bind_tc_ok, lift, full, full_mut]
    have e2 : (first ^^^ 2#usize).val = 2 - first.val := by
      rw [UScalar.val_xor]; rcases hf with k | k <;> rw [k] <;> rfl
    refine spec_bind (stream_lit hX hG "link") fun _ h => spec_bind (uadd _ _ (by omega)) fun j hj => ?_
    refine spec_bind (word_at v hv j (by omega)) fun p hp => spec_bind (word_spec hX h _) fun _ h =>
      spec_bind (secret_spec hX h _) fun w hw => spec_bind (alloc.vec.Vec.push_spec _ _ (by have := usize_big; omega)) fun f' hf' =>
      spec_bind (vec_index f' i (by simp [hf', hl])) fun w' hw' => spec_bind (across_spec hX _ _ _) fun u hu =>
      spec_bind (xor_into a' u) fun s hs => (spec_ok _).2 ⟨_, rfl, h1, h2, ?_, ?_⟩
    · simp only [hf', List.map_append, h3, upTo_succ, List.map_cons, List.map_nil, hw, hp, hj, e2]; rfl
    · have : w' = w := by rw [hw', hf', ← hl]; simp
      simp only [hs, upTo_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← h5, hu, this, hw, hp, hj, e2, hg.terms.form]; rfl
  · rintro it it' ⟨c', a'⟩ e h
    unfold chain.open_chain_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem mate_loop (d : Array U8 64#usize) (w : alloc.vec.Vec U8) (hw : w.val = []) :
    chain.open_chain_loop1 { start := 0#usize, «end» := 2#usize } v d own first w ⦃ r => bytes r.val =
      G.H φ "mate" [bytes d.val, le 2 places[first.val]!] 32 ++ G.H φ "mate" [bytes d.val, le 2 places[first.val + 1]!] 32 ⦄ := by
  unfold chain.open_chain_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) =>
    bytes s.val = (upTo k fun m => G.H φ "mate" [bytes d.val, le 2 places[first.val + m]!] 32).flatten ∧ s.val.length = 32 * k)
    _ _ _ _ (by simp) ⟨by simp [hw, upTo], by simp [hw]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < 2 := hi
    unfold chain.open_chain_loop1.body
    simp only [e, bind_tc_ok, lift, full]
    refine spec_bind (stream_lit hX hG "mate") fun _ h => spec_bind (part_spec hX h _) fun _ h => spec_bind (uadd _ _ (by omega)) fun j hj => ?_
    refine spec_bind (word_at v hv j (by omega)) fun p hp => spec_bind (word_spec hX h _) fun _ h =>
      spec_bind (secret_spec hX h _) fun u hu => spec_bind (extend_spec _ _ (by have := usize_big; simp; omega)) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, ?_, by simp [hs', h2]; omega⟩
    simp only [hs', bytes_append, h1, upTo_succ, List.flatten_append, to_slice_val, hu, hp, hj, List.flatten_cons, List.flatten_nil,
      List.append_nil]; rfl
  · rintro it it' s e h
    unfold chain.open_chain_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h.1]; simp [upTo, List.range_succ]⟩
omit hG hv h4 hf in
theorem start_loop (d : Array U8 64#usize) (c : chain.Chain) {a b : Bytes} (hc : c.far.val.map (bytes ·.val) = [a, b])
    (w : alloc.vec.Vec U8) (hw : w.val.length = 64) :
    chain.open_chain_loop2 xg { start := 0#usize, «end» := 2#usize } d c w ⦃ c' r => c' = c ∧ bytes r.val =
      bytes w.val ++ chainStart φ g a (bytes d.val) ++ chainStart φ g b (bytes d.val) ⦄ := by
  have hl : c.far.val.length = 2 := by simpa using congrArg List.length hc
  unfold chain.open_chain_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) =>
    bytes s.val = bytes w.val ++ (upTo k fun m => chainStart φ g [a, b][m]! (bytes d.val)).flatten ∧ s.val.length = 64 + 32 * k)
    _ _ _ _ (by simp) ⟨by simp [upTo], by simp [hw]⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < 2 := hi
    unfold chain.open_chain_loop2.body
    simp only [e, bind_tc_ok, full]
    refine spec_bind (vec_index c.far i (by omega)) fun k hk => spec_bind (chain_start_spec hX _ _ _) fun u hu =>
      spec_bind (extend_spec _ _ (by have := usize_big; simp; omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_, by simp [hs', h2]; omega⟩
    have : bytes k.val = [a, b][i.val]! := by rw [← hc, hk]; simp [hl, hi]
    simp only [hs', bytes_append, h1, upTo_succ, List.flatten_append, to_slice_val, hu, this, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc, hg.terms.form]; rfl
  · rintro it it' s e h
    unfold chain.open_chain_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [h.1]; simp [upTo, List.range_succ]⟩
end Refine.Ogive.Chain
