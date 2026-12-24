import Refine.AllLive.Proof.Links
/-! # Ranges of slices and vectors, and one call of the sampler on a stream -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open Refine.Gauss (flat IsShape Block)

section
variable {T : Type}
theorem slice_range (s : Slice T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩
      ⦃ y => y.val = (s.val.drop a.val).take (b.val - a.val) ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s h hb) fun _ h => h.1
theorem vec_range (v : alloc.vec.Vec T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
      ⦃ y => y.val = (v.val.drop a.val).take (b.val - a.val) ⦄ := slice_range v.slice a b h hb
theorem vec_range_mut (v : alloc.vec.Vec T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
      ⦃ y back => y.val = (v.val.drop a.val).take (b.val - a.val) ∧
        ∀ z : Slice T, z.val.length = b.val - a.val → (back z).val = v.val.take a.val ++ z.val ++ v.val.drop b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice h hb) ?_
  rintro ⟨y, back⟩ ⟨h1, -, h2⟩
  refine (spec_ok _).2 ⟨h1, fun z hz => ?_⟩
  show (back z).val = _
  have e : min z.val.length (v.val.length - a.val) = z.val.length := by omega
  rw [h2 z, Slice.setSlice!, Slice.from_val, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - a.val)) _ ++
    List.drop (a.val + min z.val.length (v.val.length - a.val)) v.val = _
  rw [e, List.take_length, show a.val + z.val.length = b.val by omega]
variable [Inhabited T]
theorem range_get (l : List T) (a n j : ℕ) (h : j < n) : ((l.drop a).take n)[j]! = l[a + j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h, List.getElem?_drop]
theorem drop_get (l : List T) (a j : ℕ) : (l.drop a)[j]! = l[a + j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem splice_get (l z : List T) {a b : ℕ} (hz : a + z.length = b) (hb : b ≤ l.length) (j : ℕ) :
    (l.take a ++ z ++ l.drop b)[j]! = if a ≤ j ∧ j < b then z[j - a]! else l[j]! := by
  have la : (l.take a).length = a := by rw [List.length_take]; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_append, la, List.getElem?_take, List.getElem?_drop]
  split_ifs with c1 c2 c3 c4 c5 <;> first | rfl | omega | (congr 2; omega)
end

theorem whole_none {n : ℕ} {x : Fin n → Option Pair} (h : ¬ ∀ k, (x k).isSome) : AllLive.whole x = none := if_neg h
theorem whole_some {n : ℕ} {x : Fin n → Option Pair} (h : ∀ k, (x k).isSome) :
    AllLive.whole x = some fun k => (x k).getD 0 := if_pos h
/-- One call of the sampler on the first 320 blocks of a stream. -/
theorem sample_stream {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ} (h : IsShape s v₁ v₂ 5 6) (bl : Slice Block) (o : Stream)
    (hb : bl.val.map (fun b => bytes b.val) = blocks o 320) (one two : Slice SignedPoly) (h1 : one.val.length = 5)
    (h2 : two.val.length = 6) : gauss.Shape.sample s bl one two ⦃ good one' two' =>
      one'.val.length = 5 ∧ two'.val.length = 6 ∧ Rime.gaussianSample v₁ v₂ (fun m => o.cut (136 * m.val) 136) =
        (if good then some (flat 5 one'.val, flat 6 two'.val) else none) ∧
      (∀ j, |flat 5 one'.val j| ≤ 2 ^ 21) ∧ ∀ j, |flat 6 two'.val j| ≤ 2 ^ 21 ⦄ := by
  have hl : bl.val.length = 320 := by
    have k := congrArg List.length hb
    rwa [blocks, List.length_map, List.length_map, List.length_range] at k
  have e : Refine.Gauss.strings bl.val = fun m => o.cut (136 * m.val) 136 := by
    funext m
    have hm : m.val < bl.val.length := by rw [hl]; exact m.isLt
    have k := congrArg (·[m.val]?) hb
    simp only [blocks, List.getElem?_map, List.getElem?_range m.isLt, Option.map_some,
      List.getElem?_eq_getElem hm, Option.some.injEq] at k
    rw [Refine.Gauss.strings, getElem!_pos bl.val m.val hm, Rust.fixed, k, fix_ofFn]
  refine spec_mono (Refine.Gauss.sample_spec h bl one two hl h1 h2) ?_
  rintro ⟨good, one', two'⟩ d
  refine ⟨d.lengths.1, d.lengths.2, e ▸ Refine.Gauss.agrees _ _ _ _ _ _ d, fun j => ?_, fun j => ?_⟩
  · exact (d.one_le.2 _ (by have := j.isLt; omega) _ (by omega)).trans (by exact_mod_cast d.one_le.1.le)
  · exact (d.two_le.2 _ (by have := j.isLt; omega) _ (by omega)).trans (by exact_mod_cast d.two_le.1.le)
end AllLive.Tie
