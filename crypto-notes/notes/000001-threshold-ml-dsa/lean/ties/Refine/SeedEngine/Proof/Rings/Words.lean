import Refine.SeedEngine.Proof.Rings.TermClaims
import Refine.SeedEngine.Proof.Plan
/-! # The words of a vector, and loops that change each word once -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit

theorem words_eq {l : List store.Data} {w : ℕ} (h : w < l.length) : wideOf l[w] = words l w := by
  unfold words
  rw [List.getElem?_eq_getElem h]
  cases l[w] <;> rfl
theorem words_one (d : store.Data) : words [d] 0 = wideOf d := (words_eq (l := [d]) (by simp)).symm
/-- The words of a wire, as the code reads them. -/
theorem words_at {β : Type} (s : store.Store) (w : Wire) (h : w.val < s.points.val.length) {f : Slice U64 → Result β} {post : β → Prop}
    (hf : ∀ v : Slice U64, v.val = words s.points.val w.val → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s w; let v ← store.Data.wide d; f v) ⦃ post ⦄ :=
  spec_bind (point_spec s w h) fun d e => spec_bind (wide_spec d) fun v e' => hf v (by rw [e', e, words_eq h])
theorem product_wires {f : Form} {t : ℕ} (ht : t < f.products.val.length) :
    f.products.val[t].1.val ∈ formWires f ∧ f.products.val[t].2.val ∈ formWires f :=
  ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem ht, by simp⟩),
    List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem ht, by simp⟩)⟩
theorem linear_wire {f : Form} {a : Wire} (h : f.linear = some a) : a.val ∈ formWires f := List.mem_append_right _ (by simp [h])

/-- A loop that writes word i at turn i from its first value. -/
theorem word_loop {σ : Type} (val : σ → List U64) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (Q : ℕ → U64 → Prop) (n : Usize) (v : σ)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (val x).length = (val v).length →
      (val x)[i.val]! = (val v)[i.val]! → body (it, x) ⦃ r => ∃ u y, Q i.val u ∧ r = cont (it', y) ∧ val y = (val x).set i.val u ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) (hn : n.val ≤ (val v).length) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => (val r).length = (val v).length ∧ (∀ i < n.val, Q i (val r)[i]!) ∧
      ∀ i, n.val ≤ i → (val r)[i]! = (val v)[i]! ⦄ := by
  refine index_loop body (fun k x => (val x).length = (val v).length ∧ (∀ i < k, Q i (val x)[i]!) ∧ ∀ i, k ≤ i → (val x)[i]! = (val v)[i]!)
    _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨u, y, hu, rfl, ey⟩
    have hl : i.val < (val x).length := by omega
    refine ⟨_, rfl, by rw [ey, List.length_set, h0], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [ey]
    · by_cases c : j = i.val
      · subst c; simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hu
      · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using h1 j (by omega)
    · have c : i.val ≠ j := by omega
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using h2 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩
/-- The write of a word of a vector. -/
theorem put_word {β : Type} (x : alloc.vec.Vec U64) (i : Usize) (u : U64) (h : i.val < x.val.length) {f : alloc.vec.Vec U64 → Result β}
    {post : β → Prop} (hf : ∀ y : alloc.vec.Vec U64, y.val = x.val.set i.val u → f y ⦃ post ⦄) :
    (do let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) x i; f (back u)) ⦃ post ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec x i h) ?_
  rintro ⟨_, back⟩ ⟨-, rfl⟩
  exact hf _ (alloc.vec.Vec.set_val_eq ..)

end Refine.SeedEngine.Batch.Words.Rings
