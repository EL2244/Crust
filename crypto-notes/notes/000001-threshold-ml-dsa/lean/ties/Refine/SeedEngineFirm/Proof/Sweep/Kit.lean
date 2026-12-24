import Refine.SeedEngineFirm.Proof.Sweep.Units
import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Lam.Base
/-! # Small lemmas on lists, slices and wiped vectors -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {T β : Type}

theorem get_put [Inhabited T] (l s : List T) {a : ℕ} (h : a + s.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a s)[j]! = if a ≤ j ∧ j < a + s.length then s[j - a]! else l[j]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases c : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
theorem get_drop [Inhabited T] (l : List T) (a j : ℕ) : (l.drop a)[j]! = l[a + j]! := by simp [List.getElem!_eq_getElem?_getD]
theorem get_take [Inhabited T] (l : List T) {n j : ℕ} (h : j < n) : (l.take n)[j]! = l[j]! := by simp [List.getElem!_eq_getElem?_getD, h]
theorem get_part [Inhabited T] (l : List T) (a : ℕ) {n j : ℕ} (h : j < n) : ((l.drop a).take n)[j]! = l[a + j]! := by rw [get_take _ h, get_drop]
theorem get_set [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) (v : T) (j : ℕ) : (l.set i v)[j]! = if j = i then v else l[j]! :=
  Draw.table_set l i j v h
theorem get_rep [Inhabited T] {n j : ℕ} (x : T) (h : j < n) : (List.replicate n x)[j]! = x := by simp [h]
theorem zero_rep {ty} {z : UScalar ty} (hz : z.val = 0) (n j : ℕ) : ((List.replicate n z)[j]!).val = 0 := Residue.replicate_zero hz n j
theorem getD_range {R : Type} [Zero R] (f : ℕ → R) {n i : ℕ} (h : i < n) : ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem map_range_congr {R : Type} {f g : ℕ → R} {n : ℕ} (h : ∀ i < n, f i = g i) : (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem all_of_get [Inhabited T] {l : List T} {p : T → Prop} (h : ∀ i < l.length, p l[i]!) : ∀ x ∈ l, p x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem get_of_all [Inhabited T] {l : List T} {p : T → Prop} (h : ∀ x ∈ l, p x) {i : ℕ} (hi : i < l.length) : p l[i]! := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
theorem row_le {c m n : ℕ} (h : c < m) : c * n + n ≤ m * n := Gr.plane_le h
theorem cell_eq {n c c' i i' : ℕ} (hi : i < n) (hi' : i' < n) : c * n + i = c' * n + i' ↔ c = c' ∧ i = i' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have := (Gr.in_plane (c := c) (c' := c') (a := i) (len := 1) hi' (by omega)).1 (by omega)
  omega

/-- Turn i sets item o + i of a list that the state shows. -/
theorem put_loop {σ : Type} [Inhabited T] (view : σ → List T) (out : β → List T) (J : σ → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) β))
    (P : ℕ → T → Prop) (o : ℕ) (b : Usize) (s : σ) (hb : o + b.val ≤ (view s).length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') → (view x).length = (view s).length → J x →
      (view x)[o + i.val]! = (view s)[o + i.val]! → body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ J x' ∧ view x' = (view x).set (o + i.val) v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => ∃ y, r = done y ∧ out y = view x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (out r).length = (view s).length ∧ (∀ j < b.val, P j (out r)[o + j]!) ∧
      ∀ j, j < o ∨ o + b.val ≤ j → (out r)[j]! = (view s)[j]! ⦄ := by
  refine index_loop body (fun k x => (view x).length = (view s).length ∧ J x ∧ (∀ j < k, P j (view x)[o + j]!) ∧
    ∀ j, j < o ∨ o + k ≤ j → (view x)[j]! = (view s)[j]!) _ _ b s (by simp) ⟨rfl, h0, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3, h4⟩
    refine spec_mono (hs i it it' x hi e h1 h2 (h4 _ (.inr le_rfl))) ?_
    rintro _ ⟨x', v, rfl, hj, e', hv⟩
    refine ⟨_, rfl, by simp [e', h1], hj, fun j h => ?_, fun j h => ?_⟩ <;> rw [e', get_set _ (by omega)]
    · split
      · rwa [show j = i.val by omega]
      · exact h3 j (by omega)
    · rw [if_neg (by omega), h4 j (by omega)]
  · rintro it it' x e ⟨h1, -, h⟩
    refine spec_mono (hd it it' x e) ?_
    rintro _ ⟨y, rfl, e'⟩
    exact ⟨y, rfl, e' ▸ h1, e' ▸ h⟩
/-- The same on a slice, from item 0 on. -/
theorem each_loop [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (P : ℕ → T → Prop) (b : Usize) (s : Slice T)
    (hb : b.val ≤ s.val.length) (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, r = cont (it', x.set i v) ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.length = s.val.length ∧ (∀ j < b.val, P j r.val[j]!) ∧ ∀ j, b.val ≤ j → r.val[j]! = s.val[j]! ⦄ :=
  Gr.each_loop body P b s hb (fun i it it' x h e l g => spec_mono (hs i it it' x h e l g) fun _ ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩)
    fun it it' x e => by rw [hd it it' x e]; exact (spec_ok _).2 rfl
theorem at_slice [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  Residue.slice_at_spec a i h

/-- v[a..][..n] -/
theorem part_vec (v : alloc.vec.Vec T) (a n : Usize) (h : a.val + n.val ≤ v.val.length) {f : Slice T → Result β} {post : β → Prop}
    (hf : ∀ s : Slice T, s.val = (v.val.drop a.val).take n.val → s.val.length = n.val → f s ⦃ post ⦄) :
    (do let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a }
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s1 { «end» := n }
        f s2) ⦃ post ⦄ := by
  step as ⟨s, h1, h2⟩
  have : n.val ≤ s.length := by rw [h2]; show _ ≤ v.val.length - _; omega
  step as ⟨t, h3, h4⟩
  exact hf t (by rw [h3, h1]; simp [List.slice]) h4
/-- v[a..b] -/
theorem range_vec (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }
      ⦃ s => s.val = (v.val.drop a.val).take (b.val - a.val) ∧ s.val.length = b.val - a.val ⦄ := by
  step as ⟨s, h1, h2⟩
  exact ⟨by rw [h1]; simp [List.slice], h2⟩
theorem range_slice (v : Slice T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }
      ⦃ s => s.val = (v.val.drop a.val).take (b.val - a.val) ∧ s.val.length = b.val - a.val ⦄ := by
  step as ⟨s, h1, h2⟩
  exact ⟨by rw [h1]; simp [List.slice], h2⟩
/-- &mut v[a..b] -/
theorem range_vec_mut (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }
      ⦃ s back => s.val.length = b.val - a.val ∧ ∀ t : Slice T, (back t).val = v.val.setSlice! a.val t.val ⦄ := by
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨h2, fun t => by rw [h3, vec_setSlice]⟩
theorem z_new {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem z_read {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem z_lend {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem wipe64 (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  (Polys.wipes_blanket ⟨_, rfl⟩).vec v
theorem wipe32 (v : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  (Polys.wipes_blanket ⟨_, rfl⟩).vec v
theorem flag_val (b : Bool) : (UScalar.cast_fromBool .Usize b).val = b.toNat := by cases b <;> simp

end Refine.SeedEngineFirm.Proof.Pass
