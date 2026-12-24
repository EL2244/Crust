import Rust.Std.Spec
/-! # Loops that append -/
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust

theorem length_flatMap_le {α β} {l : List α} {g : α → List β} {c : ℕ} (h : ∀ x ∈ l, (g x).length ≤ c) :
    (l.flatMap g).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.length_cons, add_mul]; omega
theorem flatMap_range {α β} [Inhabited α] (l : List α) (g : α → List β) :
    (List.range' 0 l.length).flatMap (fun i => g l[i]!) = l.flatMap g := by
  conv_rhs => rw [show l = (List.range' 0 l.length).map (l[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h],
    List.flatMap_map]
/-- A loop over a..b whose turn i appends g i, of at most c entries, to the list that its state holds. J is kept. -/
theorem append_loop {σ β : Type} (val : σ → List β) (g : ℕ → List β) (c : ℕ) (J : σ → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) {a b : Usize} {s : σ} (hab : a.val ≤ b.val) (h0 : J s)
    (hc : ∀ i, a.val ≤ i → i < b.val → (g i).length ≤ c)
    (hs : ∀ (i : Usize) it it' t, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → J t →
      val t = val s ++ (List.range' a.val (i.val - a.val)).flatMap g →
      (val t).length + c ≤ (val s).length + (b.val - a.val) * c →
      body (it, t) ⦃ r => ∃ t', r = cont (it', t') ∧ J t' ∧ val t' = val t ++ g i.val ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨a, b⟩, s) ⦃ r => J r ∧ val r = val s ++ (List.range' a.val (b.val - a.val)).flatMap g ⦄ := by
  refine index_loop body (fun i t => a.val ≤ i ∧ J t ∧ val t = val s ++ (List.range' a.val (i - a.val)).flatMap g) _ a b s hab
    ⟨le_rfl, h0, by simp⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, h2, h3⟩
    have : (val t).length + c ≤ (val s).length + (b.val - a.val) * c := by
      have := length_flatMap_le (l := List.range' a.val (i.val - a.val)) (g := g) (c := c) fun x hx => by
        rw [List.mem_range'_1] at hx; exact hc x hx.1 (by omega)
      have h4 : (i.val - a.val + 1) * c ≤ (b.val - a.val) * c := Nat.mul_le_mul_right _ (by omega)
      rw [h3, List.length_append]; rw [List.length_range'] at this; rw [add_mul] at h4; omega
    refine spec_mono (hs i it it' t h1 hi e h2 h3 this) ?_
    rintro _ ⟨t', rfl, h4, h5⟩
    refine ⟨t', rfl, by omega, h4, ?_⟩
    rw [h5, h3, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.flatMap_append]
    simp [show a.val + (i.val - a.val) = i.val by omega]
  · rintro it it' t e ⟨-, h⟩
    rw [hd it it' t e]; exact (spec_ok _).2 ⟨t, rfl, h⟩
theorem slice_at {T : Type} [Inhabited T] (s : Slice T) {i : Usize} (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  rw [e, hx, getElem!_pos s.val i.val h]
theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val]! := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  rw [e, hx, getElem!_pos v.val i.val h]
theorem to_vec_spec' {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (s : Slice T) :
    alloc.slice.Slice.to_vec inst s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := s) fun x _ => hc x)
  simp [alloc.slice.Slice.to_vec, e]
end Refine.MoulinUnaided.Wire
