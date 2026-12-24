import Refine.GlazeSamples.Proof.Inner.Lanes
/-! # Loops over the four cells of a batch -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open ControlFlow
open GlazeLasting (get_set)
variable {T : Type} [Inhabited T]
abbrev Four (T : Type) := Std.Array T 4#usize

def put (s : Slice (Four T)) (j c : Usize) (u : T) : Slice (Four T) := s.set j ((s.val[j.val]!).set c u)
theorem put_len (s : Slice (Four T)) (j c u) : (put s j c u).val.length = s.val.length := by simp [put]
theorem put_other (s : Slice (Four T)) (j c u) {i : ℕ} (h : i ≠ j.val) : (put s j c u).val[i]! = s.val[i]! := by
  rw [put, Slice.set_val_eq, get_set, if_neg fun k => h k.1]
theorem put_at (s : Slice (Four T)) (j c : Usize) (u) (hj : j.val < s.val.length) (hc : c.val < 4) (k : ℕ) :
    ((put s j c u).val[j.val]!).val[k]! = if k = c.val then u else (s.val[j.val]!).val[k]! := by
  rw [put, Slice.set_val_eq, get_set, if_pos ⟨rfl, hj⟩, arr_set _ _ _ _ hc]
theorem slice_at (s : Slice T) (i : Usize) (h : i.val < s.val.length) : s.index_usize i ⦃ v => v = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i h) fun v e => by rw [e, getElem!_pos]
/-- The write of one cell. -/
theorem put_spec {β : Type} (s : Slice (Four T)) (j c : Usize) (u : T) (hj : j.val < s.val.length) (hc : c.val < 4)
    (k : (Four T → Slice (Four T)) → Four T → Result β) {post : β → Prop} (h : ∀ bk a, bk a = put s j c u → k bk a ⦃ post ⦄) :
    (do let (b, bk) ← Slice.index_mut_usize s j; let a ← Array.update b c u; k bk a) ⦃ post ⦄ := by
  refine spec_bind (Slice.index_mut_usize_spec s j hj) fun ⟨b, bk⟩ ⟨e1, e2⟩ => spec_bind (update_at b c u hc) fun a e3 => h bk a ?_
  rw [e2, e3, e1, put, getElem!_pos]

/-- A loop over the cells, whose state holds two lists, each with one place that changes. -/
theorem cells_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : σ → Prop) (x y : σ → Four T) (A B : ℕ → T → Prop) (s : σ) (h0 : I s)
    (hs : ∀ (c : Usize) it it' t, c.val < 4 → nextOf it = ok (some c, it') → I t → (x t).val[c.val]! = (x s).val[c.val]! → (y t).val[c.val]! = (y s).val[c.val]! →
      body (it, t) ⦃ r => ∃ t' u v, r = cont (it', t') ∧ I t' ∧ A c.val u ∧ B c.val v ∧ (∀ k, (x t').val[k]! = if k = c.val then u else (x t).val[k]!) ∧
        ∀ k, (y t').val[k]! = if k = c.val then v else (y t).val[k]! ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨0#usize, inner.BATCH⟩, s) ⦃ r => I r ∧ ∀ c < 4, A c (x r).val[c]! ∧ B c (y r).val[c]! ⦄ := by
  refine index_loop _ (fun i t => I t ∧ ∀ k, if k < i then A k (x t).val[k]! ∧ B k (y t).val[k]! else
    (x t).val[k]! = (x s).val[k]! ∧ (y t).val[k]! = (y s).val[k]!) _ _ _ _ (by simp) ⟨h0, by simp⟩ ?_ ?_
  · rintro c it it' t hc e ⟨h1, h2⟩
    rw [batch_val] at hc
    have := h2 c.val
    rw [if_neg (by simp)] at this
    refine spec_mono (hs c it it' t hc e h1 this.1 this.2) ?_
    rintro _ ⟨t', u, v, rfl, i', hu, hv, ex, ey⟩
    refine ⟨_, rfl, i', fun k => ?_⟩
    have hk := h2 k
    rw [ex, ey]
    by_cases q : k = c.val
    · simp [q, hu, hv]
    · simp only [q, if_false]; split_ifs at hk ⊢ <;> first | exact hk | omega
  · rintro it it' t e ⟨h1, h2⟩
    rw [hd it it' t e]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk => by have := h2 k; rwa [if_pos (batch_val ▸ hk)] at this⟩

omit [Inhabited T] in
/-- A loop over places, where turn j changes the places p j and q j of the state alone. -/
theorem places_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : σ → Prop) (v : σ → ℕ → Four T) (p q : ℕ → ℕ) (A B : ℕ → Four T → Prop)
    (n : Usize) (s : σ) (h0 : I s) (apart : ∀ i < n.val, ∀ j < n.val, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j)
    (hs : ∀ (j : Usize) it it' t, j.val < n.val → nextOf it = ok (some j, it') → I t → v t (p j.val) = v s (p j.val) → v t (q j.val) = v s (q j.val) →
      body (it, t) ⦃ r => ∃ t', r = cont (it', t') ∧ I t' ∧ A j.val (v t' (p j.val)) ∧ B j.val (v t' (q j.val)) ∧ ∀ m, m ≠ p j.val → m ≠ q j.val → v t' m = v t m ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) = ok (done t)) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => I r ∧ (∀ j < n.val, A j (v r (p j)) ∧ B j (v r (q j))) ∧ ∀ m, (∀ j < n.val, m ≠ p j ∧ m ≠ q j) → v r m = v s m ⦄ := by
  refine index_loop _ (fun i t => I t ∧ (∀ j < i, A j (v t (p j)) ∧ B j (v t (q j))) ∧ ∀ m, (∀ j < i, m ≠ p j ∧ m ≠ q j) → v t m = v s m) _ _ _ _ (by simp)
    ⟨h0, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' t hj e ⟨h1, h2, h3⟩
    refine spec_mono (hs j it it' t hj e h1 (h3 _ fun i hi => have := apart _ hj i (by omega) (by omega); ⟨this.1, this.2.1⟩)
      (h3 _ fun i hi => have := apart _ hj i (by omega) (by omega); ⟨this.2.2.1, this.2.2.2⟩)) ?_
    rintro _ ⟨t', rfl, i', a, b, o⟩
    refine ⟨_, rfl, i', fun i hi => ?_, fun m hm => (o m (hm _ (by omega)).1 (hm _ (by omega)).2).trans (h3 m fun i hi => hm i (by omega))⟩
    by_cases c : i = j.val
    · exact c ▸ ⟨a, b⟩
    · have := apart i (by omega) _ hj c
      rw [o _ this.1 this.2.1, o _ this.2.2.1 this.2.2.2]; exact h2 i (by omega)
  · rintro it it' t e h
    rw [hd it it' t e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.GlazeSamples.Inner.Own
