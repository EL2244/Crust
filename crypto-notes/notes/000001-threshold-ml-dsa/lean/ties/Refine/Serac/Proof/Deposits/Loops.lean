import Refine.Serac.Statement.Items
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.Fq.Base
/-! # Loops that write the entries of a vector in turn -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine ControlFlow
open Refine.Mldsa (Gives)
variable {T α β : Type}

theorem vec_at [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ r => r = v.val[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos]
theorem vec_put [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ r => ∀ x, (r.2 x).val = v.val.set i.val x ⦄ := by
  step as ⟨a, _, hb, x⟩
  simp [hb]
theorem vec_at' [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ r => r = v.val[i.val]! ⦄ := by
  simpa using vec_at v i h
theorem vec_put' [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ r => ∀ x, (r.2 x).val = v.val.set i.val x ⦄ := by
  simpa using vec_put v i h
theorem all₂_get [Inhabited T] [Inhabited α] {R : T → α → Prop} {l : List T} {m : List α} (h : List.Forall₂ R l m) {i : ℕ} (hi : i < m.length) :
    R l[i]! m[i]! := by
  have := h.length_eq
  rw [getElem!_pos l i (by omega), getElem!_pos m i hi]
  exact List.Forall₂.get h (by omega) hi
theorem all₂_of [Inhabited T] [Inhabited α] {R : T → α → Prop} {l : List T} {m : List α} (e : l.length = m.length)
    (h : ∀ i < m.length, R l[i]! m[i]!) : List.Forall₂ R l m :=
  List.forall₂_of_length_eq_of_get e fun i h1 h2 => by
    have := h i h2
    rwa [getElem!_pos l i h1, getElem!_pos m i h2] at this
theorem set_at [Inhabited T] (l : List T) {i : ℕ} (h : i < l.length) (x : T) (j : ℕ) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem take_next [Inhabited T] {l : List T} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [getElem!_pos l i h, List.take_succ_eq_append_getElem h]
theorem all₂_set {R : T → α → Prop} {a b} (hab : R a b) : ∀ {l : List T} {m : List α}, List.Forall₂ R l m → ∀ i, List.Forall₂ R (l.set i a) (m.set i b)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ h, 0 => .cons hab h
  | _, _, .cons c h, i + 1 => .cons c (all₂_set hab h i)

theorem mapM_first {f : α → Draws β} {a : α} {l : List α} {i j : ℕ} {y : List β} (e : (a :: l).mapM f i = some (y, j)) :
    ∃ b k y', f a i = some (b, k) ∧ l.mapM f k = some (y', j) ∧ y = b :: y' := by
  rw [List.mapM_cons] at e
  obtain ⟨⟨b, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨y', j'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨b, k, y', e1, e2, rfl⟩
theorem run_some {f : Draws β} {y : β} (e : f.run' 0 = some y) : ∃ j, f 0 = some (y, j) := by
  obtain ⟨⟨y', j⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 (show (f 0).map (·.1) = some y from e)
  exact ⟨j, e1⟩

theorem map_some {f : Draws α} {g : α → β} {i j : ℕ} {y : β} (e : (g <$> f) i = some (y, j)) : ∃ a, f i = some (a, j) ∧ y = g a := by
  obtain ⟨⟨a, k⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨a, e1, rfl⟩
theorem at_length [Inhabited α] (pre : List α) (a : α) (l : List α) {k : ℕ} (h : pre.length = k) :
    (pre ++ a :: l)[k]! = a ∧ ∀ b, (pre ++ a :: l).set k b = pre ++ [b] ++ l := by subst h; simp

/-- Entry i becomes a value that stands for y[i]. The state is put v. -/
theorem map_loop [Inhabited T] [Inhabited α] {σ γ : Type} (R : T → α → Prop) (put : alloc.vec.Vec T → σ) (fin : alloc.vec.Vec T → γ)
    (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (n : Usize) (v : alloc.vec.Vec T) (y : ℕ → α) (hn : n.val ≤ v.val.length)
    (hs : ∀ (i : Usize) it it' (w : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → w.val.length = v.val.length →
      w.val[i.val]! = v.val[i.val]! → body (it, put w) ⦃ r => ∃ c w', R c (y i.val) ∧ w'.val = w.val.set i.val c ∧ r = cont (it', put w') ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, put w) ⦃ r => r = done (fin w) ⦄) :
    loop body (⟨0#usize, n⟩, put v) ⦃ r => ∃ w, r = fin w ∧ w.val.length = v.val.length ∧ (∀ i < n.val, R w.val[i]! (y i)) ∧
      ∀ i, n.val ≤ i → w.val[i]! = v.val[i]! ⦄ := by
  refine index_loop body (fun k s => ∃ w, s = put w ∧ w.val.length = v.val.length ∧ (∀ i < k, R w.val[i]! (y i)) ∧ ∀ i, k ≤ i → w.val[i]! = v.val[i]!)
    _ _ _ _ (by simp) ⟨v, rfl, rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨w, rfl, h1, h2, h3⟩
    refine spec_mono (hs i it it' w hi e h1 (h3 _ le_rfl)) ?_
    rintro _ ⟨c, w', hc, hw, rfl⟩
    refine ⟨_, rfl, w', rfl, by simp [hw, h1], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hw, set_at _ (by omega)]
    · split
      · subst_vars; exact hc
      · exact h2 j (by omega)
    · rw [if_neg (by omega), h3 j (by omega)]
  · rintro it it' _ e ⟨w, rfl, h⟩
    exact spec_mono (hd it it' w e) fun _ hr => ⟨_, hr, w, rfl, h⟩

/-- The same with one draw from a stream for each entry. -/
theorem drawn_loop [Inhabited T] [Inhabited α] (R : T → α → Prop) (f : α → Draws α) (t : Tape)
    (body : Span × alloc.vec.Vec T × mldsa.keccak.Stream → Result (ControlFlow (Span × alloc.vec.Vec T × mldsa.keccak.Stream)
      (alloc.vec.Vec T × mldsa.keccak.Stream))) (v : alloc.vec.Vec T) (st : mldsa.keccak.Stream) {x y : List α} {a j : ℕ}
    (hv : List.Forall₂ R v.val x) (ht : Gives st t a) (e : x.mapM f a = some (y, j))
    (hs : ∀ (i : Usize) it it' (w : alloc.vec.Vec T) st p u u' p', i.val < w.val.length → nextOf it = ok (some i, it') → R w.val[i.val]! u →
      Gives st t p → f u p = some (u', p') →
      body (it, w, st) ⦃ r => ∃ c w' st', R c u' ∧ Gives st' t p' ∧ w'.val = w.val.set i.val c ∧ r = cont (it', w', st') ⦄)
    (hd : ∀ it it' w st, nextOf it = ok (none, it') → body (it, w, st) ⦃ r => r = done (w, st) ⦄) :
    loop body (⟨0#usize, v.len⟩, v, st) ⦃ r => List.Forall₂ R r.1.val y ∧ r.1.val.length = v.val.length ∧ Gives r.2 t j ⦄ := by
  have lv := hv.length_eq
  refine index_loop body (fun k s => ∃ pre p rest, pre.length = k ∧ Gives s.2 t p ∧ (x.drop k).mapM f p = some (rest, j) ∧ y = pre ++ rest ∧
    List.Forall₂ R s.1.val (pre ++ x.drop k)) _ _ _ _ (by simp) ⟨[], a, y, rfl, ht, e, rfl, hv⟩ ?_ ?_
  · rintro i it it' ⟨w, s⟩ hi en ⟨pre, p, rest, h1, h2, h3, rfl, h5⟩
    have hi : i.val < x.length := by simpa [lv] using hi
    have lw := h5.length_eq
    rw [List.drop_eq_getElem_cons hi] at h3 h5
    obtain ⟨b, k, y', e1, e2, rfl⟩ := mapM_first h3
    have g := all₂_get h5 (i := i.val) (by simp; omega)
    rw [(at_length _ _ _ h1).1] at g
    refine spec_mono (hs i it it' w s p _ b k (by simp at lw; omega) en g h2 e1) ?_
    rintro _ ⟨c, w', s', hc, hs', hw, rfl⟩
    refine ⟨_, rfl, pre ++ [b], k, y', by simp [h1], hs', e2, by simp, ?_⟩
    have := all₂_set hc h5 i.val
    rw [(at_length _ _ _ h1).2] at this
    exact hw ▸ this
  · rintro it it' ⟨w, s⟩ en ⟨pre, p, rest, h1, h2, h3, rfl, h5⟩
    have h1 : pre.length = x.length := by simpa [lv] using h1
    rw [List.drop_eq_nil_of_le (by simp [lv])] at h3 h5
    cases h3
    refine spec_mono (hd it it' w s en) fun _ hr => ⟨_, hr, h5, ?_, h2⟩
    have := h5.length_eq
    simp at this ⊢; omega

/-- A loop that takes the steps of a fold which may fail. -/
theorem foldM_loop {σ γ : Type} (R : σ → α → Prop) (g : α → β → Option α) (all : List β) (fin : σ → γ)
    (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (n : Usize) (s : σ) {x y : α} (hn : n.val = all.length) (h0 : R s x)
    (e : all.foldlM g x = some y)
    (hs : ∀ (i : Usize) it it' s a b (hi : i.val < all.length), nextOf it = ok (some i, it') → R s a → g a all[i.val] = some b →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ R s' b ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = done (fin s) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ s', r = fin s' ∧ R s' y ⦄ := by
  refine index_loop body (fun k s => ∃ a, R s a ∧ (all.drop k).foldlM g a = some y) _ _ _ _ (by simp) ⟨x, h0, e⟩ ?_ ?_
  · rintro i it it' s hi en ⟨a, ha, ea⟩
    have hi : i.val < all.length := hn ▸ hi
    rw [List.drop_eq_getElem_cons hi, List.foldlM_cons] at ea
    obtain ⟨b, eb, ea⟩ := Option.bind_eq_some_iff.1 ea
    exact spec_mono (hs i it it' s a b hi en ha eb) fun _ ⟨s', e1, e2⟩ => ⟨s', e1, b, e2, ea⟩
  · rintro it it' s en ⟨a, ha, ea⟩
    rw [List.drop_eq_nil_of_le hn.ge] at ea
    cases ea
    exact spec_mono (hd it it' s en) fun _ hr => ⟨_, hr, s, rfl, ha⟩

end Refine.Serac.Proof
