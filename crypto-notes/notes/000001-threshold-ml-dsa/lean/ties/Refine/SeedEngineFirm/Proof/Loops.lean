import Rust.Std.Spec
/-! # Loops that set, push or test items one by one -/
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust
variable {σ T α β : Type}

/-- Turn i sets item i of a list that the state shows. -/
theorem set_loop [Inhabited T] (view : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (J : σ → Prop) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (hb : b.val ≤ (view s).length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → (view x).length = (view s).length → J x →
      (view x)[i.val]! = (view s)[i.val]! → body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ view x' = (view x).set i.val v ∧ P i.val v ∧ J x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (view r).length = (view s).length ∧ J r ∧ (∀ j, a.val ≤ j → j < b.val → P j (view r)[j]!) ∧
      ∀ j, j < a.val ∨ b.val ≤ j → (view r)[j]! = (view s)[j]! ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ (view x).length = (view s).length ∧ J x ∧ (∀ j, a.val ≤ j → j < k → P j (view x)[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → (view x)[j]! = (view s)[j]!) _ a b s hab ⟨le_rfl, rfl, h0, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2, h3, h4⟩
    refine spec_mono (hs i it it' x h0 hi e h1 h2 (h4 _ (.inr le_rfl))) ?_
    rintro _ ⟨x', v, rfl, e', hv, hj⟩
    refine ⟨_, rfl, by omega, by simp [e', h1], hj, fun j h h' => ?_, fun j h => ?_⟩
    · by_cases c : j = i.val
      · subst c; rw [e', getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; exact hv
      · have := h3 j h (by omega)
        rw [e']; simpa [List.getElem!_eq_getElem?_getD, Ne.symm c] using this
    · rw [← h4 j (by omega), e']; simp [List.getElem!_eq_getElem?_getD, show i.val ≠ j by omega]
  · rintro it it' x e ⟨-, h⟩
    exact spec_mono (hd it it' x e) fun r h' => ⟨x, h', h⟩

/-- Turn i appends one item. -/
theorem push_loop (view : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop) (J : ℕ → σ → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : J a.val s)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (view x).length = (view s).length + (i.val - a.val) → J i.val x →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ view x' = view x ++ [v] ∧ P i.val v ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => J b.val r ∧ ∃ l, view r = view s ++ l ∧ List.Forall₂ (fun v j => P j v) l (List.range' a.val (b.val - a.val)) ⦄ := by
  refine index_loop body (fun k x => a.val ≤ k ∧ J k x ∧ ∃ l, view x = view s ++ l ∧
    List.Forall₂ (fun v j => P j v) l (List.range' a.val (k - a.val))) _ a b s hab ⟨le_rfl, h0, [], by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, l, h2, h3⟩
    refine spec_mono (hs i it it' x h0 hi e (by rw [h2, List.length_append, h3.length_eq]; simp) h1) ?_
    rintro _ ⟨x', v, rfl, e', hv, hj⟩
    refine ⟨_, rfl, by omega, hj, l ++ [v], by rw [e', h2, List.append_assoc], ?_⟩
    rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]
    exact List.rel_append h3 (.cons (by rwa [show a.val + 1 * (i.val - a.val) = i.val by omega]) .nil)
  · rintro it it' x e ⟨-, h⟩
    exact spec_mono (hd it it' x e) fun r h' => ⟨x, h', h⟩

theorem vec_setSlice (v : alloc.vec.Vec T) (i : ℕ) (l : List T) : (v.setSlice! i l).val = v.val.setSlice! i l := Slice.setSlice!_val ..

theorem map_of_rel {f : T → α} {g : ℕ → α} {l : List T} {m : List ℕ} (h : List.Forall₂ (fun v j => f v = g j) l m) : l.map f = m.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

/-- A list from its items. -/
theorem map_of_get [Inhabited T] {f : T → α} {g : ℕ → α} {l : List T} {n : ℕ} (hl : l.length = n) (h : ∀ j < n, f l[j]! = g j) :
    l.map f = (List.range n).map g := by
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  have := h j (by simpa using h2)
  rw [getElem!_pos l j (by simpa using h1)] at this
  simpa using this

/-- A loop from 0 that pushes onto an empty vector the value g i under the reading f. -/
theorem list_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (f : T → α) (g : ℕ → α)
    (Q : T → Prop) (b : Usize) (s : alloc.vec.Vec T) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ x'.val = x.val ++ [v] ∧ f v = g i.val ∧ Q v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => r.val.map f = (List.range b.val).map g ∧ ∀ v ∈ r.val, Q v ⦄ := by
  refine spec_mono (push_loop (·.val) body (fun j v => f v = g j ∧ Q v) (fun _ _ => True) _ b s (by simp) trivial ?_ hd) ?_
  · intro i it it' x _ hi e hl _
    exact spec_mono (hs i it it' x hi e (by simpa [h0] using hl)) fun r ⟨x', v, h1, h2, h3⟩ => ⟨x', v, h1, h2, h3, trivial⟩
  · rintro r ⟨-, l, h1, h2⟩
    rw [h1, h0, List.nil_append]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [map_of_rel (h2.imp fun _ _ h => h.1)]; simp [List.range_eq_range']
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (List.forall₂_iff_get.1 h2).2 i hi (by rw [← h2.length_eq]; exact hi) |>.2

/-! ## Vectors of bytes are compared as lists -/
theorem vec_eq (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).allM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.eq x0 x1) = ok (decide (u = v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [List.allM, pure]
    | cons x u ih =>
      rintro (_ | ⟨y, v⟩) h
      · simp at h
      · by_cases c : x = y <;> simp [List.allM, c, ih v (by simpa using h), core.cmp.impls.PartialEqU8.eq, liftFun2, pure]
  have e : a.val = b.val ↔ a = b := ⟨alloc.vec.Vec.ext _ _, fun h => by rw [h]⟩
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i h; rw [key _ _ h]; simp only [e]
  · rename_i h; rw [decide_eq_false fun c => h (by rw [c])]
theorem vec_ne (a b : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = ok (decide (a ≠ b)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.ne x0 x1) = ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [List.anyM, pure]
    | cons x u ih =>
      rintro (_ | ⟨y, v⟩) h
      · simp at h
      · have := ih v (by simpa using h)
        by_cases c : x = y <;> simp_all [List.anyM, core.cmp.impls.PartialEqU8.ne, liftFun2, pure]
  have e : a.val ≠ b.val ↔ a ≠ b := not_congr ⟨alloc.vec.Vec.ext _ _, fun h => by rw [h]⟩
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · rename_i h; rw [key _ _ h]; simp only [e]
  · rename_i h; rw [decide_eq_true (show a ≠ b from fun c => h (by rw [c]))]

/-! ## Clearing returns -/
theorem clear_each (f : T → Result T) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List T) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem clear_slice (inst : zeroize.DefaultIsZeroes T) (h : ∀ x, zeroize.Zeroize.Blanket.zeroize inst x ⦃ _ => True ⦄) (s : Slice T) :
    Slice.Insts.ZeroizeZeroize.zeroize inst s ⦃ r => r.val.length = s.val.length ⦄ :=
  spec_bind (clear_each _ h _) fun m _ => (spec_ok _).2 (by simp [m.property])
theorem clear_vec (inst : zeroize.Zeroize T) (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ r => r.val = [] ⦄ :=
  spec_bind (clear_each _ h _) fun _ _ => (spec_ok _).2 rfl
theorem clear_array {N : Usize} (inst : zeroize.Zeroize T) (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (a : Array T N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ :=
  spec_bind (clear_each _ h _) fun _ _ => (spec_ok _).2 trivial

end Refine.SeedEngineFirm.Proof
