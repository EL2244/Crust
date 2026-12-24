import Rust.Std.Funs
/-! # Iterators as the lists that they give

Yields says which items an iterator gives from a state on. The adapters and consumers are stated on such lists, for
closures that keep their state and return on each item that they meet. -/
namespace Rust
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
variable {I J T U F σ β : Type}

abbrev It (I T : Type) := Aeneas.Std.core.iter.traits.iterator.Iterator I T
/-- From the state s, next gives the items of l in order and then None. -/
inductive Yields (next : I → Result (Option T × I)) : I → List T → Prop
  | nil {s s'} : next s = ok (none, s') → Yields next s []
  | cons {s s' x l} : next s = ok (some x, s') → Yields next s' l → Yields next s (x :: l)

theorem yields_slice (s : Slice T) (i : ℕ) : Yields core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ (s.val.drop i) := by
  induction h : s.val.length - i generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (s' := ⟨s, i⟩) (by unfold core.slice.iter.IteratorSliceIter.next; rw [dif_neg (by simp; omega)])
  | succ n ih =>
    have hi : i < s.val.length := by omega
    rw [List.drop_eq_getElem_cons hi]
    refine .cons (s' := ⟨s, i + 1⟩) ?_ (ih _ (by omega))
    unfold core.slice.iter.IteratorSliceIter.next; rw [dif_pos (by simpa using hi)]; rfl
theorem yields_slice_zero (s : Slice T) : Yields core.slice.iter.IteratorSliceIter.next ⟨s, 0⟩ s.val := yields_slice s 0
theorem yields_chunksExact (l : List (Slice T)) (r : Slice T) : Yields core.slice.iter.IteratorChunksExact.next ⟨l, r⟩ l := by
  induction l with
  | nil => exact .nil rfl
  | cons x l ih => exact .cons rfl ih
theorem yields_windows (l : List (Slice T)) :
    Yields core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next ⟨l⟩ l := by
  induction l with
  | nil => exact .nil rfl
  | cons x l ih => exact .cons rfl ih
theorem yields_chunks (l : List (Slice T)) :
    Yields core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next ⟨l⟩ l := by
  induction l with
  | nil => exact .nil rfl
  | cons x l ih => exact .cons rfl ih
theorem yields_array {N : Usize} (l : List T) :
    Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N)) ⟨l⟩ l := by
  induction l with
  | nil => exact .nil rfl
  | cons x l ih => exact .cons rfl ih
/-- A range a..b of usize gives a, a + 1, .. , b - 1. -/
theorem yields_range (a b : Usize) : ∃ l : List Usize, l.map (·.val) = List.range' a.val (b.val - a.val) ∧
    Yields (core.iter.range.IteratorRange.next core.iter.range.StepUsize) ⟨a, b⟩ l := by
  induction h : b.val - a.val generalizing a with
  | zero =>
    obtain ⟨⟨o, it⟩, e, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨a, b⟩ (by simp; omega))
    exact ⟨[], rfl, .nil e⟩
  | succ n ih =>
    obtain ⟨⟨o, ⟨a', b'⟩⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ (by simp; omega))
    dsimp only at e1 e2
    subst e2
    obtain ⟨l, hl, hy⟩ := ih a' (by omega)
    exact ⟨a :: l, by simp [hl, e1, List.range'_succ], .cons e hy⟩
theorem yields_zip {A : It I T} {B : It J U} {a b l m} (ha : Yields A.next a l) (hb : Yields B.next b m) :
    Yields (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next A B) ⟨a, b⟩ (l.zip m) := by
  induction ha generalizing b m with
  | nil e => exact .nil (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, e]; rfl)
  | cons e _ ih =>
    cases hb with
    | nil e' => exact .nil (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, e, e']; rfl)
    | cons e' hb =>
      exact .cons (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, e, e']) (ih hb)
theorem yields_map {A : It I T} {inst : core.ops.function.FnMut F T U} {f : F} {g : T → U} {a l}
    (ha : Yields A.next a l) (hf : ∀ x ∈ l, inst.call_mut f x = ok (g x, f)) :
    Yields (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next A inst) ⟨a, f⟩ (l.map g) := by
  induction ha with
  | nil e => exact .nil (by simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, e]; rfl)
  | cons e _ ih =>
    exact .cons (by simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, e, hf _ List.mem_cons_self])
      (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem all_spec {A : It I T} {inst : core.ops.function.FnMut F T Bool} {f : F} {p : T → Bool} {a l}
    (ha : Yields A.next a l) (hf : ∀ x ∈ l, inst.call_mut f x = ok (p x, f)) :
    ∃ a', core.iter.traits.iterator.Iterator.all.default A inst a f = ok (l.all p, a') := by
  induction ha with
  | nil e => rw [core.iter.traits.iterator.Iterator.all.default]; exact ⟨_, by simp [e]; rfl⟩
  | @cons s s' x l e _ ih =>
    rw [core.iter.traits.iterator.Iterator.all.default]
    obtain ⟨a', h⟩ := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    cases hp : p x
    · exact ⟨s', by simp [e, hf _ List.mem_cons_self, hp]⟩
    · exact ⟨a', by simp [e, hf _ List.mem_cons_self, hp, h]⟩
theorem any_spec {A : It I T} {inst : core.ops.function.FnMut F T Bool} {f : F} {p : T → Bool} {a l}
    (ha : Yields A.next a l) (hf : ∀ x ∈ l, inst.call_mut f x = ok (p x, f)) :
    ∃ a', core.iter.traits.iterator.Iterator.any.default A inst a f = ok (l.any p, a') := by
  induction ha with
  | nil e => rw [core.iter.traits.iterator.Iterator.any.default]; exact ⟨_, by simp [e]; rfl⟩
  | @cons s s' x l e _ ih =>
    rw [core.iter.traits.iterator.Iterator.any.default]
    obtain ⟨a', h⟩ := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    cases hp : p x
    · exact ⟨a', by simp [e, hf _ List.mem_cons_self, hp, h]⟩
    · exact ⟨s', by simp [e, hf _ List.mem_cons_self, hp]⟩
theorem iterToList_spec {A : It I T} {a l} (ha : Yields A.next a l) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList A a acc = ok (acc.reverse ++ l) := by
  induction ha generalizing acc with
  | nil e => rw [alloc.vec.FromIteratorVec.iterToList]; simp [e]
  | cons e _ ih => rw [alloc.vec.FromIteratorVec.iterToList]; simp [e, ih]
/-- collect into a Vec. -/
theorem collect_spec {A : It I T} {a l} (ha : Yields A.next a l) (hl : l.length ≤ Usize.max) :
    core.iter.traits.iterator.Iterator.collect.default A (core.iter.traits.collect.FromIteratorVec T) a =
      ok (alloc.vec.Vec.from l hl) := by
  simp [core.iter.traits.iterator.Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, iterToList_spec ha, hl]
/-- A loop over an iterator, where Inv done st holds once the items done have been taken. A turn may end the loop. -/
theorem yields_loop {next : I → Result (Option T × I)} (body : I × σ → Result (ControlFlow (I × σ) β)) (all : List T)
    (Inv : List T → σ → Prop) (post : β → Prop)
    (last : ∀ s s' st, next s = ok (none, s') → Inv all st → body (s, st) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (step : ∀ pre x rest s s' st, all = pre ++ x :: rest → next s = ok (some x, s') → Inv pre st →
      body (s, st) ⦃ r => (∃ st', r = cont (s', st') ∧ Inv (pre ++ [x]) st') ∨ ∃ y, r = done y ∧ post y ⦄)
    {a l} (ha : Yields next a l) : ∀ pre st, all = pre ++ l → Inv pre st → loop body (a, st) ⦃ post ⦄ := by
  induction ha with
  | nil e =>
    intro pre st h hI
    rw [loop]
    refine spec_bind (last _ _ st e (by simpa [h] using hI)) ?_
    rintro _ ⟨y, rfl, hy⟩; simpa using hy
  | cons e _ ih =>
    intro pre st h hI
    rw [loop]
    refine spec_bind (step pre _ _ _ _ st h e hI) ?_
    rintro _ (⟨st', rfl, h'⟩ | ⟨y, rfl, hy⟩)
    · exact ih _ st' (by simp [h]) h'
    · simpa using hy
/-- The same for a loop whose state is the iterator alone. -/
theorem yields_loop' {next : I → Result (Option T × I)} (body : I → Result (ControlFlow I β)) (all : List T)
    (Inv : List T → Prop) (post : β → Prop)
    (last : ∀ s s', next s = ok (none, s') → Inv all → body s ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (step : ∀ pre x rest s s', all = pre ++ x :: rest → next s = ok (some x, s') → Inv pre →
      body s ⦃ r => (r = cont s' ∧ Inv (pre ++ [x])) ∨ ∃ y, r = done y ∧ post y ⦄)
    {a l} (ha : Yields next a l) : ∀ pre, all = pre ++ l → Inv pre → loop body a ⦃ post ⦄ := by
  induction ha with
  | nil e =>
    intro pre h hI
    rw [loop]
    refine spec_bind (last _ _ e (by simpa [h] using hI)) ?_
    rintro _ ⟨y, rfl, hy⟩; simpa using hy
  | cons e _ ih =>
    intro pre h hI
    rw [loop]
    refine spec_bind (step pre _ _ _ _ h e hI) ?_
    rintro _ (⟨rfl, h'⟩ | ⟨y, rfl, hy⟩)
    · exact ih _ (by simp [h]) h'
    · simpa using hy

/-! ## The pieces of a slice -/
theorem toChunksExact_fst (n : ℕ) (hn : 0 < n) (l : List T) :
    (List.toChunksExact n hn l).1 = (List.range (l.length / n)).map fun j => (l.drop (n * j)).take n := by
  induction h : l.length / n generalizing l with
  | zero =>
    unfold List.toChunksExact
    rw [dif_pos ((Nat.div_eq_zero_iff_lt hn).1 h)]; rfl
  | succ m ih =>
    have hl : n ≤ l.length := by
      by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h; omega
    unfold List.toChunksExact
    rw [dif_neg (by omega)]
    have := ih (l.drop n) (by rw [List.length_drop]; rw [Nat.div_eq_sub_div hn hl] at h; omega)
    simp only [this, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero, List.drop_drop]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm]
/-- chunks_exact gives the whole pieces of n items. -/
theorem chunks_exact_spec (s : Slice T) (n : Usize) (hn : 0 < n.val) : ∃ c, core.slice.Slice.chunks_exact s n = ok c ∧
    c.chunks.map (·.val) = (List.range (s.val.length / n.val)).map fun j => (s.val.drop (n.val * j)).take n.val := by
  unfold core.slice.Slice.chunks_exact
  rw [dif_pos hn]
  refine ⟨_, rfl, ?_⟩
  rw [← toChunksExact_fst _ hn]
  simp [List.map_map, Function.comp_def]
@[simp] theorem part_val (s : Slice T) (a n : ℕ) : (_root_.Slice.part s a n).val = (s.val.drop a).take n := by simp [_root_.Slice.part]
@[simp] theorem arrayAt_val (s : Slice T) (N : Usize) (a : ℕ) (h) : (_root_.Slice.arrayAt s N a h).val = (s.val.drop a).take N.val := by
  simp [_root_.Slice.arrayAt]
theorem as_chunks_spec (N : Usize) (hN : 0 < N.val) (s : Slice T) : ∃ c r, core.slice.Slice.as_chunks N s = ok (c, r) ∧
    c.val.map (·.val) = (List.range (s.val.length / N.val)).map fun j => (s.val.drop (N.val * j)).take N.val := by
  unfold core.slice.Slice.as_chunks
  dsimp only
  rw [if_neg (by omega)]
  refine ⟨_, _, rfl, ?_⟩
  apply List.ext_getElem <;> simp
theorem split_first_chunk_spec (N : Usize) (s : Slice T) : core.slice.Slice.split_first_chunk N s ⦃ o =>
    match o with
    | none => s.val.length < N.val
    | some (a, r) => N.val ≤ s.val.length ∧ a.val = s.val.take N.val ∧ r.val = s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  split
  · simp only [spec_ok, arrayAt_val, part_val, List.drop_zero, true_and]
    exact ⟨by omega, List.take_of_length_le (by simp)⟩
  · simp only [spec_ok]; omega
/-! ## array::from_fn -/
theorem fromFnFrom_spec [Inhabited T] (inst : core.ops.function.FnMut F Usize T) (I : ℕ → F → Prop) (P : ℕ → T → Prop)
    (m : ℕ) (hs : ∀ (i : Usize) g, i.val < m → I i.val g → inst.call_mut g i ⦃ r => P i.val r.1 ∧ I (i.val + 1) r.2 ⦄) :
    ∀ (n i : ℕ) (h : i + n ≤ Usize.max) (f : F), i + n = m → I i f →
      core.array.fromFnFrom inst n i h f ⦃ l => ∀ j < n, P (i + j) l.val[j]! ⦄
  | 0, _, _, _, _, _ => by simp [core.array.fromFnFrom]
  | n + 1, i, h, f, e, hI => by
    rw [core.array.fromFnFrom]
    refine spec_bind (hs _ f (by simp; omega) (by simpa using hI)) ?_
    rintro ⟨x, g⟩ ⟨hx, hg⟩
    refine spec_bind (fromFnFrom_spec inst I P m hs n (i + 1) (by omega) g (by omega) (by simpa using hg)) ?_
    intro l hl
    rw [spec_ok]
    intro j hj
    cases j with
    | zero => simpa using hx
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using hl j (by omega)
/-- from_fn under an invariant I of the closure's state before each place. -/
theorem from_fn_inv [Inhabited T] (N : Usize) (inst : core.ops.function.FnMut F Usize T) (f : F) (I : ℕ → F → Prop)
    (P : ℕ → T → Prop) (h0 : I 0 f)
    (hs : ∀ (i : Usize) g, i.val < N.val → I i.val g → inst.call_mut g i ⦃ r => P i.val r.1 ∧ I (i.val + 1) r.2 ⦄) :
    core.array.from_fn N inst f ⦃ a => ∀ j < N.val, P j a.val[j]! ⦄ := by
  unfold core.array.from_fn
  refine spec_bind (fromFnFrom_spec inst I P N.val hs N.val 0 _ f (by simp) h0) fun l hl => ?_
  rw [spec_ok]
  intro j hj
  simpa using hl j hj
/-- from_fn on a closure that keeps its state. -/
theorem from_fn_spec [Inhabited T] (N : Usize) (inst : core.ops.function.FnMut F Usize T) (f : F) (P : ℕ → T → Prop)
    (hs : ∀ i : Usize, i.val < N.val → inst.call_mut f i ⦃ r => P i.val r.1 ∧ r.2 = f ⦄) :
    core.array.from_fn N inst f ⦃ a => ∀ j < N.val, P j a.val[j]! ⦄ :=
  from_fn_inv N inst f (fun _ g => g = f) P rfl fun i _ hi hg => hg ▸ hs i hi

/-! ## Slice iterators -/
theorem iter_next_some [Inhabited T] (it : core.slice.iter.Iter T) (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (some it.slice.val[it.i]!, ⟨it.slice, it.i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos (by simpa using h), getElem!_pos it.slice.val it.i h]; rfl
theorem iter_next_none (it : core.slice.iter.Iter T) (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_neg (by simpa using h)]
theorem iterMut_next_some [Inhabited T] (it : core.slice.iter.IterMut T) (h : it.i < it.slice.val.length) :
    ∃ back, core.slice.iter.IteratorIterMut.next it = ok (some it.slice.val[it.i]!, ⟨it.slice, it.i + 1⟩, back) ∧
      ∀ im x, back im (some x) = { im with slice := im.slice.setAtNat it.i x } := by
  unfold core.slice.iter.IteratorIterMut.next
  rw [dif_pos (by simpa using h), getElem!_pos it.slice.val it.i h]; exact ⟨_, rfl, fun _ _ => rfl⟩
theorem iterMut_next_none (it : core.slice.iter.IterMut T) (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorIterMut.next it = ok (none, it, fun im _ => im) := by
  unfold core.slice.iter.IteratorIterMut.next
  rw [dif_neg (by simpa using h)]

/-- The writes that a loop through iter_mut has gathered in back: on a slice of n items, the first i items meet P and the
others are kept. -/
def Wrote [Inhabited T] (n i : ℕ) (P : ℕ → T → Prop) (back : core.slice.iter.IterMut T → core.slice.iter.IterMut T) : Prop :=
  ∀ im, im.slice.val.length = n → (back im).slice.val.length = n ∧ (∀ j < i, P j (back im).slice.val[j]!) ∧
    ∀ j, i ≤ j → (back im).slice.val[j]! = im.slice.val[j]!
theorem Wrote.start [Inhabited T] (n : ℕ) (P : ℕ → T → Prop) : Wrote n 0 P fun im => im :=
  fun _ h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
theorem Wrote.next [Inhabited T] {n i : ℕ} {P : ℕ → T → Prop} {back} (h : Wrote n i P back) (hi : i < n) {x : T} (hx : P i x)
    {nb : core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T}
    (hnb : ∀ im x, nb im (some x) = { im with slice := im.slice.setAtNat i x }) :
    Wrote n (i + 1) P fun im => back (nb im (some x)) := by
  intro im hl
  have hv : (nb im (some x)).slice.val = im.slice.val.set i x := by rw [hnb]; simp [Slice.setAtNat]
  obtain ⟨h1, h2, h3⟩ := h (nb im (some x)) (by rw [hv]; simpa using hl)
  refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h2 j hj
    · rw [h3 j le_rfl, hv]; simpa [List.getElem!_eq_getElem?_getD, hl, hi] using hx
  · rw [h3 j (by omega), hv]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i ≠ j by omega)]

end Rust
