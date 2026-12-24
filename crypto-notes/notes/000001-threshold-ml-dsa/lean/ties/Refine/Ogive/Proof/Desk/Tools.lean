import Refine.Ogive.Abs.Desk
import Refine.Ogive.Proof.Bytes
import Rust.Std.Extra.VecRemove
/-! # Tools for the coordinator: reads, refusals and lists under a relation -/
noncomputable section
namespace Refine.Ogive.Desk
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable {T U : Type}

theorem try_ok (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res T) = ok (.Continue v) := rfl
theorem try_err (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res T) = ok (.Break (.Err e)) := rfl
theorem passed_on (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
/-- The operator ? on a result that stands for the first line of a do block. -/
theorem try_bind {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Step β} (h : Gave P r s)
    {k : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)} {n : β → Step δ}
    (hb : ∀ e, k (.Break (.Err e)) = ok (.Err e)) (hk : ∀ a b, s = .ok b → P a b → k (.Continue a) ⦃ (Gave Q · (n b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= k) ⦃ (Gave Q · (s >>= n)) ⦄ := by
  cases r <;> cases s
  · exact h.elim
  · rw [try_ok, bind_tc_ok]; exact hk _ _ rfl h
  · rw [try_err, bind_tc_ok, hb, spec_ok]; exact h
  · exact h.elim

theorem slice_index [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) : a.index_usize i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos]
theorem vec_index [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ y => y = a.val[i.val]! ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos]
theorem vec_index_mut [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) a i
      ⦃ y back => y = a.val[i.val]! ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  step as ⟨y, back, hy, hb⟩
  exact ⟨by rw [hy, getElem!_pos], fun z => by rw [hb]; simp⟩
theorem vec_mut [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_mut_usize i ⦃ y back => y = a.val[i.val]! ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  simpa using vec_index_mut a i h
theorem slice_part (s : Slice T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by show a.val ≤ b.val; omega) hb) fun _ e => by
    rw [e.1, List.slice, part]; congr 1; show b.val - a.val = n; omega
theorem vec_part (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  slice_part s.slice a b n h hb
theorem slice_to (s : Slice T) (b : Usize) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ y => y.val = s.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b⟩ s hb) fun _ e => by rw [e.1, List.slice]; simp
theorem slice_from (s : Slice T) (a : Usize) (ha : a.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ y => y.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s ha) fun _ e => e.1
theorem vec_to (s : alloc.vec.Vec T) (b : Usize) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ y => y.val = s.val.take b.val ⦄ := slice_to s.slice b hb
theorem vec_from (s : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ y => y.val = s.val.drop a.val ⦄ := slice_from s.slice a ha
theorem nats_part {ty} (l : List (UScalar ty)) (a n : ℕ) : nats (part l a n) = part (nats l) a n := by
  simp [part, nats, List.map_take, List.map_drop]
theorem part_get [Inhabited T] (l : List T) (a n p : ℕ) (h : p < n) : (part l a n)[p]! = l[a + p]! := by
  simp [part, List.getElem!_eq_getElem?_getD, h]
theorem nats_get {ty} (l : List (UScalar ty)) {p : ℕ} (h : p < l.length) : (nats l)[p]! = (l[p]!).val := by
  rw [getElem!_pos (nats l) p (by simpa), getElem!_pos l p h]; simp [nats]
theorem owned_length (v : List (alloc.vec.Vec U8)) : (owned v).length = v.length := by simp [owned]
theorem owned_get (v : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < v.length) : (owned v)[j]! = bytes (v[j]!).val := by
  rw [getElem!_pos (owned v) j (by rwa [owned_length]), getElem!_pos v j h]; simp [owned]
theorem get_set [Inhabited T] (l : List T) (i j : ℕ) (z : T) (h : i < l.length) : (l.set i z)[j]! = if j = i then z else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem vec_usize [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ y => y = a.val[i.val]! ⦄ := by simpa using vec_index a i h
theorem vec_at (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ y => a.val[i.val]? = some y ⦄ := by
  step as ⟨y, hy⟩
  rw [hy, List.getElem?_eq_getElem h]
theorem vec_at_mut (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) a i
      ⦃ y back => a.val[i.val]? = some y ∧ ∀ z, (back z).val = a.val.set i.val z ⦄ := by
  step as ⟨y, back, hy, hb⟩
  exact ⟨by rw [hy, List.getElem?_eq_getElem h], fun z => by rw [hb]; simp⟩
theorem remove_at (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    alloc.vec.Vec.remove Global a i ⦃ y v => a.val[i.val]? = some y ∧ v.val = a.val.eraseIdx i.val ⦄ := by
  unfold alloc.vec.Vec.remove
  rw [List.getElem?_eq_getElem h]
  exact (spec_ok _).2 ⟨rfl, by simp⟩
theorem rel_get {R : T → U → Prop} [Inhabited U] {a : List T} {b : List U} (h : List.Forall₂ R a b) {i : ℕ} {x : T}
    (hx : a[i]? = some x) : R x b[i]! := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hj : i < b.length := h.length_eq ▸ hi
  rw [getElem!_pos b i hj]
  exact (List.forall₂_iff_get.1 h).2 i hi hj
theorem rel_set {R : T → U → Prop} {a : List T} {b : List U} (h : List.Forall₂ R a b) (i : ℕ) {x : T} {y : U} (hx : R x y) :
    List.Forall₂ R (a.set i x) (b.set i y) := by
  induction h generalizing i with
  | nil => simp
  | cons r _ ih => cases i with
    | zero => exact .cons hx ‹_›
    | succ i => exact .cons r (ih i)
theorem rel_erase {R : T → U → Prop} {a : List T} {b : List U} (h : List.Forall₂ R a b) (i : ℕ) :
    List.Forall₂ R (a.eraseIdx i) (b.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons r _ ih => cases i with
    | zero => assumption
    | succ i => exact .cons r (ih i)
theorem rel_concat {R : T → U → Prop} {a : List T} {b : List U} (h : List.Forall₂ R a b) {x : T} {y : U} (hx : R x y) :
    List.Forall₂ R (a ++ [x]) (b ++ [y]) := List.rel_append h (.cons hx .nil)
theorem ok_bind {α β : Type} (a : α) (f : α → Step β) : (Except.ok a : Step α) >>= f = f a := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Step β) : (Except.error w : Step α) >>= f = .error w := rfl
theorem name_of_eq [ogive.Ext] (d : Array U8 64#usize) : list.name_of d ⦃ r => bytes r.val = nameOf (bytes d.val) ⦄ := by
  unfold list.name_of
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  step as ⟨s, h1, h2⟩
  step as ⟨u, hu⟩
  rw [Array.from_slice_val _ _ (by rw [hu]; simpa using h2), hu, h1, nameOf, ← bytes_take]
  simp [List.slice]
theorem sizes : params.SEED.val = 48 ∧ params.BLOCK.val = 64 := by unfold params.SEED params.BLOCK; exact ⟨rfl, rfl⟩
theorem half_w : params.HALF_W ⦃ r => r.val = 768 ⦄ := by
  unfold params.HALF_W params.K2
  step as ⟨r, hr⟩
  omega
end Refine.Ogive.Desk
