import Sylvanite.Spec.Lemmas.Traced.LogicMore
import Sylvanite.TCB.Model.Hide
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Trace
/-! Rules for more library functions. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace Sylvanite.Leak
variable {α : Type} {R : Rel α}
open core.slice.index

theorem NI.sylvanite_ct.hide_ref {x y : α} (h : R x y) :
    V R (_root_.sylvanite_ct.hide_ref x) (_root_.sylvanite_ct.hide_ref y) := by
  intro a b ha hb
  obtain rfl := Result.ok_injective ha; obtain rfl := Result.ok_injective hb; exact h

theorem array_index_mut {I n} {inst : SliceIndex I (Slice α) (Slice α)} {a b : Array α n} {i j} (h : RArr R a b)
    (v : V (RProd (RSlice R) (Back RSlice RSlice R)) (Slice.index_mut inst a.to_slice i) (Slice.index_mut inst b.to_slice j)) :
    V (RProd (RSlice R) (Back RSlice RArr R)) (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice inst) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice inst) b j) := by
  intro p q hp hq
  obtain ⟨⟨s, f⟩, e1, e2⟩ := bind_eq_ok hp
  obtain ⟨⟨s', f'⟩, e1', e2'⟩ := bind_eq_ok hq
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e2'
  obtain ⟨h1, h2⟩ := v _ _ e1 e1'
  exact ⟨h1, fun S hS y y' r => (PR.Array.to_slice_mut h).2 S hS _ _ (h2 S hS y y' r)⟩

theorem NI.core.array.Array.index_mut.range {n} {a b : Array α n} {i j} (h : RArr R a b) (e : i = j) :
    V (RProd (RSlice R) (Back RSlice RArr R))
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeUsizeSlice α)) a i)
      (Std.core.array.Array.index_mut (core.ops.index.IndexMutSlice (SliceIndexRangeUsizeSlice α)) b j) :=
  array_index_mut h (NI.core.slice.index.Slice.index_mut.range (PR.Array.to_slice h) e)

theorem mapM_const {m : Result α} {l : List α} {o} (h : List.mapM_with_length (fun _ => m) l = ok o) :
    l = [] ∧ o.1 = [] ∨ ∃ v, m = ok v ∧ o.1 = List.replicate l.length v := by
  induction l with
  | nil => exact .inl ⟨rfl, List.eq_nil_of_length_eq_zero o.2⟩
  | cons a l ih =>
    unfold List.mapM_with_length at h
    obtain ⟨⟨t, ht⟩, e1, e2⟩ := bind_eq_ok h
    obtain ⟨w, e3, e4⟩ := bind_eq_ok e2
    obtain rfl := Result.ok_injective e4
    refine .inr ⟨w, e3, ?_⟩
    rcases ih e1 with ⟨rfl, h2⟩ | ⟨v, h1, h2⟩ <;> simp only at h2 <;> subst h2
    · rfl
    · obtain rfl := Result.ok_injective (h1.symm.trans e3); simp [List.replicate_succ]

theorem NI.core.slice.Slice.fill {c : core.clone.Clone α} {cl : α → Trace}
    (hc : ∀ a b, R a b → J R (c.clone a) (cl a) (c.clone b) (cl b)) {s s' : Slice α} {x y : α}
    (h : RSlice R s s') (r : R x y) (ex : x = y) :
    J (RSlice R) (Std.core.slice.Slice.fill c s x) (Prim.core.slice.Slice.fill c cl s x)
      (Std.core.slice.Slice.fill c s' y) (Prim.core.slice.Slice.fill c cl s' y) := by
  subst ex
  intro o o' e e'
  have hl := h.length_eq
  refine .inr ⟨by simp only [Prim.core.slice.Slice.fill, hl], ?_⟩
  obtain ⟨⟨t, ht⟩, e1, e2⟩ := bind_eq_ok e
  obtain ⟨⟨t', ht'⟩, e1', e2'⟩ := bind_eq_ok e'
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e2'
  simp only [RSlice, Slice.from_val]
  rcases mapM_const e1 with ⟨h1, h2⟩ | ⟨v, h1, h2⟩ <;> rcases mapM_const e1' with ⟨h1', h2'⟩ | ⟨v', h1', h2'⟩ <;>
    simp only at h2 h2' <;> subst h2 h2'
  · exact .nil
  · rw [← hl, h1]; exact .nil
  · rw [hl, h1']; exact .nil
  · rw [hl]
    exact F2.replicate _ (((hc _ _ r) _ _ h1 h1').resolve_left (Div.irrefl _)).2

theorem PR.core.option.Option.is_some {a b : Option α} (h : ROpt R a b) :
    Std.core.option.Option.is_some a = Std.core.option.Option.is_some b := by
  cases a <;> cases b <;> first | rfl | exact h.elim
theorem PR.core.option.Option.is_none {a b : Option α} (h : ROpt R a b) :
    Std.core.option.Option.is_none a = Std.core.option.Option.is_none b := by
  cases a <;> cases b <;> first | rfl | exact h.elim

theorem NI.core.result.Result.Insts.CoreOpsTry.branch {ε : Type} {a b : core.result.Result α ε} (h : RRes R Eq a b) :
    J (RFlow Eq R) (Std.core.result.Result.Insts.CoreOpsTry.branch a) (Prim.core.result.Result.Insts.CoreOpsTry.branch a)
      (Std.core.result.Result.Insts.CoreOpsTry.branch b) (Prim.core.result.Result.Insts.CoreOpsTry.branch b) := by
  cases a <;> cases b <;> first | exact h.elim | exact J.ok rfl h | exact J.ok rfl (congrArg _ h)
theorem lenS.rel {a b : Slice α} (h : lenS a = lenS b) : RSlice Top a b :=
  List.forall₂_of_length_eq_of_get h fun _ _ _ => trivial
theorem lenV.rel {a b : alloc.vec.Vec α} (h : lenV a = lenV b) : RVec Top a b :=
  List.forall₂_of_length_eq_of_get h fun _ _ _ => trivial
theorem lens.rel {a b : alloc.vec.Vec (alloc.vec.Vec α)} (h : lens a = lens b) : RVec (RVec Top) a b := by
  have := List.forall₂_eq_eq_eq ▸ h
  rw [lens, lens, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
  exact this.imp fun _ _ => lenV.rel

theorem map_rel {β : Type} {f : α → β} {a b : List α} (h : a.map f = b.map f) : List.Forall₂ (On f) a b := by
  have := List.forall₂_eq_eq_eq ▸ h
  rwa [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
theorem mapV.rel {β : Type} {f : α → β} {a b} (k : ∀ x y, f x = f y → R x y) (h : mapV f a = mapV f b) :
    RVec R a b := (map_rel h).imp k
theorem mapS.rel {β : Type} {f : α → β} {a b} (k : ∀ x y, f x = f y → R x y) (h : mapS f a = mapS f b) :
    RSlice R a b := (map_rel h).imp k
theorem mapO.rel {β : Type} {f : α → β} {a b} (k : ∀ x y, f x = f y → R x y) (h : Option.map f a = Option.map f b) :
    ROpt R a b := by
  cases a <;> cases b <;> simp_all [ROpt]

theorem lens₃.rel {a b : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec α))} (h : lens₃ a = lens₃ b) :
    RVec (RVec (RVec Top)) a b := by
  have := List.forall₂_eq_eq_eq ▸ h
  rw [lens₃, lens₃, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at this
  exact this.imp fun _ _ => lens.rel

theorem make_rel {n} {l l' : List α} {h h'} (r : List.Forall₂ R l l') : RArr R (Array.make n l h) (Array.make n l' h') := by
  simpa [RArr] using r

open Classical in
theorem LeaksOnly.of {X V : Type} {view : X → V} {f : X → Result α} {t : X → Trace}
    (h : ∀ x y, view x = view y → SameTrace (f x) (t x) (f y) (t y)) : LeaksOnly view f t := by
  refine ⟨fun v p => if e : ∃ x, (∃ a, f x = ok a) ∧ view x = v ∧ pubs (t x) = p then t e.choose else [],
    fun x a hx => ?_⟩
  have e : ∃ y, (∃ a, f y = ok a) ∧ view y = view x ∧ pubs (t y) = pubs (t x) := ⟨x, ⟨a, hx⟩, rfl, rfl⟩
  obtain ⟨⟨b, hb⟩, h1, h2⟩ := e.choose_spec
  simp only [dif_pos e]
  exact (h _ _ h1 b a hb hx h2).symm

end Sylvanite.Leak
