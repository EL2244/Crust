import Refine.Maps.Key
import Rust.Std.Extra.Keep
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.IterMore
/-! # retain, copies, counts and folds -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open Rust

variable {T F A B : Type}

/-- For a closure that keeps its state and decides p on the items, retain is filter. -/
theorem kept_eq (inst : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (p x, f)) → ∃ m, alloc.kept inst l f = ok m ∧ m.val = l.filter p
  | [], _ => ⟨_, rfl, rfl⟩
  | x :: l, h => by
    obtain ⟨m, e, hm⟩ := kept_eq inst f p l fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [alloc.kept, h x List.mem_cons_self]
    cases hx : p x <;> simp [e, hm, hx]
theorem vec_retain_spec (inst : core.ops.function.FnMut F T Bool) (v : alloc.vec.Vec T) (f : F) (p : T → Bool)
    (h : ∀ x ∈ v.val, inst.call_mut f x = ok (p x, f)) :
    alloc.vec.Vec.retain A inst v f ⦃ r => r.val = v.val.filter p ⦄ := by
  obtain ⟨m, e, hm⟩ := kept_eq inst f p v.val h
  simp [alloc.vec.Vec.retain, e, hm]
@[step] theorem vec_split_off_spec (c : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.split_off c v n ⦃ r v' => r.val = v.val.drop n.val ∧ v'.val = v.val.take n.val ⦄ := by
  rw [alloc.vec.Vec.split_off, if_pos h]
  exact (spec_ok _).2 ⟨by show (Slice.part _ _ _).val = _; rw [part_val]; exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.sub_le ..),
    by show (Slice.part _ _ _).val = _; rw [part_val]; rfl⟩
theorem made_eq (inst : core.ops.function.FnMut F Unit T) (f : F) (x : T) (h : inst.call_mut f () = ok (x, f)) :
    ∀ n, ∃ m, alloc.made inst n f = ok m ∧ m.val = List.replicate n x
  | 0 => ⟨_, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨m, e, hm⟩ := made_eq inst f x h n
    simp [alloc.made, h, e, hm, List.replicate_succ]
theorem vec_resize_with_spec (inst : core.ops.function.FnMut F Unit T) (v : alloc.vec.Vec T) (n : Usize) (f : F) (x : T)
    (h : inst.call_mut f () = ok (x, f)) : alloc.vec.Vec.resize_with A inst v n f ⦃ r =>
      r.val = v.val.take n.val ++ List.replicate (n.val - v.val.length) x ⦄ := by
  obtain ⟨m, e, hm⟩ := made_eq inst f x h (n.val - v.val.length)
  simp [alloc.vec.Vec.resize_with, e, hm]
theorem cloned_eq (i : core.clone.Clone T) [Copies i] : ∀ l : List T, alloc.collections.cloned i l = ok l
  | [] => rfl
  | x :: l => by simp [alloc.collections.cloned, clone_eq i, cloned_eq i l]
theorem listEq_spec (i : core.cmp.PartialEq T T) [h : Same i] :
    ∀ a b : List T, core.cmp.listEq i a b ⦃ r => r = true ↔ a = b ⦄
  | [], [] => by simp [core.cmp.listEq]
  | [], _ :: _ => by simp [core.cmp.listEq]
  | _ :: _, [] => by simp [core.cmp.listEq]
  | x :: a, y :: b => by
    obtain ⟨c, e, hc⟩ := h.eq x y
    rw [core.cmp.listEq, e, bind_tc_ok]
    cases c
    · simp_all
    · exact spec_mono (listEq_spec i a b) fun r hr => by simp_all
/-- The test of lengths before listEq changes nothing. -/
theorem sameList_spec (i : core.cmp.PartialEq T T) [Same i] (a b : List T) :
    (if a.length = b.length then core.cmp.listEq i a b else ok false) ⦃ r => r = true ↔ a = b ⦄ := by
  split_ifs with h
  · exact listEq_spec i a b
  · simpa using fun e : a = b => h (e ▸ rfl)

theorem countFrom_spec {I} {next : I → Result (Option T × I)} {a l} (h : Yields next a l) :
    ∀ n : Usize, n.val + l.length ≤ Usize.max →
      core.iter.traits.iterator.Iterator.countFrom next a n ⦃ r => r.val = n.val + l.length ⦄ := by
  induction h with
  | nil e => intro n _; rw [core.iter.traits.iterator.Iterator.countFrom, e]; simp
  | cons e _ ih =>
    intro n hn
    rw [core.iter.traits.iterator.Iterator.countFrom, e]
    simp only [bind_tc_ok, List.length_cons] at hn ⊢
    step as ⟨m, hm⟩
    exact spec_mono (ih m (by omega)) fun r hr => by omega
theorem yields_filter {I} {it : It I T} {inst : core.ops.function.FnMut F T Bool} {f : F} {p : T → Bool} {a l}
    (h : Yields it.next a l) (hp : ∀ x ∈ l, inst.call_mut f x = ok (p x, f)) :
    Yields (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it inst) ⟨a, f⟩ (l.filter p) := by
  induction h with
  | @nil s s' e =>
    exact .nil (s' := ⟨s', f⟩) (by rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next, e]; simp)
  | @cons s s' x l e _ ih =>
    have ih := ih fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hx := hp x List.mem_cons_self
    cases c : p x
    · have e' : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it inst ⟨s, f⟩ =
          core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it inst ⟨s', f⟩ := by
        rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next, e]; simp [hx, c]
      rw [List.filter_cons_of_neg (by simp [c])]
      generalize l.filter p = m at ih
      cases ih with
      | nil e2 => exact .nil (e'.trans e2)
      | cons e2 r => exact .cons (e'.trans e2) r
    · rw [List.filter_cons_of_pos c]
      exact .cons (by rw [core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next, e]; simp [hx, c]) ih
/-- iter().filter(f).count() on any iterator. -/
theorem filter_count_spec {I} {it : It I T} {inst : core.ops.function.FnMut F T Bool} {f : F} (p : T → Bool) {a l}
    (h : Yields it.next a l) (hp : ∀ x ∈ l, inst.call_mut f x = ok (p x, f)) (hl : l.length ≤ Usize.max) :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count it inst ⟨a, f⟩ ⦃ r =>
      r.val = l.countP p ⦄ := by
  have := List.length_filter_le p l
  refine spec_mono (countFrom_spec (yields_filter h hp) 0#usize (by simp; omega)) fun r hr => ?_
  simpa [List.countP_eq_length_filter] using hr
theorem fold_spec {I} {it : It I T} {inst : core.ops.function.FnMut F (B × T) B} {f : F} (g : B → T → B) {a l}
    (h : Yields it.next a l) (hg : ∀ b x, inst.call_mut f (b, x) = ok (g b x, f)) (b : B) :
    core.iter.traits.iterator.Iterator.fold.default it inst a b f = ok (l.foldl g b) := by
  induction h generalizing b with
  | nil e => rw [core.iter.traits.iterator.Iterator.fold.default, e]; simp
  | cons e _ ih => rw [core.iter.traits.iterator.Iterator.fold.default, e]; simp [hg, ih]

end Refine.Maps
