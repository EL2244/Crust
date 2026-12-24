import Refine.Maps.Keep
import Refine.Maps.MapMore
import Rust.Std.Extra.VecDeque
/-! # VecDeque read as a list -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open alloc.collections.vec_deque Rust

variable {T A F : Type} (d : VecDeque T A)
@[step] theorem deque_new_spec : VecDequeTGlobal.new T ⦃ r => r.items = [] ⦄ := by simp [VecDequeTGlobal.new]
@[step] theorem deque_with_capacity_spec (n : Usize) : VecDequeTGlobal.with_capacity T n ⦃ r => r.items = [] ⦄ := by
  simp [VecDequeTGlobal.with_capacity]
@[step] theorem deque_default_spec : VecDequeTGlobal.Insts.CoreDefaultDefault.default T ⦃ r => r.items = [] ⦄ := by
  simp [VecDequeTGlobal.Insts.CoreDefaultDefault.default]
@[step] theorem deque_len_spec (h : d.items.length ≤ Usize.max) : d.len ⦃ r => r.val = d.items.length ⦄ :=
  (spec_ok _).2 (usize_mk_val _ h)
@[step] theorem deque_is_empty_spec : d.is_empty ⦃ r => r = d.items.isEmpty ⦄ := by simp [VecDeque.is_empty]
@[step] theorem deque_clear_spec : d.clear ⦃ r => r.items = [] ⦄ := by simp [VecDeque.clear]
@[step] theorem deque_truncate_spec (n : Usize) : d.truncate n ⦃ r => r.items = d.items.take n.val ⦄ := by
  simp [VecDeque.truncate]
@[step] theorem deque_push_back_spec (x : T) : d.push_back x ⦃ r => r.items = d.items ++ [x] ⦄ := by
  simp [VecDeque.push_back]
@[step] theorem deque_push_front_spec (x : T) : d.push_front x ⦃ r => r.items = x :: d.items ⦄ := by
  simp [VecDeque.push_front]
@[step] theorem deque_pop_front_spec : d.pop_front ⦃ r d' => r = d.items.head? ∧ d'.items = d.items.tail ⦄ := by
  simp [VecDeque.pop_front]
@[step] theorem deque_pop_back_spec : d.pop_back ⦃ r d' => r = d.items.getLast? ∧ d'.items = d.items.dropLast ⦄ := by
  simp [VecDeque.pop_back]
@[step] theorem deque_front_spec : d.front ⦃ r => r = d.items.head? ⦄ := by simp [VecDeque.front]
@[step] theorem deque_back_spec : d.back ⦃ r => r = d.items.getLast? ⦄ := by simp [VecDeque.back]
@[step] theorem deque_get_spec (i : Usize) : d.get i ⦃ r => r = d.items[i.val]? ⦄ := by simp [VecDeque.get]
@[step] theorem deque_get_mut_spec (i : Usize) : d.get_mut i ⦃ r back =>
    r = d.items[i.val]? ∧ (∀ y, back (some y) = ⟨d.items.set i.val y⟩) ∧ back none = d ⦄ := by
  simp [VecDeque.get_mut, VecDeque.lend]
@[step] theorem deque_front_mut_spec : d.front_mut ⦃ r back =>
    r = d.items.head? ∧ (∀ y, back (some y) = ⟨d.items.set 0 y⟩) ∧ back none = d ⦄ := by
  simp [VecDeque.front_mut, VecDeque.lend, List.head?_eq_getElem?]
@[step] theorem deque_back_mut_spec : d.back_mut ⦃ r back =>
    r = d.items.getLast? ∧ (∀ y, back (some y) = ⟨d.items.set (d.items.length - 1) y⟩) ∧ back none = d ⦄ := by
  simp [VecDeque.back_mut, VecDeque.lend, List.getLast?_eq_getElem?]
@[step] theorem deque_index_spec (i : Usize) (h : i.val < d.items.length) :
    VecDeque.Insts.CoreOpsIndexIndexUsizeT.index d i ⦃ r => r = d.items[i.val] ⦄ := by
  simp [VecDeque.Insts.CoreOpsIndexIndexUsizeT.index, h]
@[step] theorem deque_index_mut_spec (i : Usize) (h : i.val < d.items.length) :
    VecDeque.Insts.CoreOpsIndexIndexMutUsizeT.index_mut d i ⦃ r back =>
      r = d.items[i.val] ∧ ∀ y, back y = ⟨d.items.set i.val y⟩ ⦄ := by
  simp [VecDeque.Insts.CoreOpsIndexIndexMutUsizeT.index_mut, h]
@[step] theorem deque_insert_spec (i : Usize) (x : T) (h : i.val ≤ d.items.length) :
    d.insert i x ⦃ r => r.items = d.items.take i.val ++ x :: d.items.drop i.val ⦄ := by simp [VecDeque.insert, h]
@[step] theorem deque_remove_spec (i : Usize) :
    d.remove i ⦃ r d' => r = d.items[i.val]? ∧ d'.items = d.items.eraseIdx i.val ⦄ := by simp [VecDeque.remove]
theorem deque_retain_spec (inst : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool)
    (h : ∀ x ∈ d.items, inst.call_mut f x = ok (p x, f)) : VecDeque.retain inst d f ⦃ r => r.items = d.items.filter p ⦄ := by
  obtain ⟨m, e, hm⟩ := kept_eq inst f p d.items h
  simp [VecDeque.retain, e, hm]
@[step] theorem deque_contains_spec (i : core.cmp.PartialEq T T) [h : Same i] (x : T) :
    VecDeque.contains i d x ⦃ r => r = true ↔ x ∈ d.items ⦄ := by
  unfold VecDeque.contains
  induction d.items with
  | nil => simp [holds]
  | cons y l ih =>
    obtain ⟨c, e, hc⟩ := h.eq y x
    rw [holds, e, bind_tc_ok]
    cases c
    · exact spec_mono ih fun r hr => by simp_all [@eq_comm _ x y]
    · simp_all
@[step] theorem deque_clone_spec (i : core.clone.Clone T) [Copies i] (c : core.clone.Clone A) :
    VecDeque.Insts.CoreCloneClone.clone i c d ⦃ r => r = d ⦄ := by simp [VecDeque.Insts.CoreCloneClone.clone, cloned_eq]
@[step] theorem deque_eq_spec (i : core.cmp.PartialEq T T) [Same i] (e : VecDeque T A) :
    VecDeque.Insts.CoreCmpPartialEqVecDeque.eq i d e ⦃ r => r = true ↔ d.items = e.items ⦄ := sameList_spec i _ _
@[step] theorem deque_iter_spec : d.iter ⦃ r => r.items = d.items ⦄ := by simp [VecDeque.iter]
@[step] theorem deque_shared_iter_spec :
    SharedAVecDeque.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter d ⦃ r => r.items = d.items ⦄ := by
  simp [SharedAVecDeque.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
@[step] theorem deque_into_iter_spec :
    VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter d ⦃ r => r.items = d.items ⦄ := by
  simp [VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
@[step] theorem deque_iter_mut_spec : d.iter_mut ⦃ r back => r.items = d.items ∧ ∀ it, (back it).items = it.items ⦄ := by
  simp [VecDeque.iter_mut]
theorem yields_dequeIter (it : iter.Iter T) :
    Yields iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it it.items :=
  yields_of iter.Iter.items iter.Iter.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_dequeIntoIter (it : into_iter.IntoIter T A) :
    Yields into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it it.items :=
  yields_of into_iter.IntoIter.items into_iter.IntoIter.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
@[step] theorem deque_iter_next_spec (it : iter.Iter T) : iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it
    ⦃ r it' => r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
@[step] theorem deque_intoIter_next_spec (it : into_iter.IntoIter T A) :
    into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

end Refine.Maps
