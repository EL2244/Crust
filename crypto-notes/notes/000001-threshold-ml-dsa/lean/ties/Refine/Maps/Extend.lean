import Refine.Maps.Deque
import Refine.Maps.Set
import Rust.Std.Extra.Extend
import Rust.Std.Extra.IterOver
/-! # extend, collect into a set, drain, max and min -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open alloc.collections core.ops.range Rust

variable {T A I J κ : Type}

theorem gathered_eq {it : It I T} {a l} (h : Yields it.next a l) (acc : List T) :
    core.iter.gathered it a acc = ok (acc ++ l) := by
  induction h generalizing acc with
  | nil e => rw [core.iter.gathered, e]; simp
  | cons e _ ih => rw [core.iter.gathered, e]; simp [ih]
/-- The value x can be run through, and gives the items l. -/
def Gives (inst : core.iter.traits.collect.IntoIterator I T J) (x : I) (l : List T) : Prop :=
  ∃ it, inst.into_iter x = ok it ∧ Yields inst.iteratorInst.next it l
theorem Gives.items {inst : core.iter.traits.collect.IntoIterator I T J} {x l} (h : Gives inst x l) :
    core.iter.itemsOf inst x = ok l := by
  obtain ⟨it, e, hy⟩ := h
  simp [core.iter.itemsOf, e, gathered_eq hy]
theorem vec_extend_spec (inst : core.iter.traits.collect.IntoIterator I T J) (v : alloc.vec.Vec T) (x : I) (l : List T)
    (h : Gives inst x l) (hl : v.val.length + l.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend A inst v x ⦃ r => r.val = v.val ++ l ⦄ := by
  simp [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend, h.items, hl]
theorem deque_extend_spec (inst : core.iter.traits.collect.IntoIterator I T J) (d : vec_deque.VecDeque T A) (x : I)
    (l : List T) (h : Gives inst x l) :
    vec_deque.VecDeque.Insts.CoreIterTraitsCollectExtend.extend inst d x ⦃ r => r.items = d.items ++ l ⦄ := by
  simp [vec_deque.VecDeque.Insts.CoreIterTraitsCollectExtend.extend, h.items]
theorem drained_spec {R} (inst : RangeBounds R Usize) (l : List T) (r : R) (i j) (hi : inst.start_bound r = ok i)
    (hj : inst.end_bound r = ok j) (a b : ℕ) (ha : bytes.bytes.Bytes.first i = a) (hb : bytes.bytes.Bytes.past l.length j = b)
    (h : a ≤ b ∧ b ≤ l.length) :
    alloc.drained inst l r ⦃ x y => x = (l.take b).drop a ∧ y.val = l.take a ++ l.drop b ⦄ := by
  subst ha hb
  simp [alloc.drained, hi, hj, h]
@[step] theorem vec_drain_to_spec (v : alloc.vec.Vec T) (r : Std.core.ops.range.RangeTo Usize) (h : r.«end».val ≤ v.val.length) :
    alloc.vec.Vec.drain A ⟨RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound, RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound⟩
      v r ⦃ it v' => it.items = v.val.take r.«end».val ∧ v'.val = v.val.drop r.«end».val ⦄ := by
  unfold alloc.vec.Vec.drain
  refine spec_bind (drained_spec _ _ r _ _ rfl rfl 0 r.«end».val rfl rfl ⟨Nat.zero_le _, h⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩; simp_all
@[step] theorem vec_drain_full_spec (v : alloc.vec.Vec T) (r : Std.core.ops.range.RangeFull) :
    alloc.vec.Vec.drain A ⟨RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound Usize,
      RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound Usize⟩ v r ⦃ it v' => it.items = v.val ∧ v'.val = [] ⦄ := by
  unfold alloc.vec.Vec.drain
  refine spec_bind (drained_spec _ _ r _ _ rfl rfl 0 v.val.length rfl rfl ⟨Nat.zero_le _, le_rfl⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩; simp_all
@[step] theorem deque_drain_full_spec (d : vec_deque.VecDeque T A) (r : Std.core.ops.range.RangeFull) :
    vec_deque.VecDeque.drain ⟨RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound Usize,
      RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound Usize⟩ d r ⦃ it d' => it.items = d.items ∧ d'.items = [] ⦄ := by
  unfold vec_deque.VecDeque.drain
  refine spec_bind (drained_spec _ _ r _ _ rfl rfl 0 d.items.length rfl rfl ⟨Nat.zero_le _, le_rfl⟩) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩; simp_all
theorem yields_vecDrain (it : alloc.vec.drain.Drain T A) :
    Yields alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next it it.items :=
  yields_of alloc.vec.drain.Drain.items alloc.vec.drain.Drain.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_dequeDrain (it : vec_deque.drain.Drain T A) :
    Yields vec_deque.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next it it.items :=
  yields_of vec_deque.drain.Drain.items vec_deque.drain.Drain.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl

variable [Keyed T κ] [LinearOrder κ]
theorem inserted_spec (c : core.clone.Clone A) (o : core.cmp.Ord T) [Cmp o] : ∀ (l : List T) (s : btree.set.BTreeSet T A),
    Ascends s.items → btree.set.inserted c o s l ⦃ r => r.items = l.foldl add s.items ∧ Ascends r.items ⦄
  | [], _, h => (spec_ok _).2 ⟨rfl, h⟩
  | x :: l, s, h => by
    rw [btree.set.inserted]
    step as ⟨b, s', _, hs⟩
    exact spec_mono (inserted_spec c o l s' (hs ▸ h.add x)) fun r hr => by simpa [hs] using hr
theorem mem_foldl_add {x : T} : ∀ (l s : List T), x ∈ l.foldl add s ↔ x ∈ s ∨ x ∈ l
  | [], _ => by simp
  | y :: l, s => by rw [List.foldl_cons, mem_foldl_add l, mem_add, List.mem_cons]; tauto
theorem set_extend_spec (o : core.cmp.Ord T) [Cmp o] (c : core.clone.Clone A)
    (inst : core.iter.traits.collect.IntoIterator I T J) (s : btree.set.BTreeSet T A) (x : I) (l : List T)
    (h : Gives inst x l) (hs : Ascends s.items) : btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend o c inst s x
      ⦃ r => r.items = l.foldl add s.items ∧ Ascends r.items ⦄ := by
  simpa [btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend, h.items] using inserted_spec c o l s hs
theorem found_item (l : List T) (x : T) : (l.find? (key · = key x)).getD x = x := by
  cases e : l.find? (key · = key x) with
  | none => rfl
  | some y => exact key_inj.1 (by simpa using List.find?_some e)
theorem set_joined_spec (o : core.cmp.Ord T) [Cmp o] : ∀ (n l : List T), Ascends l →
    btree.set.joined o l n ⦃ r => r = n.foldl add l ∧ Ascends r ⦄
  | [], _, h => (spec_ok _).2 ⟨rfl, h⟩
  | x :: n, l, h => by
    rw [btree.set.joined, set_split_eq _ _ (cmp_eq o x) _ h, bind_tc_ok]
    show btree.set.joined o (_ ++ (l.find? (key · = key x)).getD x :: _) n ⦃ _ ⦄
    rw [found_item]
    exact set_joined_spec o n (add l x) (h.add x)
@[step] theorem set_append_spec (c c' : core.clone.Clone A) (o : core.cmp.Ord T) [Cmp o] (s t : btree.set.BTreeSet T A)
    (h : Ascends s.items) : btree.set.BTreeSet.append c o c' s t ⦃ s' t' =>
      s'.items = t.items.foldl add s.items ∧ Ascends s'.items ∧ t'.items = [] ⦄ := by
  unfold btree.set.BTreeSet.append
  exact spec_bind (set_joined_spec o t.items s.items h) fun l hl => (spec_ok _).2 ⟨hl.1, hl.2, rfl⟩
theorem replaced_spec (o : core.cmp.Ord T) [Cmp o] : ∀ (n l : List T), Ascends l →
    btree.set.replaced o l n ⦃ r => r = n.foldl add l ∧ Ascends r ⦄
  | [], _, h => (spec_ok _).2 ⟨rfl, h⟩
  | x :: n, l, h => by
    rw [btree.set.replaced, set_split_eq _ _ (cmp_eq o x) _ h, bind_tc_ok]
    exact replaced_spec o n (add l x) (h.add x)
theorem set_from_iter_spec (o : core.cmp.Ord T) [Cmp o] (inst : core.iter.traits.collect.IntoIterator I T J) (x : I)
    (l : List T) (h : Gives inst x l) : btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter o inst x
      ⦃ r => r.items = l.foldl add [] ∧ Ascends r.items ⦄ := by
  simp only [btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter, h.items, bind_tc_ok]
  exact spec_bind (replaced_spec o l [] ascends_nil) fun m hm => (spec_ok _).2 hm
theorem bestFrom_eq {it : It I T} (o : core.cmp.Ord T) [Cmp o] (stays : Ordering → Bool) {a l} (h : Yields it.next a l)
    (best : T) : core.iter.traits.iterator.Iterator.bestFrom it o stays a best =
      ok (l.foldl (fun b x => if stays (rank (key b) (key x)) then b else x) best) := by
  induction h generalizing best with
  | nil e => rw [core.iter.traits.iterator.Iterator.bestFrom, e]; simp
  | cons e _ ih => rw [core.iter.traits.iterator.Iterator.bestFrom, e]; simp [cmp_eq o, ih]
omit [LinearOrder κ] in
theorem foldl_best {R : κ → κ → Prop} (refl : ∀ a, R a a)
    (trans : ∀ a b c, R a b → R b c → R a c) (q : T → T → Bool) (hq : ∀ b x, (q b x → R (key b) (key x)) ∧
      (¬ q b x → R (key x) (key b))) : ∀ (l : List T) (best : T),
    let r := l.foldl (fun b x => if q b x then b else x) best
    r ∈ best :: l ∧ ∀ y ∈ best :: l, R (key r) (key y)
  | [], best => by simp [refl]
  | x :: l, best => by
    obtain ⟨h1, h2⟩ := foldl_best refl trans q hq l (if q best x then best else x)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp] at h1 h2 ⊢
    by_cases e : q best x <;> simp only [e, if_true, if_false, Bool.false_eq_true] at h1 h2 ⊢
    · exact ⟨by tauto, h2.1, trans _ _ _ h2.1 ((hq _ _).1 e), h2.2⟩
    · exact ⟨by tauto, trans _ _ _ h2.1 ((hq _ _).2 e), h2.1, h2.2⟩
/-- max gives an item that no item passes. -/
theorem max_spec {it : It I T} (o : core.cmp.Ord T) [Cmp o] {a l} (h : Yields it.next a l) :
    core.iter.traits.iterator.Iterator.max.default it o a ⦃ r =>
      (r = none ↔ l = []) ∧ ∀ x ∈ r, x ∈ l ∧ ∀ y ∈ l, key y ≤ key x ⦄ := by
  cases h with
  | nil e => simp [core.iter.traits.iterator.Iterator.max.default, e]
  | cons e h =>
    simpa [core.iter.traits.iterator.Iterator.max.default, e, bestFrom_eq o _ h] using
      foldl_best (T := T) (R := fun a b : κ => b ≤ a) (fun _ => le_rfl) (fun _ _ _ f g => g.trans f)
        (fun b x => decide (key x < key b)) (fun _ _ => ⟨fun f => by simpa using le_of_lt (by simpa using f),
          fun f => by simpa using f⟩) _ _
/-- min gives an item that passes no item. -/
theorem min_spec {it : It I T} (o : core.cmp.Ord T) [Cmp o] {a l} (h : Yields it.next a l) :
    core.iter.traits.iterator.Iterator.min.default it o a ⦃ r =>
      (r = none ↔ l = []) ∧ ∀ x ∈ r, x ∈ l ∧ ∀ y ∈ l, key x ≤ key y ⦄ := by
  cases h with
  | nil e => simp [core.iter.traits.iterator.Iterator.min.default, e]
  | cons e h =>
    simpa [core.iter.traits.iterator.Iterator.min.default, e, bestFrom_eq o _ h] using
      foldl_best (T := T) (R := fun a b : κ => a ≤ b) (fun _ => le_rfl) (fun _ _ _ f g => f.trans g)
        (fun b x => decide (key b ≤ key x)) (fun _ _ => ⟨fun f => by simpa using f,
          fun f => le_of_not_ge (by simpa using f)⟩) _ _

end Refine.Maps
