import Refine.Maps.Keep
import Refine.Maps.MapMore
/-! # BTreeSet read as a list of rising items

On such a list, contains is membership, insert is add and remove is cut. -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open alloc.collections alloc.collections.btree.set core.ops.range Rust

variable {T A Q F κ : Type}

section plain
variable (c c' : core.clone.Clone A) (o : core.cmp.Ord T) (s : BTreeSet T A)
@[step] theorem set_new_spec : BTreeSetTGlobal.new T ⦃ r => r.items = [] ⦄ := by simp [BTreeSetTGlobal.new]
@[step] theorem set_default_spec : BTreeSetTGlobal.Insts.CoreDefaultDefault.default T ⦃ r => r.items = [] ⦄ := by
  simp [BTreeSetTGlobal.Insts.CoreDefaultDefault.default]
@[step] theorem set_clear_spec : BTreeSet.clear c c' s ⦃ r => r.items = [] ⦄ := by simp [BTreeSet.clear]
@[step] theorem set_is_empty_spec : BTreeSet.is_empty c s ⦃ r => r = s.items.isEmpty ⦄ := by simp [BTreeSet.is_empty]
@[step] theorem set_len_spec (h : s.items.length ≤ Usize.max) : BTreeSet.len c s ⦃ r => r.val = s.items.length ⦄ :=
  (spec_ok _).2 (usize_mk_val _ h)
@[step] theorem set_first_spec : BTreeSet.first c o s ⦃ r => r = s.items.head? ⦄ := by simp [BTreeSet.first]
@[step] theorem set_last_spec : BTreeSet.last c o s ⦃ r => r = s.items.getLast? ⦄ := by simp [BTreeSet.last]
@[step] theorem set_pop_first_spec :
    BTreeSet.pop_first c o s ⦃ r s' => r = s.items.head? ∧ s'.items = s.items.tail ⦄ := by simp [BTreeSet.pop_first]
@[step] theorem set_pop_last_spec :
    BTreeSet.pop_last c o s ⦃ r s' => r = s.items.getLast? ∧ s'.items = s.items.dropLast ⦄ := by simp [BTreeSet.pop_last]
theorem set_retain_spec (inst : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool)
    (h : ∀ x ∈ s.items, inst.call_mut f x = ok (p x, f)) : BTreeSet.retain c o inst s f ⦃ r => r.items = s.items.filter p ⦄ := by
  obtain ⟨m, e, hm⟩ := kept_eq inst f p s.items h
  simp [BTreeSet.retain, e, hm]
@[step] theorem set_clone_spec (i : core.clone.Clone T) [Copies i] :
    BTreeSet.Insts.CoreCloneClone.clone i c s ⦃ r => r = s ⦄ := by simp [BTreeSet.Insts.CoreCloneClone.clone, cloned_eq]
@[step] theorem set_eq_spec (i : core.cmp.PartialEq T T) [Same i] (t : BTreeSet T A) :
    BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq i c s t ⦃ r => r = true ↔ s.items = t.items ⦄ := sameList_spec i _ _
@[step] theorem set_iter_spec : BTreeSet.iter c s ⦃ r => r.items = s.items ⦄ := by simp [BTreeSet.iter]
@[step] theorem set_shared_iter_spec :
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter c s ⦃ r => r.items = s.items ⦄ := by
  simp [SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
@[step] theorem set_into_iter_spec :
    BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter c s ⦃ r => r.items = s.items ⦄ := by
  simp [BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter]
theorem yields_setIter (it : btree.set.Iter T) :
    Yields btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it it.items :=
  yields_of btree.set.Iter.items btree.set.Iter.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_setIntoIter (it : btree.set.IntoIter T A) :
    Yields (btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next c) it it.items :=
  yields_of btree.set.IntoIter.items btree.set.IntoIter.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_setRange (it : btree.set.Range T) :
    Yields btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it it.items :=
  yields_of btree.set.Range.items btree.set.Range.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
@[step] theorem set_iter_next_spec (it : btree.set.Iter T) :
    btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
@[step] theorem set_iter_next_back_spec (it : btree.set.Iter T) :
    btree.set.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [btree.set.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back]
@[step] theorem set_range_next_spec (it : btree.set.Range T) :
    btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
@[step] theorem set_range_next_back_spec (it : btree.set.Range T) :
    btree.set.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [btree.set.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back]
@[step] theorem set_intoIter_next_spec (it : btree.set.IntoIter T A) :
    btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next c it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
end plain

variable [Keyed T κ] [LinearOrder κ]
/-- The items rise strictly. -/
def Ascends (l : List T) : Prop := l.Pairwise fun a b => key a < key b
/-- The list with the item x at its place. -/
def add (l : List T) (x : T) : List T := l.filter (key · < key x) ++ x :: l.filter (key x < key ·)
/-- The list with no item at c. -/
def cut (l : List T) (c : κ) : List T := l.filter (key · ≠ c)
/-- Whether an item lies at c. -/
def has (l : List T) (c : κ) : Bool := l.any (key · = c)

@[simp] theorem ascends_nil : Ascends ([] : List T) := List.Pairwise.nil
theorem ascends_cons {x : T} {l} : Ascends (x :: l) ↔ (∀ y ∈ l, key x < key y) ∧ Ascends l := List.pairwise_cons
theorem Ascends.sublist {l m : List T} (h : Ascends l) (s : m.Sublist l) : Ascends m := List.Pairwise.sublist s h
theorem Ascends.filter {l : List T} (h : Ascends l) (p) : Ascends (l.filter p) := h.sublist List.filter_sublist
theorem Ascends.tail {l : List T} (h : Ascends l) : Ascends l.tail := h.sublist (List.tail_sublist l)
theorem Ascends.dropLast {l : List T} (h : Ascends l) : Ascends l.dropLast := h.sublist (List.dropLast_sublist l)
theorem Ascends.cut {l : List T} (h : Ascends l) (c : κ) : Ascends (cut l c) := h.filter _
theorem Ascends.nodup {l : List T} (h : Ascends l) : l.Nodup := List.Pairwise.imp (fun e f => by simp [f] at e) h
theorem Rises.keys {V} {l : List (T × V)} (h : Rises l) : Ascends (l.map (·.1)) := List.pairwise_map.2 h
theorem Ascends.add {l : List T} (h : Ascends l) (x : T) : Ascends (add l x) := by
  unfold Maps.add Ascends
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2, h.filter _⟩, fun a ha b hb => ?_⟩
  have ha : key a < key x := by simpa using (List.mem_filter.1 ha).2
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha
  · exact lt_trans ha (by simpa using (List.mem_filter.1 hb).2)
theorem has_iff {l : List T} {x : T} : has l (key x) ↔ x ∈ l := by simp [has, key_inj]
theorem mem_add {l : List T} {x y : T} : y ∈ add l x ↔ y = x ∨ y ∈ l := by
  simp only [add, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  rcases lt_trichotomy (key y) (key x) with e | e | e
  · simp [e, not_lt_of_gt e, show y ≠ x from fun f => by simp [f] at e]
  · simp [key_inj.1 e]
  · simp [e, not_lt_of_gt e]
theorem mem_cut {l : List T} {c : κ} {y : T} : y ∈ cut l c ↔ y ∈ l ∧ key y ≠ c := by simp [cut]
theorem Ascends.ext {l m : List T} (hl : Ascends l) (hm : Ascends m) (h : ∀ x, x ∈ l ↔ x ∈ m) : l = m :=
  List.Pairwise.eq_of_mem_iff (r := fun a b : T => key a < key b) hl hm h
theorem Ascends.add_same {l : List T} (h : Ascends l) {x : T} (hx : x ∈ l) : Maps.add l x = l :=
  (h.add x).ext h fun y => by rw [mem_add]; exact ⟨fun e => e.elim (· ▸ hx) id, .inr⟩
theorem Ascends.length_add {l : List T} (h : Ascends l) (x : T) :
    (Maps.add l x).length = l.length + if has l (key x) then 0 else 1 := by
  split_ifs with e
  · rw [h.add_same (has_iff.1 e), Nat.add_zero]
  · have : (Maps.add l x).Perm (x :: l) := (List.perm_ext_iff_of_nodup (h.add x).nodup
      (List.nodup_cons.2 ⟨fun f => e (has_iff.2 f), h.nodup⟩)).2 fun y => by rw [mem_add, List.mem_cons]
    simpa using this.length_eq
theorem length_cut_le (l : List T) (c : κ) : (cut l c).length ≤ l.length := List.length_filter_le ..

theorem set_split_eq (f : T → Result Ordering) (c : κ) (hf : ∀ x, f x = ok (rank c (key x))) :
    ∀ l : List T, Ascends l → split f l = ok (l.filter (key · < c), l.find? (key · = c), l.filter (c < key ·))
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := ascends_cons.1 h
    rw [split, hf]
    rcases lt_trichotomy (key x) c with e | e | e
    · simp [rank_gt e, set_split_eq f c hf l hl, e, ne_of_lt e, not_lt_of_gt e]
    · have h1 : l.filter (key · < c) = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e ▸ hx y hy).le
      have h3 : l.filter (c < key ·) = l := List.filter_eq_self.2 fun y hy => by simpa using e ▸ hx y hy
      simp [e, h1, h3]
    · have h1 : l.filter (key · < c) = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e.trans (hx y hy)).le
      have h2 : l.find? (key · = c) = none := List.find?_eq_none.2 fun y hy => by simpa using ne_of_gt (e.trans (hx y hy))
      have h3 : l.filter (c < key ·) = l := List.filter_eq_self.2 fun y hy => by simpa using e.trans (hx y hy)
      simp [rank_lt e, e, ne_of_gt e, not_lt_of_gt e, h1, h2, h3]
theorem Ascends.join {l : List T} (h : Ascends l) (q : κ → Prop) [DecidablePred q] (m : List T)
    (hm : Ascends m) (e : ∀ y, y ∈ m ↔ y ∈ l ∧ q (key y)) : m = l.filter fun y => q (key y) :=
  hm.ext (h.filter _) fun y => by simp [e]
theorem Ascends.cut_eq {l : List T} (h : Ascends l) (c : κ) :
    l.filter (key · < c) ++ l.filter (c < key ·) = Maps.cut l c := by
  refine Ascends.ext ?_ (h.cut c) fun y => by simp [Maps.cut, ← and_or_left, lt_or_lt_iff_ne]
  refine List.pairwise_append.2 ⟨h.filter _, h.filter _, fun a ha b hb => ?_⟩
  exact lt_trans (by simpa using (List.mem_filter.1 ha).2) (by simpa using (List.mem_filter.1 hb).2 : c < key b)

@[step] theorem set_insert_spec (c : core.clone.Clone A) (o : core.cmp.Ord T) [Cmp o] (s : BTreeSet T A) (x : T)
    (h : Ascends s.items) : BTreeSet.insert c o s x ⦃ r s' => r = !has s.items (key x) ∧ s'.items = add s.items x ⦄ := by
  rw [BTreeSet.insert, set_split_eq _ _ (cmp_eq o x) _ h, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, ?_⟩
  · cases e : s.items.find? (key · = key x) <;> simp_all [has]
    exact ⟨_, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  · cases e : s.items.find? (key · = key x) with
    | none => rfl
    | some y => rw [← key_inj.1 (by simpa using List.find?_some e : key y = key x)]; rfl
theorem find_isSome (l : List T) (c : κ) : (l.find? (key · = c)).isSome = has l c := by
  rw [has, Bool.eq_iff_iff]; simp
@[step] theorem is_subset_spec (c : core.clone.Clone A) (o : core.cmp.Ord T) [Cmp o] (s t : BTreeSet T A)
    (h : Ascends t.items) : BTreeSet.is_subset c o s t ⦃ r => r = true ↔ s.items ⊆ t.items ⦄ := by
  unfold BTreeSet.is_subset
  induction s.items with
  | nil => simp [holdsAll]
  | cons x l ih =>
    rw [holdsAll, set_split_eq _ _ (cmp_eq o x) _ h, bind_tc_ok]
    show (if (t.items.find? (key · = key x)).isSome then _ else _) ⦃ _ ⦄
    rw [find_isSome]
    split_ifs with e <;> rw [has_iff] at e
    · exact spec_mono ih fun r hr => by simp [hr, e]
    · simp [e]

variable [Keyed Q κ] (c : core.clone.Clone A) (bo : core.borrow.Borrow T Q) (oT : core.cmp.Ord T) (o : core.cmp.Ord Q)
  [Lends bo] [Cmp o] (s : BTreeSet T A) (q : Q) (h : Ascends s.items)
include h
theorem set_at_eq : s.at bo o q = ok (s.items.filter (key · < key q), s.items.find? (key · = key q),
    s.items.filter (key q < key ·)) := set_split_eq _ _ (lent_cmp bo o q) _ h
@[step] theorem set_contains_spec : BTreeSet.contains c bo oT o s q ⦃ r => r = has s.items (key q) ⦄ := by
  simp only [BTreeSet.contains, set_at_eq bo o s q h, bind_tc_ok]; exact (spec_ok _).2 (find_isSome ..)
@[step] theorem set_get_spec : BTreeSet.get c bo oT o s q ⦃ r => r = s.items.find? (key · = key q) ⦄ := by
  simp [BTreeSet.get, set_at_eq bo o s q h]
@[step] theorem set_remove_spec :
    BTreeSet.remove c bo oT o s q ⦃ r s' => r = has s.items (key q) ∧ s'.items = cut s.items (key q) ⦄ := by
  simp only [BTreeSet.remove, set_at_eq bo o s q h, bind_tc_ok]
  exact (spec_ok _).2 ⟨find_isSome .., h.cut_eq _⟩
@[step] theorem set_split_off_spec (c' : core.clone.Clone A) : BTreeSet.split_off c o bo oT c' s q ⦃ r s' =>
    r.items = s.items.filter (key q ≤ key ·) ∧ s'.items = s.items.filter (key · < key q) ⦄ := by
  simp only [BTreeSet.split_off, set_at_eq bo o s q h, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, rfl⟩
  show (s.items.find? (key · = key q)).toList ++ _ = _
  cases e : s.items.find? (key · = key q) with
  | none =>
    refine List.filter_congr fun y hy => ?_
    have : key y ≠ key q := by simpa using List.find?_eq_none.1 e y hy
    simp [lt_iff_le_and_ne, this.symm]
  | some x =>
    have hx : key x = key q := by simpa using List.find?_some e
    refine h.join (key q ≤ ·) _ (ascends_cons.2 ⟨fun y hy => ?_, h.filter _⟩) fun y => ?_
    · simpa [hx] using (List.mem_filter.1 hy).2
    · simp only [Option.toList_some, List.singleton_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨List.mem_of_find?_eq_some e, hx.ge⟩
        · exact ⟨a, b.le⟩
      · rintro ⟨a, b⟩
        exact b.eq_or_lt.elim (fun f => .inl (key_inj.1 (f.symm.trans hx.symm))) fun f => .inr ⟨a, f⟩
theorem set_range_spec {R} (inst : RangeBounds R Q) (r : R) (a b : Bound Q) (ha : inst.start_bound r = ok a)
    (hb : inst.end_bound r = ok b) (hab : Forwards a b) : BTreeSet.range c o bo oT inst s r ⦃ it =>
      it.items = s.items.filter fun x => after a (key x) && until_ b (key x) ⦄ := by
  simp [BTreeSet.range, within_eq o _ (fun x : T => key x) (borrow_eq bo) inst r a b ha hb hab _ h]

end Refine.Maps
