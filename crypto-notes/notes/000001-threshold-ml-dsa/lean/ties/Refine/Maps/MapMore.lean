import Refine.Maps.Map
/-! # More of BTreeMap: ends, entries, iterators, ranges, copies and loops -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow
namespace Refine.Maps
open alloc.collections alloc.collections.btree.map core.ops.range Rust

variable {K V A T F κ : Type}

section plain
variable (c : core.clone.Clone A) (o : core.cmp.Ord K) (m : BTreeMap K V A)
@[step] theorem new_spec : BTreeMapKVGlobal.new K V ⦃ r => r.items = [] ⦄ := by simp [BTreeMapKVGlobal.new]
@[step] theorem clear_spec : BTreeMap.clear c m ⦃ r => r.items = [] ⦄ := by simp [BTreeMap.clear]
@[step] theorem is_empty_spec : BTreeMap.is_empty c m ⦃ r => r = m.items.isEmpty ⦄ := by simp [BTreeMap.is_empty]
@[step] theorem len_spec (h : m.items.length ≤ Usize.max) : BTreeMap.len c m ⦃ r => r.val = m.items.length ⦄ := by
  exact (spec_ok _).2 (usize_mk_val _ h)
@[step] theorem first_key_value_spec : BTreeMap.first_key_value c o m ⦃ r => r = m.items.head? ⦄ := by
  simp [BTreeMap.first_key_value]
@[step] theorem last_key_value_spec : BTreeMap.last_key_value c o m ⦃ r => r = m.items.getLast? ⦄ := by
  simp [BTreeMap.last_key_value]
@[step] theorem pop_first_spec : BTreeMap.pop_first c o m ⦃ r m' => r = m.items.head? ∧ m'.items = m.items.tail ⦄ := by
  simp [BTreeMap.pop_first]
@[step] theorem pop_last_spec :
    BTreeMap.pop_last c o m ⦃ r m' => r = m.items.getLast? ∧ m'.items = m.items.dropLast ⦄ := by simp [BTreeMap.pop_last]
@[step] theorem or_insert_spec (e : entry.Entry K V A) (d : V) :
    entry.Entry.or_insert o c e d ⦃ r back => r = e.value.getD d ∧ ∀ v, back v = ⟨e.key, some v⟩ ⦄ := by
  simp [entry.Entry.or_insert]
theorem or_default_spec (i : core.default.Default V) (e : entry.Entry K V A) (d : V) (hd : i.default = ok d) :
    entry.Entry.or_default o i c e ⦃ r back => r = e.value.getD d ∧ ∀ v, back v = ⟨e.key, some v⟩ ⦄ := by
  cases h : e.value <;> simp [entry.Entry.or_default, h, hd]
theorem or_insert_with_spec (i : core.ops.function.FnOnce F Unit V) (e : entry.Entry K V A) (f : F) (d : V)
    (hd : i.call_once f () = ok d) :
    entry.Entry.or_insert_with o c i e f ⦃ r back => r = e.value.getD d ∧ ∀ v, back v = ⟨e.key, some v⟩ ⦄ := by
  cases h : e.value <;> simp [entry.Entry.or_insert_with, h, hd]
@[step] theorem iter_spec : BTreeMap.iter c m ⦃ r => r.items = m.items ⦄ := by simp [BTreeMap.iter]
@[step] theorem shared_iter_spec :
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter c m ⦃ r =>
      r.items = m.items ⦄ := by
  simp [SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
@[step] theorem into_iter_spec :
    BTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter c m ⦃ r => r.items = m.items ⦄ := by
  simp [BTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter]
@[step] theorem keys_spec : BTreeMap.keys c m ⦃ r => r.items = m.items.map (·.1) ⦄ := by simp [BTreeMap.keys]
@[step] theorem values_spec : BTreeMap.values c m ⦃ r => r.items = m.items.map (·.2) ⦄ := by simp [BTreeMap.values]
@[step] theorem into_keys_spec : BTreeMap.into_keys c m ⦃ r => r.items = m.items.map (·.1) ⦄ := by
  simp [BTreeMap.into_keys]
@[step] theorem into_values_spec : BTreeMap.into_values c m ⦃ r => r.items = m.items.map (·.2) ⦄ := by
  simp [BTreeMap.into_values]
@[step] theorem iter_mut_spec :
    BTreeMap.iter_mut c m ⦃ r back => r.items = m.items ∧ ∀ it, (back it).items = it.items ⦄ := by simp [BTreeMap.iter_mut]
@[step] theorem values_mut_spec :
    BTreeMap.values_mut c m ⦃ r back => r.items = m.items ∧ ∀ it, (back it).items = it.items ⦄ := by
  simp [BTreeMap.values_mut]
theorem cloneItems_eq (k : core.clone.Clone K) (v : core.clone.Clone V) [Copies k] [Copies v] :
    ∀ l : List (K × V), cloneItems k v l = ok l
  | [] => rfl
  | (x, y) :: l => by simp [cloneItems, clone_eq k, clone_eq v, cloneItems_eq k v l]
@[step] theorem clone_spec (k : core.clone.Clone K) (v : core.clone.Clone V) [Copies k] [Copies v] :
    BTreeMap.Insts.CoreCloneClone.clone k v c m ⦃ r => r = m ⦄ := by
  simp [BTreeMap.Insts.CoreCloneClone.clone, cloneItems_eq]
end plain

/-! ## Iterators

An iterator whose next gives the head and keeps the tail of its list yields that list, so Rust.yields_loop serves its
loops. -/
theorem yields_of {I : Type} (items : I → List T) (mk : List T → I) (h : ∀ l, items (mk l) = l)
    {next : I → Result (Option T × I)} (hn : ∀ it, next it = ok ((items it).head?, mk (items it).tail)) :
    ∀ (l : List T) (it : I), items it = l → Yields next it l
  | [], it, e => .nil (by rw [hn, e]; rfl)
  | x :: l, it, e => .cons (by rw [hn, e]; rfl) (yields_of items mk h hn l _ (h _))
theorem yields_iter (it : Iter K V) :
    Yields Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it it.items :=
  yields_of Iter.items Iter.mk (fun _ => rfl) (fun ⟨l⟩ => by cases l <;> rfl) _ _ rfl
theorem yields_keys (it : Keys K V) : Yields Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next it it.items :=
  yields_of Keys.items Keys.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_values (it : Values K V) : Yields Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next it it.items :=
  yields_of Values.items Values.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_intoIter (c : core.clone.Clone A) (it : IntoIter K V A) :
    Yields (IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next c) it it.items :=
  yields_of IntoIter.items IntoIter.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_intoKeys (c : core.clone.Clone A) (it : IntoKeys K V A) :
    Yields (IntoKeys.Insts.CoreIterTraitsIteratorIterator.next c) it it.items :=
  yields_of IntoKeys.items IntoKeys.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_intoValues (c : core.clone.Clone A) (it : IntoValues K V A) :
    Yields (IntoValues.Insts.CoreIterTraitsIteratorIterator.next c) it it.items :=
  yields_of IntoValues.items IntoValues.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
theorem yields_mapRange (it : btree.map.Range K V) :
    Yields btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it it.items :=
  yields_of btree.map.Range.items btree.map.Range.mk (fun _ => rfl) (fun _ => rfl) _ _ rfl
@[step] theorem iter_next_spec (it : Iter K V) : Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
    ⦃ r it' => r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  obtain ⟨_ | _⟩ := it <;> simp [Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
@[step] theorem iter_next_back_spec (it : Iter K V) :
    Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back]
@[step] theorem keys_next_spec (it : Keys K V) :
    Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next]
@[step] theorem keys_next_back_spec (it : Keys K V) :
    Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back]
@[step] theorem values_next_spec (it : Values K V) :
    Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]
@[step] theorem values_next_back_spec (it : Values K V) :
    Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back]
@[step] theorem range_next_spec (it : btree.map.Range K V) :
    btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
@[step] theorem range_next_back_spec (it : btree.map.Range K V) :
    btree.map.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back it ⦃ r it' =>
      r = it.items.getLast? ∧ it'.items = it.items.dropLast ⦄ := by
  simp [btree.map.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back]
@[step] theorem intoIter_next_spec (c : core.clone.Clone A) (it : IntoIter K V A) :
    IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next c it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next]
@[step] theorem intoKeys_next_spec (c : core.clone.Clone A) (it : IntoKeys K V A) :
    IntoKeys.Insts.CoreIterTraitsIteratorIterator.next c it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [IntoKeys.Insts.CoreIterTraitsIteratorIterator.next]
@[step] theorem intoValues_next_spec (c : core.clone.Clone A) (it : IntoValues K V A) :
    IntoValues.Insts.CoreIterTraitsIteratorIterator.next c it ⦃ r it' =>
      r = it.items.head? ∧ it'.items = it.items.tail ⦄ := by
  simp [IntoValues.Insts.CoreIterTraitsIteratorIterator.next]

/-- A loop through values_mut or iter_mut of a map, or iter_mut of a queue, on the state (iterator, writes, rest). items
reads the list of an iterator. Each turn takes x, puts y in its place and moves the rest of the state from s to s'. If
Inv holds of the items read, the items written and the rest, the loop ends with all items written. -/
theorem mut_loop {I X σ β : Type} (items : I → List X) (mk : List X → I)
    (body : I × (I → I) × σ → Result (ControlFlow (I × (I → I) × σ) β)) (all : List X)
    (Inv : List X → List X → σ → Prop) (post : β → Prop)
    (hdone : ∀ back out s, (∀ l, items (back (mk l)) = out ++ l) → Inv all out s →
      body (mk [], back, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄)
    (hstep : ∀ pre x rest back out s, all = pre ++ x :: rest → (∀ l, items (back (mk l)) = out ++ l) → Inv pre out s →
      body (mk (x :: rest), back, s) ⦃ r => (∃ y, r = done y ∧ post y) ∨ ∃ y back' s', r = cont (mk rest, back', s') ∧
        (∀ l, back' (mk l) = back (mk (y :: l))) ∧ Inv (pre ++ [x]) (out ++ [y]) s' ⦄) :
    ∀ (rest pre : List X) back out s, all = pre ++ rest → (∀ l, items (back (mk l)) = out ++ l) → Inv pre out s →
      loop body (mk rest, back, s) ⦃ post ⦄ := by
  intro rest
  induction rest with
  | nil =>
    intro pre back out s e hb hi
    rw [loop]
    refine spec_bind (hdone back out s hb (by simpa [e] using hi)) ?_
    rintro _ ⟨y, rfl, hy⟩; simpa using hy
  | cons x rest ih =>
    intro pre back out s e hb hi
    rw [loop]
    refine spec_bind (hstep pre x rest back out s e hb hi) ?_
    rintro _ (⟨y, rfl, hy⟩ | ⟨y, back', s', rfl, hb', hi'⟩)
    · simpa using hy
    · exact ih (pre ++ [x]) back' (out ++ [y]) s' (by simp [e]) (fun l => by rw [hb', hb]; simp) hi'

/-! ## append -/
theorem joined_spec [Keyed K κ] [LinearOrder κ] (o : core.cmp.Ord K) [Cmp o] : ∀ (n l : List (K × V)), Rises l →
    joined o l n ⦃ r => r = n.foldl (fun l x => put l x.1 x.2) l ∧ Rises r ⦄
  | [], _, h => (spec_ok _).2 ⟨rfl, h⟩
  | x :: n, l, h => by
    have e : ((entryAt l (key x.1)).getD x).1 = x.1 := by
      cases e : entryAt l (key x.1) with
      | none => rfl
      | some y => exact entryAt_key e
    rw [joined, split_eq _ _ (cmp_eq o x.1) _ h, bind_tc_ok]
    show joined o (below l _ ++ (((entryAt l (key x.1)).getD x).1, x.2) :: above l _) n ⦃ _ ⦄
    rw [e]
    exact joined_spec o n (put l x.1 x.2) (h.put _ _)
@[step] theorem append_spec [Keyed K κ] [LinearOrder κ] (c c' : core.clone.Clone A) (o : core.cmp.Ord K) [Cmp o]
    (m n : BTreeMap K V A) (h : Rises m.items) : BTreeMap.append c o c' m n ⦃ m' n' =>
      m'.items = n.items.foldl (fun l x => put l x.1 x.2) m.items ∧ Rises m'.items ∧ n'.items = [] ⦄ := by
  unfold BTreeMap.append
  exact spec_bind (joined_spec o n.items m.items h) fun l hl => (spec_ok _).2 ⟨hl.1, hl.2, rfl⟩

/-! ## Ranges -/
variable [Keyed T κ] [LinearOrder κ]
/-- c lies after the start a, or at it if it is included. -/
def after : Bound T → κ → Bool
  | .Included a, c => key a ≤ c
  | .Excluded a, c => key a < c
  | .Unbounded, _ => true
/-- c lies before the end b, or at it if it is included. -/
def until_ : Bound T → κ → Bool
  | .Included b, c => c ≤ key b
  | .Excluded b, c => c < key b
  | .Unbounded, _ => true
/-- The range from a to b does not run backwards. -/
def Forwards : Bound T → Bound T → Prop
  | .Excluded a, .Excluded b => key a < key b
  | .Included a, .Included b | .Included a, .Excluded b | .Excluded a, .Included b => key a ≤ key b
  | _, _ => True

theorem dropped_eq {I} (p : I → Result Bool) (q : I → Bool) (h : ∀ x, p x = ok (q x)) :
    ∀ l, dropped p l = ok (l.dropWhile q)
  | [] => rfl
  | x :: l => by cases e : q x <;> simp [dropped, h, e, dropped_eq p q h l]
theorem taken_eq {I} (p : I → Result Bool) (q : I → Bool) (h : ∀ x, p x = ok (q x)) : ∀ l, taken p l = ok (l.takeWhile q)
  | [] => rfl
  | x :: l => by cases e : q x <;> simp [taken, h, e, taken_eq p q h l]
theorem takeWhile_eq_filter {I} (f : I → κ) (q : κ → Bool) (hq : ∀ a b, a < b → q b → q a) :
    ∀ l : List I, l.Pairwise (fun a b => f a < f b) → l.takeWhile (fun x => q (f x)) = l.filter fun x => q (f x)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    by_cases e : q (f x)
    · simp [e, takeWhile_eq_filter f q hq l hl]
    · simpa [e] using fun y hy => Bool.eq_false_iff.2 fun f' => e (hq _ _ (hx y hy) f')
theorem dropWhile_eq_filter {I} (f : I → κ) (q : κ → Bool) (hq : ∀ a b, a < b → q a → q b) :
    ∀ l : List I, l.Pairwise (fun a b => f a < f b) → l.dropWhile (fun x => !q (f x)) = l.filter fun x => q (f x)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    by_cases e : q (f x)
    · have : l.filter (fun y => q (f y)) = l := List.filter_eq_self.2 fun y hy => hq _ _ (hx y hy) e
      simp [e, this]
    · simp [e, dropWhile_eq_filter f q hq l hl]
theorem within_eq {I R} (o : core.cmp.Ord T) [Cmp o] (g : I → Result T) (f : I → κ)
    (hg : ∀ x, ∃ t, g x = ok t ∧ key t = f x) (inst : RangeBounds R T) (r : R) (a b : Bound T)
    (ha : inst.start_bound r = ok a) (hb : inst.end_bound r = ok b) (hab : Forwards a b) (l : List I)
    (h : l.Pairwise fun x y => f x < f y) :
    within o g inst l r = ok (l.filter fun x => after a (f x) && until_ b (f x)) := by
  have h0 : backwards o a b = ok false := by
    cases a <;> cases b <;> simp_all [backwards, cmp_eq o, Forwards]
  have h1 : ∀ x, (do let k ← g x; before o a k) = ok (!after a (f x)) := fun x => by
    obtain ⟨t, e, ht⟩ := hg x
    cases a <;> simp [e, before, cmp_eq o, ht, after, ← not_le]
  have h2 : ∀ x, (do let k ← g x; upTo o b k) = ok (until_ b (f x)) := fun x => by
    obtain ⟨t, e, ht⟩ := hg x
    cases b <;> simp [e, upTo, cmp_eq o, ht, until_, ← not_le]
  simp only [within, ha, hb, h0, bind_tc_ok, Bool.false_eq_true, if_false, dropped_eq _ _ h1, taken_eq _ _ h2]
  rw [dropWhile_eq_filter f (after a) (fun x y e => by cases a <;> simp [after] <;> intro _ <;> order) l h,
    takeWhile_eq_filter f (until_ b) (fun x y e => by cases b <;> simp [until_] <;> intro _ <;> order) _ (h.filter _),
    List.filter_filter]
  simp [Bool.and_comm]

variable [Keyed K κ] (c : core.clone.Clone A) (o : core.cmp.Ord T) (bo : core.borrow.Borrow K T) (oK : core.cmp.Ord K)
  [Cmp o] [Lends bo] (m : BTreeMap K V A) (h : Rises m.items)
include h
theorem range_spec {R} (inst : RangeBounds R T) (r : R) (a b : Bound T) (ha : inst.start_bound r = ok a)
    (hb : inst.end_bound r = ok b) (hab : Forwards a b) : BTreeMap.range c o bo oK inst m r ⦃ it =>
      it.items = m.items.filter fun x => after a (key x.1) && until_ b (key x.1) ⦄ := by
  simp [BTreeMap.range, within_eq o _ (fun x : K × V => key x.1) (fun x => borrow_eq bo x.1) inst r a b ha hb hab _ h]
@[step] theorem range_from_spec (r : Std.core.ops.range.RangeFrom T) :
    BTreeMap.range c o bo oK ⟨RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
      RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound⟩ m r ⦃ it =>
      it.items = m.items.filter fun x => key r.start ≤ key x.1 ⦄ := by
  simpa [after, until_] using range_spec c o bo oK m h _ r (.Included r.start) .Unbounded rfl rfl trivial
@[step] theorem range_to_spec (r : Std.core.ops.range.RangeTo T) :
    BTreeMap.range c o bo oK ⟨RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound,
      RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound⟩ m r ⦃ it =>
      it.items = m.items.filter fun x => key x.1 < key r.«end» ⦄ := by
  simpa [after, until_] using range_spec c o bo oK m h _ r .Unbounded (.Excluded r.«end») rfl rfl trivial
@[step] theorem range_to_inclusive_spec (r : RangeToInclusive T) :
    BTreeMap.range c o bo oK ⟨RangeToInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
      RangeToInclusive.Insts.CoreOpsRangeRangeBounds.end_bound⟩ m r ⦃ it =>
      it.items = m.items.filter fun x => key x.1 ≤ key r.«end» ⦄ := by
  simpa [after, until_] using range_spec c o bo oK m h _ r .Unbounded (.Included r.«end») rfl rfl trivial
@[step] theorem range_between_spec (r : Std.core.ops.range.Range T) (hr : key r.start ≤ key r.«end») :
    BTreeMap.range c o bo oK ⟨_root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound,
      _root_.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound⟩ m r ⦃ it =>
      it.items = m.items.filter fun x => key r.start ≤ key x.1 ∧ key x.1 < key r.«end» ⦄ := by
  simpa [after, until_] using range_spec c o bo oK m h _ r (.Included r.start) (.Excluded r.«end») rfl rfl hr

end Refine.Maps
