import Refine.Maps.Key
import Rust.Std.Extra.MapEnds
import Rust.Std.Extra.MapIter
import Rust.Std.Extra.MapMore
/-! # BTreeMap read as a list of entries with rising keys

On such a list, get is look, insert is put, remove is drop, and a write through get_mut is set. -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open alloc.collections.btree.map

variable {K V A Q κ : Type} [Keyed K κ] [LinearOrder κ]

/-- The keys of the entries rise strictly. -/
def Rises (l : List (K × V)) : Prop := l.Pairwise fun a b => key a.1 < key b.1
/-- The entry at c, if there is one. -/
def entryAt (l : List (K × V)) (c : κ) : Option (K × V) := l.find? fun x => key x.1 = c
/-- The value at c, if there is one. -/
def look (l : List (K × V)) (c : κ) : Option V := (entryAt l c).map Prod.snd
/-- The entries below c. -/
def below (l : List (K × V)) (c : κ) : List (K × V) := l.filter fun x => key x.1 < c
/-- The entries above c. -/
def above (l : List (K × V)) (c : κ) : List (K × V) := l.filter fun x => c < key x.1
/-- The list with the value v at the key k. -/
def put (l : List (K × V)) (k : K) (v : V) : List (K × V) := below l (key k) ++ (k, v) :: above l (key k)
/-- The list with no entry at c. -/
def drop (l : List (K × V)) (c : κ) : List (K × V) := l.filter fun x => key x.1 ≠ c
/-- The list with the value at c changed to v, if there is one. -/
def set (l : List (K × V)) (c : κ) (v : V) : List (K × V) := l.map fun x => if key x.1 = c then (x.1, v) else x

@[simp] theorem rises_nil : Rises ([] : List (K × V)) := List.Pairwise.nil
theorem rises_cons {x : K × V} {l} : Rises (x :: l) ↔ (∀ y ∈ l, key x.1 < key y.1) ∧ Rises l := List.pairwise_cons
theorem Rises.sublist {l m : List (K × V)} (h : Rises l) (s : m.Sublist l) : Rises m := List.Pairwise.sublist s h
theorem Rises.filter {l : List (K × V)} (h : Rises l) (p) : Rises (l.filter p) := h.sublist List.filter_sublist
theorem Rises.tail {l : List (K × V)} (h : Rises l) : Rises l.tail := h.sublist (List.tail_sublist l)
theorem Rises.dropLast {l : List (K × V)} (h : Rises l) : Rises l.dropLast := h.sublist (List.dropLast_sublist l)
theorem Rises.drop {l : List (K × V)} (h : Rises l) (c : κ) : Rises (drop l c) := h.filter _
theorem Rises.nodup {l : List (K × V)} (h : Rises l) : (l.map fun x => key x.1).Nodup :=
  List.pairwise_map.2 (List.Pairwise.imp ne_of_lt h)
/-- A change of values alone keeps the order. -/
theorem Rises.of_keys {W} {l : List (K × V)} {m : List (K × W)} (h : Rises l) (e : m.map (·.1) = l.map (·.1)) : Rises m := by
  have : (l.map (·.1)).Pairwise fun a b => key a < key b := List.pairwise_map.2 h
  rw [← e] at this
  exact (List.pairwise_map (f := fun x : K × W => x.1)).1 this
@[simp] theorem keys_set (l : List (K × V)) (c : κ) (v : V) : (set l c v).map (·.1) = l.map (·.1) := by
  simp only [set, List.map_map]; congr 1; funext x; by_cases h : key x.1 = c <;> simp [h]
theorem Rises.set {l : List (K × V)} (h : Rises l) (c : κ) (v : V) : Rises (set l c v) := h.of_keys (keys_set l c v)
@[simp] theorem length_set (l : List (K × V)) (c : κ) (v : V) : (set l c v).length = l.length := by simp [set]
theorem Rises.put {l : List (K × V)} (h : Rises l) (k : K) (v : V) : Rises (put l k v) := by
  unfold Maps.put Rises below above
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h.filter _, ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2, h.filter _⟩, fun a ha b hb => ?_⟩
  have ha : key a.1 < key k := by simpa using (List.mem_filter.1 ha).2
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha
  · exact lt_trans ha (by simpa using (List.mem_filter.1 hb).2)

@[simp] theorem look_nil (c : κ) : look ([] : List (K × V)) c = none := rfl
theorem look_cons (x : K × V) (l) (c : κ) : look (x :: l) c = if key x.1 = c then some x.2 else look l c := by
  by_cases e : key x.1 = c <;> simp [look, entryAt, e]
theorem look_append (a b : List (K × V)) (c : κ) : look (a ++ b) c = (look a c).or (look b c) := by
  simp only [look, entryAt, List.find?_append, Option.map_or]
theorem look_filter (q : κ → Prop) [DecidablePred q] (l : List (K × V)) (c : κ) :
    look (l.filter fun x => q (key x.1)) c = if q c then look l c else none := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : q (key x.1) <;> by_cases e : key x.1 = c <;> simp_all [look_cons]
theorem look_put (l : List (K × V)) (k : K) (v : V) (c : κ) :
    look (put l k v) c = if c = key k then some v else look l c := by
  rw [put, look_append, look_cons, below, above, look_filter (· < key k), look_filter (key k < ·)]
  rcases lt_trichotomy c (key k) with h | h | h
  · simp [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h]
  · simp [h]
  · simp [h, ne_of_lt h, ne_of_gt h, not_lt_of_gt h]
theorem look_drop (l : List (K × V)) (c d : κ) : look (drop l c) d = if d = c then none else look l d := by
  rw [drop, look_filter (· ≠ c)]; simp
theorem look_set (l : List (K × V)) (c d : κ) (v : V) :
    look (set l c v) d = if d = c then (look l c).map fun _ => v else look l d := by
  induction l with
  | nil => simp [set]
  | cons x l ih =>
    have : set (x :: l) c v = (if key x.1 = c then (x.1, v) else x) :: set l c v := rfl
    rw [this, look_cons, ih, look_cons, look_cons]
    by_cases e : key x.1 = c <;> by_cases f : d = c
    · simp [e, f]
    · simp [e, f, Ne.symm f]
    · simp [e, f]
    · simp [e, f]
theorem look_eq_none {l : List (K × V)} {c : κ} : look l c = none ↔ ∀ x ∈ l, key x.1 ≠ c := by simp [look, entryAt]
theorem look_isSome {l : List (K × V)} {c : κ} : (look l c).isSome ↔ ∃ x ∈ l, key x.1 = c := by simp [look, entryAt]
theorem mem_of_look {l : List (K × V)} {k : K} {v : V} (h : look l (key k) = some v) : (k, v) ∈ l := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have e : x.1 = k := key_inj.1 (by simpa using List.find?_some hx)
  exact e ▸ List.mem_of_find?_eq_some hx
theorem Rises.look_of_mem {l : List (K × V)} (h : Rises l) {x : K × V} (hx : x ∈ l) : look l (key x.1) = some x.2 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rw [look_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · rw [if_neg (ne_of_lt ((rises_cons.1 h).1 x hx)), ih (rises_cons.1 h).2 hx]
theorem Rises.look_iff {l : List (K × V)} (h : Rises l) {k : K} {v : V} : look l (key k) = some v ↔ (k, v) ∈ l :=
  ⟨mem_of_look, fun hx => h.look_of_mem hx⟩
theorem mem_put {l : List (K × V)} {k : K} {v : V} {x} : x ∈ put l k v ↔ x = (k, v) ∨ x ∈ l ∧ x.1 ≠ k := by
  simp only [put, below, above, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨h, e⟩ | h | ⟨h, e⟩)
    · exact .inr ⟨h, fun f => by simp [f] at e⟩
    · exact .inl h
    · exact .inr ⟨h, fun f => by simp [f] at e⟩
  · rintro (h | ⟨h, e⟩)
    · exact .inr (.inl h)
    · rcases lt_or_gt_of_ne (fun f => e (key_inj.1 f) : key x.1 ≠ key k) with f | f
      · exact .inl ⟨h, f⟩
      · exact .inr (.inr ⟨h, f⟩)
theorem mem_drop {l : List (K × V)} {c : κ} {x} : x ∈ drop l c ↔ x ∈ l ∧ key x.1 ≠ c := by simp [drop]
theorem mem_set {l : List (K × V)} {c : κ} {v : V} {x} (h : x ∈ set l c v) : x ∈ l ∧ key x.1 ≠ c ∨ key x.1 = c ∧ x.2 = v := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  by_cases e : key y.1 = c <;> simp [e, hy]
/-- Two lists with rising keys and the same values are equal. -/
theorem Rises.ext {l m : List (K × V)} (hl : Rises l) (hm : Rises m) (h : ∀ c, look l c = look m c) : l = m := by
  refine List.Pairwise.eq_of_mem_iff (r := fun a b : K × V => key a.1 < key b.1) hl hm fun x => ?_
  rw [← hl.look_iff (k := x.1) (v := x.2), h, hm.look_iff]
theorem Rises.parts {l : List (K × V)} (h : Rises l) (c : κ) : l = below l c ++ (entryAt l c).toList ++ above l c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := rises_cons.1 h
    rcases lt_trichotomy (key x.1) c with e | e | e
    · simpa [below, above, entryAt, e, ne_of_lt e, not_lt_of_gt e] using ih hl
    · have h1 : below l c = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e ▸ hx y hy).le
      have h3 : above l c = l := List.filter_eq_self.2 fun y hy => by simpa using e ▸ hx y hy
      simp only [below, above] at h1 h3
      simp [below, above, entryAt, e, h1, h3]
    · have h1 : below l c = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e.trans (hx y hy)).le
      have h2 : entryAt l c = none := List.find?_eq_none.2 fun y hy => by simpa using ne_of_gt (e.trans (hx y hy))
      have h3 : above l c = l := List.filter_eq_self.2 fun y hy => by simpa using e.trans (hx y hy)
      simp only [below, above, entryAt] at h1 h2 h3
      simp [below, above, entryAt, e, ne_of_gt e, not_lt_of_gt e, h1, h2, h3]
theorem Rises.drop_eq {l : List (K × V)} (h : Rises l) (c : κ) : below l c ++ above l c = Maps.drop l c := by
  refine Rises.ext ?_ (h.drop c) fun d => ?_
  · refine h.sublist ?_
    conv_rhs => rw [h.parts c, List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_right ..)
  · rw [look_append, below, above, look_filter (· < c), look_filter (c < ·), look_drop]
    rcases lt_trichotomy d c with e | e | e <;> simp [e, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem Rises.set_eq_put {l : List (K × V)} (h : Rises l) {k : K} (hk : (look l (key k)).isSome) (v : V) :
    Maps.set l (key k) v = Maps.put l k v := by
  refine Rises.ext (h.set _ _) (h.put _ _) fun d => ?_
  rw [look_set, look_put]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hk
  simp [hw]
theorem Rises.put_same {l : List (K × V)} (h : Rises l) {k : K} {v : V} (hk : look l (key k) = some v) :
    Maps.put l k v = l := Rises.ext (h.put _ _) h fun d => by rw [look_put]; split_ifs with e <;> simp [e, hk]
theorem set_none {l : List (K × V)} {c : κ} (h : look l c = none) (v : V) : set l c v = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => by simp [look_eq_none.1 h x hx]
theorem Rises.length_put {l : List (K × V)} (h : Rises l) (k : K) (v : V) :
    (Maps.put l k v).length = l.length + if (look l (key k)).isSome then 0 else 1 := by
  conv_rhs => rw [h.parts (key k)]
  have := congrArg (look · (key k)) (h.parts (key k))
  rw [← this]
  cases e : entryAt l (key k) <;> simp [Maps.put, look, e]; omega
theorem Rises.length_drop {l : List (K × V)} (h : Rises l) (c : κ) :
    (Maps.drop l c).length + (if (look l c).isSome then 1 else 0) = l.length := by
  conv_rhs => rw [h.parts c]
  rw [← h.drop_eq]
  cases e : entryAt l c <;> simp [look, e]; omega
theorem length_drop_le (l : List (K × V)) (c : κ) : (drop l c).length ≤ l.length := List.length_filter_le ..

/-! ## The calls -/

theorem split_eq (f : K → Result Ordering) (c : κ) (hf : ∀ x, f x = ok (rank c (key x))) :
    ∀ l : List (K × V), Rises l → split f l = ok (below l c, entryAt l c, above l c)
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := rises_cons.1 h
    rw [split, hf]
    rcases lt_trichotomy (key x.1) c with e | e | e
    · simp [rank_gt e, split_eq f c hf l hl, below, above, entryAt, e, ne_of_lt e, not_lt_of_gt e]
    · have h1 : below l c = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e ▸ hx y hy).le
      have h3 : above l c = l := List.filter_eq_self.2 fun y hy => by simpa using e ▸ hx y hy
      simp only [below, above] at h1 h3
      simp [below, above, entryAt, e, h1, h3]
    · have h1 : below l c = [] := List.filter_eq_nil_iff.2 fun y hy => by simpa using (e.trans (hx y hy)).le
      have h2 : entryAt l c = none := List.find?_eq_none.2 fun y hy => by simpa using ne_of_gt (e.trans (hx y hy))
      have h3 : above l c = l := List.filter_eq_self.2 fun y hy => by simpa using e.trans (hx y hy)
      simp only [below, above, entryAt] at h1 h2 h3
      simp [rank_lt e, below, above, entryAt, e, ne_of_gt e, not_lt_of_gt e, h1, h2, h3]
theorem entryAt_key {l : List (K × V)} {k : K} {x} (h : entryAt l (key k) = some x) : x.1 = k :=
  key_inj.1 (by simpa using List.find?_some h)
theorem found_key (l : List (K × V)) (k : K) : ((entryAt l (key k)).map (·.1)).getD k = k := by
  cases h : entryAt l (key k) with
  | none => rfl
  | some x => exact entryAt_key h

variable [Keyed Q κ]
theorem lent_cmp (bo : core.borrow.Borrow K Q) [Lends bo] (o : core.cmp.Ord Q) [Cmp o] (q : Q) (x : K) :
    (do let y ← bo.borrow x; o.cmp q y) = ok (rank (key q) (key x)) := by
  obtain ⟨y, e, hy⟩ := borrow_eq bo x
  simp [e, cmp_eq o, hy]
theorem at_eq (bo : core.borrow.Borrow K Q) [Lends bo] (o : core.cmp.Ord Q) [Cmp o] (m : BTreeMap K V A) (q : Q)
    (h : Rises m.items) : m.at bo o q = ok (below m.items (key q), entryAt m.items (key q), above m.items (key q)) :=
  split_eq _ _ (lent_cmp bo o q) _ h

section lent
variable (c : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (oK : core.cmp.Ord K) (o : core.cmp.Ord Q)
  [Lends bo] [Cmp o] (m : BTreeMap K V A) (q : Q) (h : Rises m.items)
include h
@[step] theorem get_spec : BTreeMap.get c bo oK o m q ⦃ r => r = look m.items (key q) ⦄ := by
  simp [BTreeMap.get, at_eq bo o m q h, look]
@[step] theorem contains_key_spec : BTreeMap.contains_key c bo oK o m q ⦃ r => r = (look m.items (key q)).isSome ⦄ := by
  simp [BTreeMap.contains_key, at_eq bo o m q h, look]
@[step] theorem get_key_value_spec : BTreeMap.get_key_value c bo oK o m q ⦃ r => r = entryAt m.items (key q) ⦄ := by
  simp [BTreeMap.get_key_value, at_eq bo o m q h]
@[step] theorem index_spec (hq : (look m.items (key q)).isSome) :
    BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index c bo oK o m q ⦃ r => look m.items (key q) = some r ⦄ := by
  simp only [BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index, at_eq bo o m q h, look, bind_tc_ok] at hq ⊢
  cases e : entryAt m.items (key q) <;> simp_all
@[step] theorem remove_spec : BTreeMap.remove c bo oK o m q ⦃ r m' =>
    r = look m.items (key q) ∧ m'.items = drop m.items (key q) ⦄ := by
  simp [BTreeMap.remove, at_eq bo o m q h, look, h.drop_eq]
@[step] theorem remove_entry_spec : BTreeMap.remove_entry c bo oK o m q ⦃ r m' =>
    r = entryAt m.items (key q) ∧ m'.items = drop m.items (key q) ⦄ := by
  simp [BTreeMap.remove_entry, at_eq bo o m q h, h.drop_eq]
@[step] theorem get_mut_spec : BTreeMap.get_mut c bo oK o m q ⦃ r back =>
    r = look m.items (key q) ∧ (∀ v, back (some v) = ⟨set m.items (key q) v⟩) ∧ back none = m ⦄ := by
  rw [BTreeMap.get_mut, at_eq bo o m q h, bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, ?_⟩
  cases e : entryAt m.items (key q) with
  | none => exact ⟨fun v => by rw [set_none (by simp [look, e])], rfl⟩
  | some x =>
    have hx : key x.1 = key q := by simpa using List.find?_some e
    refine ⟨fun v => ?_, rfl⟩
    rw [← hx, h.set_eq_put (by simp [look, hx, e]) v]; rfl
@[step] theorem split_off_spec (c' : core.clone.Clone A) : BTreeMap.split_off c o bo oK c' m q ⦃ r m' =>
    r.items = m.items.filter (fun x => key q ≤ key x.1) ∧ m'.items = below m.items (key q) ⦄ := by
  rw [BTreeMap.split_off, at_eq bo o m q h, bind_tc_ok]
  refine (spec_ok _).2 ⟨?_, rfl⟩
  show (entryAt m.items (key q)).toList ++ above m.items (key q) = _
  refine Rises.ext (h.sublist ?_) (h.filter _) fun d => ?_
  · conv_rhs => rw [h.parts (key q), List.append_assoc]
    exact List.sublist_append_right ..
  · rw [look_filter (key q ≤ ·), look_append, above, look_filter (key q < ·)]
    cases e : entryAt m.items (key q) with
    | none =>
      rcases lt_trichotomy d (key q) with f | f | f <;> simp [f, look, not_lt_of_gt, not_le_of_gt, le_of_lt, entryAt]
      simpa [entryAt] using e
    | some x =>
      have hx : key x.1 = key q := by simpa using List.find?_some e
      rcases lt_trichotomy d (key q) with f | f | f
      · simp [look_cons, hx, ne_of_gt f, not_lt_of_gt f, not_le_of_gt f]
      · subst f; simp [look_cons, hx]; simp [look, e]
      · simp [look_cons, hx, ne_of_lt f, f, f.le]
end lent

section own
variable (c : core.clone.Clone A) (o : core.cmp.Ord K) [Cmp o] (m : BTreeMap K V A) (k : K) (h : Rises m.items)
include h
@[step] theorem insert_spec (v : V) : BTreeMap.insert c o m k v ⦃ r m' =>
    r = look m.items (key k) ∧ m'.items = put m.items k v ⦄ := by
  simp [BTreeMap.insert, split_eq _ _ (cmp_eq o k) _ h, found_key, look, put]
@[step] theorem entry_spec : BTreeMap.entry c o m k ⦃ e back =>
    e = ⟨k, look m.items (key k)⟩ ∧ (∀ v, back ⟨k, some v⟩ = ⟨put m.items k v⟩) ∧
      back ⟨k, none⟩ = ⟨drop m.items (key k)⟩ ⦄ := by
  simp [BTreeMap.entry, split_eq _ _ (cmp_eq o k) _ h, found_key, look, put, h.drop_eq]
end own

end Refine.Maps
