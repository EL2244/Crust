import Rust.Std.SpecFuns
/-! # BTreeMap read as a finite map

Rust.Std models a BTreeMap as the list of its entries. Where the keys are compared by a linear order and rise along
the list, get, insert and remove act as on a finite map, and the keys still rise. -/
open Aeneas Aeneas.Std Result
namespace Refine.MoulinMajorityFull.Map
open alloc.collections.btree.map

variable {K V A Q : Type} [LinearOrder K]

def Cmp (o : core.cmp.Ord K) : Prop := ∀ a b, o.cmp a b = ok (compare a b)
/-- The keys of the entries rise strictly. -/
def Rises (l : List (K × V)) : Prop := l.Pairwise fun a b => a.1 < b.1
/-- The value of the first entry with the key k, if there is one. -/
def look (l : List (K × V)) (k : K) : Option V := (l.find? fun x => x.1 = k).map Prod.snd

theorem split_eq (o : core.cmp.Ord K) (ho : Cmp o) (k : K) : ∀ l : List (K × V), Rises l →
    split (o.cmp k) l = ok (l.filter (fun x => x.1 < k), l.find? (fun x => x.1 = k), l.filter (fun x => k < x.1)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro hl
    have hx : ∀ y ∈ l, x.1 < y.1 := (List.pairwise_cons.1 hl).1
    have hr : Rises l := (List.pairwise_cons.1 hl).2
    rcases lt_trichotomy k x.1 with h | h | h
    · have h1 : l.filter (fun y => y.1 < k) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using not_lt_of_gt (lt_trans h (hx y hy))
      have h2 : l.find? (fun y => y.1 = k) = none :=
        List.find?_eq_none.2 fun y hy => by simpa using ne_of_gt (lt_trans h (hx y hy))
      have h3 : l.filter (fun y => k < y.1) = l :=
        List.filter_eq_self.2 fun y hy => by simpa using lt_trans h (hx y hy)
      rw [split, ho k x.1, compare_lt_iff_lt.2 h]
      simp [not_lt_of_gt h, ne_of_gt h, h1, h2, h3, h]
    · subst h
      have h1 : l.filter (fun y => y.1 < x.1) = [] :=
        List.filter_eq_nil_iff.2 fun y hy => by simpa using not_lt_of_gt (hx y hy)
      have h3 : l.filter (fun y => x.1 < y.1) = l := List.filter_eq_self.2 fun y hy => by simpa using hx y hy
      rw [split, ho x.1 x.1, compare_eq_iff_eq.2 rfl]
      simp [h1, h3]
    · rw [split, ho k x.1, compare_gt_iff_gt.2 h]
      simp only [bind_tc_ok, ih hr]
      simp [h, ne_of_lt h, not_lt_of_gt h]

theorem at_eq (bo : core.borrow.Borrow K K) (hb : ∀ x, bo.borrow x = ok x) (o : core.cmp.Ord K) (ho : Cmp o)
    (m : BTreeMap K V A) (hm : Rises m.items) (k : K) :
    m.at bo o k = ok (m.items.filter (fun x => x.1 < k), m.items.find? (fun x => x.1 = k), m.items.filter (fun x => k < x.1)) := by
  have e : (fun y => do let y ← bo.borrow y; o.cmp k y) = o.cmp k := funext fun y => by simp [hb]
  simp only [BTreeMap.at, e]
  exact split_eq o ho k m.items hm

theorem look_filter (q : K → Prop) [DecidablePred q] (l : List (K × V)) (j : K) :
    look (l.filter fun x => q x.1) j = if q j then look l j else none := by
  simp only [look, List.find?_filter]
  split_ifs with hq
  · congr 2; funext x; by_cases e : x.1 = j
    · subst e; simp [hq]
    · simp [e]
  · have h : ∀ x : K × V, (decide (q x.1) && decide (x.1 = j)) = false := fun x => by
      by_cases e : x.1 = j
      · subst e; simp [hq]
      · simp [e]
    simp [h]
theorem look_append (a b : List (K × V)) (j : K) : look (a ++ b) j = (look a j).or (look b j) := by
  simp only [look, List.find?_append, Option.map_or]
theorem look_cons (x : K × V) (b : List (K × V)) (j : K) : look (x :: b) j = if x.1 = j then some x.2 else look b j := by
  by_cases e : x.1 = j <;> simp [look, e]
theorem found_key (l : List (K × V)) (k : K) : ((l.find? fun x => x.1 = k).map (·.1)).getD k = k := by
  cases h : l.find? fun x => x.1 = k with
  | none => rfl
  | some x => simpa using List.find?_some h

theorem look_mid (l : List (K × V)) (k j : K) (w : Option (K × V)) (hw : ∀ x ∈ w, x.1 = k) :
    look (l.filter (fun x => x.1 < k) ++ w.toList ++ l.filter (fun x => k < x.1)) j =
      if j = k then w.map Prod.snd else look l j := by
  rw [look_append, look_append, look_filter (fun y => k < y), look_filter (fun y => y < k)]
  rcases lt_trichotomy j k with h | h | h
  · cases w <;> simp [h, ne_of_lt h, not_lt_of_gt h, look]
    rename_i x; simp [hw x rfl, ne_of_gt h]
  · subst h; cases w <;> simp [look]
    rename_i x; simp [hw x rfl]
  · cases w <;> simp [h, ne_of_gt h, not_lt_of_gt h, look]
    rename_i x; simp [hw x rfl, ne_of_lt h]

theorem rises_mid (l : List (K × V)) (hl : Rises l) (k : K) (w : Option (K × V)) (hw : ∀ x ∈ w, x.1 = k) :
    Rises (l.filter (fun x => x.1 < k) ++ w.toList ++ l.filter (fun x => k < x.1)) := by
  have lo : ∀ x ∈ l.filter (fun x => x.1 < k), x.1 < k := fun x hx => by simpa using (List.mem_filter.1 hx).2
  have hi : ∀ x ∈ l.filter (fun x => k < x.1), k < x.1 := fun x hx => by simpa using (List.mem_filter.1 hx).2
  unfold Rises
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨List.Pairwise.filter _ hl, by cases w <;> simp, fun a ha b hb => ?_⟩, List.Pairwise.filter _ hl, fun a ha b hb => ?_⟩
  · rw [hw b (by simpa using hb)]; exact lo a ha
  · rcases List.mem_append.1 ha with ha | ha
    · exact lt_trans (lo a ha) (hi b hb)
    · rw [hw a (by simpa using ha)]; exact hi b hb

variable (c : core.clone.Clone A) (bo : core.borrow.Borrow K K) (hb : ∀ x, bo.borrow x = ok x)
  (oK o : core.cmp.Ord K) (ho : Cmp o) (m : BTreeMap K V A) (hm : Rises m.items) (k : K)
include hb ho hm

theorem get_eq : BTreeMap.get c bo oK o m k = ok (look m.items k) := by
  simp [BTreeMap.get, at_eq bo hb o ho m hm k, look]
theorem contains_key_eq : BTreeMap.contains_key c bo oK o m k = ok (look m.items k).isSome := by
  simp [BTreeMap.contains_key, at_eq bo hb o ho m hm k, look]

omit hb in
theorem insert_eq (v : V) : ∃ m', BTreeMap.insert c o m k v = ok (look m.items k, m') ∧ Rises m'.items ∧
    ∀ j, look m'.items j = if j = k then some v else look m.items j := by
  refine ⟨⟨m.items.filter (fun x => x.1 < k) ++ (some (k, v)).toList ++ m.items.filter (fun x => k < x.1)⟩, ?_, ?_, ?_⟩
  · simp [BTreeMap.insert, split_eq o ho k m.items hm, found_key, look]
  · exact rises_mid m.items hm k _ (by simp)
  · intro j; rw [look_mid m.items k j _ (by simp)]; simp

theorem remove_eq : ∃ m', BTreeMap.remove c bo oK o m k = ok (look m.items k, m') ∧ Rises m'.items ∧
    ∀ j, look m'.items j = if j = k then none else look m.items j := by
  refine ⟨⟨m.items.filter (fun x => x.1 < k) ++ (none : Option (K × V)).toList ++ m.items.filter (fun x => k < x.1)⟩, ?_, ?_, ?_⟩
  · simp [BTreeMap.remove, at_eq bo hb o ho m hm k, look]
  · exact rises_mid m.items hm k _ (by simp)
  · intro j; rw [look_mid m.items k j _ (by simp)]; simp

theorem get_mut_eq : ∃ back, BTreeMap.get_mut c bo oK o m k = ok (look m.items k, back) ∧ ∀ w, Rises (back w).items ∧
    ∀ j, look (back w).items j = if j = k ∧ (look m.items k).isSome ∧ w.isSome then w else look m.items j := by
  simp only [BTreeMap.get_mut, at_eq bo hb o ho m hm k, bind_tc_ok]
  refine ⟨_, rfl, fun w => ?_⟩
  cases hf : m.items.find? (fun x => x.1 = k) with
  | none => simp [hf, look, hm]
  | some x =>
    have hk : x.1 = k := by simpa using List.find?_some hf
    cases w with
    | none => simp [hf, look, hm]
    | some v =>
      have e : (x.1, v) = (k, v) := by rw [hk]
      simp only [e]
      refine ⟨by simpa using rises_mid m.items hm k (some (k, v)) (by simp), fun j => ?_⟩
      have := look_mid m.items k j (some (k, v)) (by simp)
      simp only [Option.toList_some, List.append_assoc, List.singleton_append] at this
      rw [this]; by_cases e : j = k <;> simp [e, look, hf]
end Refine.MoulinMajorityFull.Map
