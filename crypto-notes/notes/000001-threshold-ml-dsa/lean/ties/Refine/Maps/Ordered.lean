import Refine.Maps.Small
import Refine.Maps.Set
import Rust.Std.Extra.Ordered
import Rust.Std.Extra.Sort
/-! # Commonware's ordered sets and maps, sorting and binary search -/
open Aeneas Aeneas.Std Result Aeneas.Std.WP
namespace Refine.Maps
open commonware_utils.ordered Rust

variable {T K V κ : Type}

section plain
variable (s : commonware_utils.ordered.Set T) (m : Map K V)
@[step] theorem oset_len_spec : s.len ⦃ r => r.val = s.items.val.length ⦄ := by simp [commonware_utils.ordered.Set.len]
@[step] theorem oset_is_empty_spec : s.is_empty ⦃ r => r = s.items.val.isEmpty ⦄ := (spec_ok _).2 rfl
@[step] theorem oset_get_spec (i : Usize) : s.get i ⦃ r => r = s.items.val[i.val]? ⦄ := (spec_ok _).2 rfl
@[step] theorem oset_iter_spec : s.iter ⦃ r => r = ⟨s.items.slice, 0⟩ ⦄ := (spec_ok _).2 rfl
@[step] theorem oset_as_ref_spec : Set.Insts.CoreConvertAsRefSlice.as_ref s ⦃ r => r.val = s.items.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem oset_index_spec (i : Usize) (h : i.val < s.items.val.length) :
    Set.Insts.CoreOpsIndexIndexUsizeT.index s i ⦃ r => r = s.items.val[i.val] ⦄ := by
  unfold Set.Insts.CoreOpsIndexIndexUsizeT.index
  step*
theorem oset_clone_eq (i : core.clone.Clone T) [Copies i] : Set.Insts.CoreCloneClone.clone i s = ok s := by
  simp [Set.Insts.CoreCloneClone.clone, vec_clone_eq]
@[step] theorem oset_clone_spec (i : core.clone.Clone T) [Copies i] : Set.Insts.CoreCloneClone.clone i s ⦃ r => r = s ⦄ := by
  simp [oset_clone_eq]
@[step] theorem oset_eq_spec (i : core.cmp.PartialEq T T) [Same i] (t : commonware_utils.ordered.Set T) :
    Set.Insts.CoreCmpPartialEqSet.eq i s t ⦃ r => r = true ↔ s.items.val = t.items.val ⦄ := sameList_spec i _ _
@[step] theorem vec_from_oset_spec : alloc.vec.Vec.Insts.CoreConvertFromSet.from s ⦃ r => r = s.items ⦄ := (spec_ok _).2 rfl
@[step] theorem from_parts_spec (k : commonware_utils.ordered.Set K) (v : alloc.vec.Vec V) : Map.from_parts k v ⦃ r =>
    r = if k.items.val.length = v.val.length then some ⟨k, v⟩ else none ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_len_spec : m.len ⦃ r => r.val = m.names.items.val.length ⦄ := oset_len_spec _
@[step] theorem omap_is_empty_spec : m.is_empty ⦃ r => r = m.names.items.val.isEmpty ⦄ := oset_is_empty_spec _
@[step] theorem omap_get_spec (i : Usize) : m.get i ⦃ r => r = m.names.items.val[i.val]? ⦄ := oset_get_spec _ i
@[step] theorem omap_keys_spec : m.keys ⦃ r => r = m.names ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_into_keys_spec : m.into_keys ⦃ r => r = m.names ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_deref_spec : Map.Insts.CoreOpsDerefDerefSet.deref m ⦃ r => r = m.names ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_as_ref_spec : Map.Insts.CoreConvertAsRefSlice.as_ref m ⦃ r => r.val = m.names.items.val ⦄ :=
  (spec_ok _).2 rfl
@[step] theorem omap_iter_spec : m.iter ⦃ r => r = ⟨m.names.items.slice, 0⟩ ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_value_spec (i : Usize) : m.value i ⦃ r => r = m.cells.val[i.val]? ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_values_spec : m.values ⦃ r => r.val = m.cells.val ⦄ := (spec_ok _).2 rfl
@[step] theorem omap_values_mut_spec : m.values_mut ⦃ r back => r.val = m.cells.val ∧ ∀ s, back s = ⟨m.names, ⟨s⟩⟩ ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
@[step] theorem omap_clone_spec (k : core.clone.Clone K) (v : core.clone.Clone V) [Copies k] [Copies v] :
    Map.Insts.CoreCloneClone.clone k v m ⦃ r => r = m ⦄ := by
  simp [Map.Insts.CoreCloneClone.clone, oset_clone_eq, vec_clone_eq]
@[step] theorem omap_eq_spec (k : core.cmp.PartialEq K K) (v : core.cmp.PartialEq V V) [Same k] [Same v] (n : Map K V) :
    Map.Insts.CoreCmpPartialEqMap.eq k v m n ⦃ r =>
      r = true ↔ m.names.items.val = n.names.items.val ∧ m.cells.val = n.cells.val ⦄ := by
  unfold Map.Insts.CoreCmpPartialEqMap.eq
  step as ⟨b, hb⟩
  split_ifs with h
  · exact spec_mono (listEq_spec v _ _) fun r hr => by simp [hr, hb.1 h.1]
  · simpa using fun e f => h ⟨hb.2 e, by rw [f]⟩
theorem mapped_eq {U F} (inst : core.ops.function.FnMut F T U) (f : F) (g : T → U) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (g x, f)) → ∃ r, mapped inst l f = ok r ∧ r.val = l.map g
  | [], _ => ⟨_, rfl, rfl⟩
  | x :: l, h => by
    obtain ⟨r, e, hr⟩ := mapped_eq inst f g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [mapped, h x List.mem_cons_self, e, hr]
theorem map_values_spec {U F} (c : core.clone.Clone K) [Copies c] (inst : core.ops.function.FnMut F (K × V) U) (f : F)
    (g : K × V → U) (h : ∀ x ∈ m.names.items.val.zip m.cells.val, inst.call_mut f x = ok (g x, f)) :
    Map.map_values c inst m f ⦃ r => r.names = m.names ∧ r.cells.val = (m.names.items.val.zip m.cells.val).map g ⦄ := by
  obtain ⟨r, e, hr⟩ := mapped_eq inst f g _ h
  simp [Map.map_values, e, hr, oset_clone_eq]
end plain

variable [Keyed T κ] [LinearOrder κ]
theorem placeOf_spec (o : core.cmp.Ord T) [Cmp o] (x : T) : ∀ (l : List T) (i : ℕ), i + l.length ≤ Usize.max →
    placeOf o x l i ⦃ r => r.map (·.val) = (l.findIdx? (key · = key x)).map (i + ·) ⦄
  | [], _, _ => by simp [placeOf]
  | y :: l, i, h => by
    rw [placeOf, cmp_eq o, bind_tc_ok]
    simp only [List.length_cons] at h
    by_cases e : key y = key x
    · simpa [e, List.findIdx?_cons] using usize_mk_val i (by omega)
    · rw [if_neg (by simpa using e)]
      refine spec_mono (placeOf_spec o x l (i + 1) (by omega)) fun r hr => ?_
      simp [hr, List.findIdx?_cons, e, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
/-- position gives the place of the item, on any list. -/
@[step] theorem oset_position_spec (o : core.cmp.Ord T) [Cmp o] (s : commonware_utils.ordered.Set T) (x : T) :
    s.position o x ⦃ r => r.map (·.val) = s.items.val.findIdx? (key · = key x) ⦄ :=
  spec_mono (placeOf_spec o x _ 0 (by simp)) fun r hr => by simpa using hr
@[step] theorem omap_position_spec (o : core.cmp.Ord T) [Cmp o] (m : Map T V) (x : T) :
    m.position o x ⦃ r => r.map (·.val) = m.names.items.val.findIdx? (key · = key x) ⦄ := oset_position_spec o _ x
@[step] theorem get_value_spec (o : core.cmp.Ord T) [Cmp o] (m : Map T V) (x : T) :
    m.get_value o x ⦃ r => r = (m.names.items.val.findIdx? (key · = key x)).bind (m.cells.val[·]?) ⦄ := by
  unfold Map.get_value
  step as ⟨i, hi⟩
  rw [← hi]; cases i <;> rfl

/-- The list in rising order of f, with equal items in their old order. -/
def sortedBy (f : T → κ) (l : List T) : List T := l.insertionSort fun a b => f a ≤ f b
omit [Keyed T κ] in
theorem putSorted_eq (o : core.cmp.Ord T) (f : T → κ) (ho : ∀ a b, o.cmp a b = ok (rank (f a) (f b))) (x : T) :
    ∀ l, ∃ m, core.slice.putSorted o x l = ok m ∧ m.val = l.orderedInsert (fun a b => f a ≤ f b) x
  | [] => ⟨_, rfl, rfl⟩
  | y :: l => by
    obtain ⟨m, e, hm⟩ := putSorted_eq o f ho x l
    rw [core.slice.putSorted, ho]
    by_cases h : f y < f x
    · simp [h, e, hm, not_le_of_gt h]
    · simp [h, not_lt.1 h]
omit [Keyed T κ] in
theorem sorted_eq (o : core.cmp.Ord T) (f : T → κ) (ho : ∀ a b, o.cmp a b = ok (rank (f a) (f b))) :
    ∀ l, ∃ m, core.slice.sorted o l = ok m ∧ m.val = sortedBy f l
  | [] => ⟨_, rfl, rfl⟩
  | x :: l => by
    obtain ⟨m, e, hm⟩ := sorted_eq o f ho l
    obtain ⟨n, e', hn⟩ := putSorted_eq o f ho x m.val
    simp [core.slice.sorted, e, e', hn, hm, sortedBy]
@[step] theorem sort_unstable_spec (o : core.cmp.Ord T) [Cmp o] (s : Slice T) :
    core.slice.Slice.sort_unstable o s ⦃ r => r.val = sortedBy key s.val ⦄ := by
  obtain ⟨m, e, hm⟩ := sorted_eq o key (cmp_eq o) s.val
  simp [core.slice.Slice.sort_unstable, e, hm]
@[step] theorem sort_spec (o : core.cmp.Ord T) [Cmp o] (s : Slice T) :
    alloc.slice.Slice.sort o s ⦃ r => r.val = sortedBy key s.val ⦄ := sort_unstable_spec o s
omit [Keyed T κ] in
theorem keyed_eq {F} (inst : core.ops.function.FnMut F T K) (f : F) (g : T → K) :
    ∀ l : List T, (∀ x ∈ l, inst.call_mut f x = ok (g x, f)) →
      ∃ m, alloc.slice.keyed inst f l = ok m ∧ m.val = l.map fun x => (g x, x)
  | [], _ => ⟨_, rfl, rfl⟩
  | x :: l, h => by
    have e := h x List.mem_cons_self
    obtain ⟨m, e', hm⟩ := keyed_eq inst f g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [alloc.slice.keyed, e, e', hm]
omit [Keyed T κ] in
theorem sortedBy_map {U} (f : U → κ) (g : T → U) (l : List T) : sortedBy f (l.map g) = (sortedBy (fun x => f (g x)) l).map g :=
  (List.map_insertionSort _ _ g l fun _ _ _ _ => Iff.rfl).symm
omit [Keyed T κ] in
theorem sort_by_key_spec {F} [Keyed K κ] (inst : core.ops.function.FnMut F T K) (o : core.cmp.Ord K) [Cmp o] (s : Slice T)
    (f : F) (g : T → K) (h : ∀ x ∈ s.val, inst.call_mut f x = ok (g x, f)) :
    alloc.slice.Slice.sort_by_key inst o s f ⦃ r => r.val = sortedBy (fun x => key (g x)) s.val ⦄ := by
  obtain ⟨l, e, hl⟩ := keyed_eq inst f g s.val h
  simp only [alloc.slice.Slice.sort_by_key, e, bind_tc_ok]
  refine spec_bind (exists_imp_spec (sorted_eq _ (fun x : K × T => key x.1) (fun a b => cmp_eq o a.1 b.1) l.val)) ?_
  intro m hm
  refine (spec_ok _).2 ?_
  simp [hm, hl, sortedBy_map, Function.comp_def]
theorem repeats_eq {U} (eq : U → U → Result Bool) (f : U → κ) (h : ∀ a b, eq a b = ok (decide (f a = f b))) :
    ∀ l : List U, repeats eq l = ok (!decide (l.IsChain fun a b => f a ≠ f b))
  | [] | [_] => by simp [repeats]
  | x :: y :: l => by
    rw [repeats, h, bind_tc_ok, repeats_eq eq f h (y :: l)]
    by_cases e : f y = f x
    · simp [e]
    · simp [e, Ne.symm e]
/-- try_from gives the items in order if no two neighbours in that order are equal, and an error if not. -/
theorem oset_try_from_spec (o : core.cmp.Ord T) [Cmp o] [Same o.eqInst.partialEqInst] (v : alloc.vec.Vec T) :
    Set.Insts.CoreConvertTryFromVecError.try_from o v ⦃ r =>
      if (sortedBy key v.val).IsChain (fun a b => key a ≠ key b) then ∃ s, r = .Ok s ∧ s.items.val = sortedBy key v.val
      else r = .Err .DuplicateKey ⦄ := by
  obtain ⟨m, e, hm⟩ := sorted_eq o key (cmp_eq o) v.val
  have he : ∀ a b : T, o.eqInst.partialEqInst.eq a b = ok (decide (key a = key b)) := fun a b => by
    obtain ⟨c, e, hc⟩ := Same.eq (i := o.eqInst.partialEqInst) a b
    rw [e]; congr 1; cases c <;> simp_all [key_inj]
  simp only [Set.Insts.CoreConvertTryFromVecError.try_from, e, bind_tc_ok, repeats_eq _ key he, spec_ok, hm]
  split_ifs <;> simp_all
/-- try_from of pairs, the same by their keys. -/
theorem omap_try_from_spec (o : core.cmp.Ord T) [Cmp o] [Same o.eqInst.partialEqInst] (v : alloc.vec.Vec (T × V)) :
    Map.Insts.CoreConvertTryFromVecPairError.try_from o v ⦃ r =>
      let l := sortedBy (fun x : T × V => key x.1) v.val
      if l.IsChain (fun a b => key a.1 ≠ key b.1) then
        ∃ m, r = .Ok m ∧ m.names.items.val = l.map (·.1) ∧ m.cells.val = l.map (·.2)
      else r = .Err .DuplicateKey ⦄ := by
  have he : ∀ a b : T × V, o.eqInst.partialEqInst.eq a.1 b.1 = ok (decide (key a.1 = key b.1)) := fun a b => by
    obtain ⟨c, e, hc⟩ := Same.eq (i := o.eqInst.partialEqInst) a.1 b.1
    rw [e]; congr 1; cases c <;> simp_all [key_inj]
  unfold Map.Insts.CoreConvertTryFromVecPairError.try_from
  refine spec_bind (exists_imp_spec (sorted_eq _ (fun x : T × V => key x.1) (fun a b => cmp_eq o a.1 b.1) v.val)) ?_
  intro m hm
  simp only [repeats_eq _ (fun x : T × V => key x.1) he, bind_tc_ok, spec_ok, hm]
  split_ifs <;> simp_all
@[step] theorem get_value_mut_spec (o : core.cmp.Ord T) [Cmp o] (m : Map T V) (x : T) : m.get_value_mut o x ⦃ r back =>
    r = (m.names.items.val.findIdx? (key · = key x)).bind (m.cells.val[·]?) ∧ back none = m ∧ ∀ y, (back (some y)).names = m.names ∧
      (back (some y)).cells.val = ((m.names.items.val.findIdx? (key · = key x)).map (m.cells.val.set · y)).getD m.cells.val ⦄ := by
  unfold Map.get_value_mut
  step as ⟨i, hi⟩
  rw [← hi]; cases i <;> simp
theorem rising_eq (o : core.cmp.Ord T) [Cmp o] : ∀ l : List T, Ascends l → core.slice.rising o l = ok true
  | [], _ | [_], _ => rfl
  | x :: y :: l, h => by
    obtain ⟨hx, hl⟩ := ascends_cons.1 h
    simp [core.slice.rising, cmp_eq o, hx y List.mem_cons_self, rising_eq o (y :: l) hl]
theorem sought_spec (o : core.cmp.Ord T) [Cmp o] (x : T) : ∀ (l : List T) (i : ℕ), Ascends l → i + l.length ≤ Usize.max →
    core.slice.sought o x l i ⦃ r => ∃ j : Usize, j.val = i + l.countP (key · < key x) ∧
      r = if has l (key x) then .Ok j else .Err j ⦄
  | [], i, _, h => (spec_ok _).2 ⟨_, usize_mk_val i (by simpa using h), by simp [has]⟩
  | y :: l, i, hl, h => by
    obtain ⟨hy, hl⟩ := ascends_cons.1 hl
    simp only [List.length_cons] at h
    rw [core.slice.sought, cmp_eq o, bind_tc_ok]
    rcases lt_trichotomy (key y) (key x) with e | e | e
    · rw [rank_lt e]
      refine spec_mono (sought_spec o x l (i + 1) hl (by omega)) ?_
      rintro r ⟨j, hj, rfl⟩
      exact ⟨j, by simp [hj, e]; omega, by simp [has, ne_of_lt e]⟩
    · have : l.countP (key · < key x) = 0 := List.countP_eq_zero.2 fun z hz => by simpa using (e ▸ hy z hz).le
      rw [e, rank_self]
      exact (spec_ok _).2 ⟨_, by rw [usize_mk_val i (by omega)]; simp [e, this], by simp [has, e]⟩
    · have : l.countP (key · < key x) = 0 := List.countP_eq_zero.2 fun z hz => by simpa using (e.trans (hy z hz)).le
      have hx : x ∉ y :: l := fun f => by
        rcases List.mem_cons.1 f with rfl | f
        · simp at e
        · exact absurd (hy x f) (not_lt_of_gt e)
      rw [rank_gt e]
      exact (spec_ok _).2 ⟨_, by rw [usize_mk_val i (by omega)]; simp [not_lt_of_gt e, this], by rw [if_neg (by rwa [has_iff])]⟩
/-- binary_search on rising items gives the count of the items below x, as Ok if the slice holds x. -/
@[step] theorem binary_search_spec (o : core.cmp.Ord T) [Cmp o] (s : Slice T) (x : T) (h : Ascends s.val) :
    core.slice.Slice.binary_search o s x ⦃ r => ∃ j : Usize, j.val = s.val.countP (key · < key x) ∧
      r = if has s.val (key x) then .Ok j else .Err j ⦄ := by
  simp only [core.slice.Slice.binary_search, rising_eq o _ h, bind_tc_ok, if_true]
  simpa using sought_spec o x s.val 0 h (by simp)

end Refine.Maps
