import Aggregate.Statement.QuantumSteps
/-! # The database as a sorted list -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Aggregate.Quantum.Steps
open Classical Common Function _root_.Quantum
open _root_.Quantum.Extract (DB)
variable {C Y : Type} [LinearOrder C]

/-- Sorted by input. -/
abbrev Rising (l : List (C × Y)) : Prop := l.Pairwise (·.1 < ·.1)
theorem Rising.ext {l l' : List (C × Y)} (h : Rising l) (h' : Rising l') (e : ∀ x, x ∈ l ↔ x ∈ l') : l = l' :=
  haveI : Std.Irrefl fun x y : C × Y => x.1 < y.1 := ⟨fun _ => lt_irrefl _⟩
  haveI : Std.Antisymm fun x y : C × Y => x.1 < y.1 := ⟨fun _ _ a b => (lt_asymm a b).elim⟩
  h.eq_of_mem_iff h' e
theorem split_count (cs : List C) (l : List (C × Y)) : (split cs l).2.2 ≤ cs.length + 2 * l.length := by
  fun_induction split cs l <;> simp_all +zetaDelta <;> omega
theorem split_eq {cs : List C} {l : List (C × Y)} (hc : cs.Pairwise (· ≤ ·)) (hl : Rising l) :
    (split cs l).1 = l.filter (·.1 ∈ cs) ∧ (split cs l).2.1 = l.filter (·.1 ∉ cs) := by
  fun_induction split cs l with
  | case1 l => simp
  | case2 => simp
  | case3 c cs e l h r ih =>
    have n : ∀ x ∈ e :: l, x.1 ≠ c := fun x hx => ((List.mem_cons.1 hx).elim (fun u => u ▸ h)
      fun u => h.trans ((List.pairwise_cons.1 hl).1 x u)).ne'
    obtain ⟨a, b⟩ := ih (List.pairwise_cons.1 hc).2 hl
    exact ⟨a.trans (List.filter_congr fun x hx => by simp [n x hx]), b.trans (List.filter_congr fun x hx => by simp [n x hx])⟩
  | case4 cs e l h r ih =>
    obtain ⟨a, b⟩ := ih hc (List.pairwise_cons.1 hl).2
    exact ⟨by simp [r, a], by simp [r, b]⟩
  | case5 c cs e l h r h' ih =>
    obtain ⟨a, b⟩ := ih hc (List.pairwise_cons.1 hl).2
    have lt : e.1 < c := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')
    have n : e.1 ∉ c :: cs := fun u => (List.mem_cons.1 u).elim lt.ne fun u =>
      (lt.trans_le ((List.pairwise_cons.1 hc).1 _ u)).false
    exact ⟨by rw [List.filter_cons_of_neg (by simpa using n)]; exact a, by rw [List.filter_cons_of_pos (by simpa using n), ← b]⟩
theorem merge_eq {ι : Type} (key : ι → C) (l l' : List ι) :
    (merge key l l').1 = l.merge l' (fun a b => key a ≤ key b) ∧ (merge key l l').2 ≤ l.length + l'.length := by
  fun_induction merge key l l' <;> simp_all +zetaDelta [List.cons_merge_cons] <;> omega
theorem merge_sorted {ι : Type} (key : ι → C) {l l' : List ι} (h : l.Pairwise (key · ≤ key ·)) (h' : l'.Pairwise (key · ≤ key ·)) :
    (merge key l l').1.Pairwise (key · ≤ key ·) ∧ (merge key l l').1.Perm (l ++ l') := by
  rw [(merge_eq key l l').1]
  refine ⟨?_, List.merge_perm_append _⟩
  simpa using List.pairwise_merge (le := fun a b => key a ≤ key b) (fun a b c => by simpa using le_trans)
    (fun a b => by simpa using le_total _ _) l l' (by simpa using h) (by simpa using h')
theorem sort_spec (h : ℕ) (l : List C) (hl : l.length ≤ 2 ^ h) :
    (sort h l).1.Pairwise (· ≤ ·) ∧ (sort h l).1.Perm l ∧ (sort h l).2 ≤ l.length * h := by
  induction h generalizing l with
  | zero =>
    refine ⟨?_, .refl _, Nat.zero_le _⟩
    match l, hl with
    | [], _ => exact .nil
    | [_], _ => exact List.pairwise_singleton _ _
  | succ h ih =>
    obtain ⟨a1, a2, a3⟩ := ih (l.take (l.length / 2)) (by rw [List.length_take]; omega)
    obtain ⟨b1, b2, b3⟩ := ih (l.drop (l.length / 2)) (by rw [List.length_drop]; omega)
    have m := merge_sorted id a1 b1
    have c := (merge_eq id (sort h (l.take (l.length / 2))).1 (sort h (l.drop (l.length / 2))).1).2
    have e : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length = l.length := by simp; omega
    rw [a2.length_eq, b2.length_eq, e] at c
    refine ⟨m.1, m.2.trans ((a2.append b2).trans (.of_eq (List.take_append_drop _ _))), ?_⟩
    show _ + _ + _ ≤ _
    nlinarith
variable [Fintype C]
theorem mem_listOf (D : DB C Y) (x : C × Y) : x ∈ listOf D ↔ D x.1 = some x.2 := by
  obtain ⟨c, y⟩ := x
  simp only [listOf, List.mem_filterMap, Finset.mem_sort, Finset.mem_univ, true_and, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, h, e, e'⟩ => e ▸ e' ▸ h, fun h => ⟨c, y, h, rfl, rfl⟩⟩
theorem rising_listOf (D : DB C Y) : Rising (listOf D) :=
  (Finset.sortedLT_sort _).pairwise.filterMap _ fun a a' h b e b' e' => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e'
    exact h
theorem length_listOf (D : DB C Y) : (listOf D).length = (Finset.univ.filter fun c => D c ≠ none).card := by
  have n : ((listOf D).map Prod.fst).Nodup := (List.pairwise_map.2 (rising_listOf D) : List.Pairwise (· < ·) _).nodup
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup n]
  refine congrArg _ (Finset.ext fun c => ?_)
  simp [mem_listOf, Option.ne_none_iff_exists']
theorem listOf_injective : Injective (listOf (C := C) (Y := Y)) := fun D D' e => funext fun c => Option.ext fun y =>
  (mem_listOf D (c, y)).symm.trans (e ▸ mem_listOf D' (c, y))
theorem filter_listOf (D : DB C Y) (T : Finset C) (p : C × Y → Bool) (hp : ∀ x, p x ↔ x.1 ∈ T) :
    (listOf D).filter p = listOf (keep T D) :=
  Rising.ext ((rising_listOf D).filter _) (rising_listOf _) fun x => by
    rw [List.mem_filter, mem_listOf, mem_listOf, hp, keep]
    by_cases h : x.1 ∈ T <;> simp [h]
theorem pass_spec (D : DB C Y) (xs : List C) (D' : DB C Y) : let r := pass xs D D'; let T := xs.toFinset
    r.1 = listOf (keep T D) ∧ r.2.1 = listOf (keep Tᶜ D) ∧ r.2.2.1 = listOf (fun c => if c ∈ T then D' c else D c) ∧
      r.2.2.2 ≤ xs.length * (Nat.clog 2 xs.length + 2) + 3 * (listOf D).length := by
  obtain ⟨s1, s2, s3⟩ := sort_spec _ xs (Nat.le_pow_clog one_lt_two _)
  obtain ⟨a, b⟩ := split_eq s1 (rising_listOf D)
  rw [filter_listOf D xs.toFinset _ fun x => by simp [s2.mem_iff]] at a
  rw [filter_listOf D xs.toFinsetᶜ _ fun x => by simp [s2.mem_iff]] at b
  have le {E : DB C Y} : (listOf E).Pairwise (·.1 ≤ ·.1) := (rising_listOf E).imp le_of_lt
  have m := merge_sorted Prod.fst (le (E := keep xs.toFinset D')) (le (E := keep xs.toFinsetᶜ D))
  have mem (x) : x ∈ listOf (keep xs.toFinset D') ++ listOf (keep xs.toFinsetᶜ D) ↔
      x ∈ listOf (fun c => if c ∈ xs.toFinset then D' c else D c) := by
    simp only [List.mem_append, mem_listOf, keep]
    by_cases h : x.1 ∈ xs <;> simp [h]
  have c1 := split_count (sort (Nat.clog 2 xs.length) xs).1 (listOf D)
  have c2 := (merge_eq Prod.fst (listOf (keep xs.toFinset D')) (listOf (keep xs.toFinsetᶜ D))).2
  have c3 : (listOf (keep xs.toFinset D')).length ≤ xs.length := by
    rw [length_listOf]
    exact (Finset.card_le_card fun c hc => by by_contra n; exact (Finset.mem_filter.1 hc).2 (if_neg n)).trans (List.toFinset_card_le xs)
  have c4 : (listOf (keep xs.toFinsetᶜ D)).length ≤ (listOf D).length := b ▸ (split_eq s1 (rising_listOf D)).2 ▸ List.length_filter_le _ _
  refine ⟨a, b, ?_, ?_⟩ <;> simp only [pass, b]
  · have nd : ((merge Prod.fst (listOf (keep xs.toFinset D')) (listOf (keep xs.toFinsetᶜ D))).1.map Prod.fst).Nodup := by
      refine (m.2.map _).nodup_iff.2 ?_
      have one (E : DB C Y) : ((listOf E).map Prod.fst).Nodup := (List.pairwise_map.2 (rising_listOf E) : List.Pairwise (· < ·) _).nodup
      rw [List.map_append]
      refine List.nodup_append.2 ⟨one _, one _, fun x hx y hy e => ?_⟩
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      rw [mem_listOf, keep] at hx' hy'
      by_cases h : y.1 ∈ xs <;> simp [e, h] at hx' hy'
    exact Rising.ext ((m.1.and (List.pairwise_map.1 nd)).imp fun h => lt_of_le_of_ne h.1 h.2) (rising_listOf _)
      fun x => m.2.mem_iff.trans (mem x)
  · rw [s2.length_eq] at c1
    nlinarith
theorem lists : Lists C Y := ⟨listOf_injective, fun D =>
  ⟨⟨rising_listOf D, fun c y => mem_listOf D (c, y), length_listOf D⟩, pass_spec D⟩⟩
end Aggregate.Quantum.Steps
