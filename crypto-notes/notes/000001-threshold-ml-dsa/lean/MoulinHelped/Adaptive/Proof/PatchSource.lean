import MoulinHelped.Adaptive.Proof.PatchTailDefs
/-! # The roles of the rounding parties pass by a permutation -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G}

/-- The f + 1 least parties outside E. -/
def firsts (d : Transcript G) (E : Finset (Party G)) : List (Party G) := ((d.task.holders \ E).sort (· ≤ ·)).take (d.task.f + 1)
theorem source_eq (d : Transcript G) (i : Party G) : source D j d i = if j ∉ firsts d D then i else if i = j then (firsts d (insert j D)).getLastD i
    else if i ∈ firsts d (insert j D) then (firsts d D).getD ((firsts d (insert j D)).idxOf i) i else i := rfl
theorem firsts_nodup (d : Transcript G) (E : Finset (Party G)) : (firsts d E).Nodup := (sort_nodup _ _).sublist (List.take_sublist _ _)
theorem mem_firsts' {d : Transcript G} {E : Finset (Party G)} {i : Party G} :
    i ∈ firsts d E ↔ i ∈ d.task.holders \ E ∧ #{k ∈ d.task.holders \ E | k < i} < d.task.f + 1 := @mem_take_sort (Bad.of E) _ _ _ _ _
theorem firsts_facts {d : Transcript G} {E : Finset (Party G)} (hG : @Setup.Ok (Bad.of E) G) (ht : d.task.Ok) (hn : d.task.receivers = ∅) :
    (firsts d E).length = d.task.f + 1 ∧ ∀ i ∈ firsts d E, i ∈ d.task.rounders \ E := by
  let := Bad.of E
  have e : d.task.leastHonest = (firsts d E).toFinset := by rw [Task.leastHonest, corrupt_of]; rfl
  refine ⟨by rw [← List.toFinset_card_of_nodup (firsts_nodup d E), ← e, firsts_card hG ht hn], fun i hi => ?_⟩
  have := firsts_subset hG ht (e ▸ List.mem_toFinset.2 hi)
  rwa [corrupt_of] at this
theorem firsts_step {d : Transcript G} {i : Party G} (hi : i ∈ firsts d D) (hij : i ≠ j) : i ∈ firsts d (insert j D) := by
  obtain ⟨h1, h2⟩ := mem_firsts'.1 hi
  refine mem_firsts'.2 ⟨by simpa [hij] using h1, lt_of_le_of_lt (card_le_card fun k hk => ?_) h2⟩
  simp only [mem_filter, mem_sdiff, mem_insert, not_or] at hk ⊢; tauto
theorem firsts_last (H : Due D j X) (hj : j ∈ firsts X.d D) (i : Party G) :
    (firsts X.d (insert j D)).getLastD i ∈ firsts X.d (insert j D) ∧ (firsts X.d (insert j D)).getLastD i ∉ firsts X.d D := by
  have len := (firsts_facts H.okE H.ok H.plan.2).1
  set L := (X.d.task.holders \ insert j D).sort (· ≤ ·) with hL
  have lt : X.d.task.f < L.length := by
    have : (firsts X.d (insert j D)).length ≤ L.length := (List.take_sublist _ _).length_le
    omega
  have e : firsts X.d (insert j D) = L.take X.d.task.f ++ [L[X.d.task.f]] := by
    rw [firsts, List.take_add_one, List.getElem?_eq_getElem lt]; rfl
  have nd := firsts_nodup X.d (insert j D)
  have last : (firsts X.d (insert j D)).getLastD i = L[X.d.task.f] := by rw [e, List.getLastD_concat]
  have mem : L[X.d.task.f] ∈ firsts X.d (insert j D) := by rw [e]; exact List.mem_append_right _ (List.mem_singleton_self _)
  rw [last]
  refine ⟨mem, fun hx => ?_⟩
  generalize L[X.d.task.f] = x at e mem hx
  have out : x ∉ L.take X.d.task.f := fun hm => by
    rw [e] at nd
    exact (List.nodup_append.1 nd).2.2 x hm x (by simp) rfl
  have m1 := (mem_firsts'.1 mem).1
  have big : X.d.task.f ≤ #{k ∈ X.d.task.holders \ insert j D | k < x} :=
    not_lt.1 fun lt => out ((@mem_take_sort (Bad.of D) _ _ _ _ _).2 ⟨m1, lt⟩)
  obtain ⟨j1, j2⟩ := mem_firsts'.1 hj
  obtain ⟨x1, x2⟩ := mem_firsts'.1 hx
  have ne : x ≠ j := fun e => (mem_sdiff.1 m1).2 (e ▸ mem_insert_self _ _)
  rcases lt_or_gt_of_ne ne with l | l
  · have sub : insert x {k ∈ X.d.task.holders \ insert j D | k < x} ⊆ {k ∈ X.d.task.holders \ D | k < j} := fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · exact mem_filter.2 ⟨x1, l⟩
      · simp only [mem_filter, mem_sdiff, mem_insert, not_or] at hk ⊢
        exact ⟨⟨hk.1.1, hk.1.2.2⟩, hk.2.trans l⟩
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp)] at this
    omega
  · have sub : insert j {k ∈ X.d.task.holders \ insert j D | k < x} ⊆ {k ∈ X.d.task.holders \ D | k < x} := fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · exact mem_filter.2 ⟨j1, l⟩
      · simp only [mem_filter, mem_sdiff, mem_insert, not_or] at hk ⊢
        exact ⟨⟨hk.1.1, hk.1.2.2⟩, hk.2⟩
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp)] at this
    omega
theorem firsts_at (H : Due D j X) {i : Party G} (hi : i ∈ firsts X.d (insert j D)) :
    ∃ lt : (firsts X.d (insert j D)).idxOf i < (firsts X.d D).length,
      (firsts X.d D).getD ((firsts X.d (insert j D)).idxOf i) i = (firsts X.d D)[(firsts X.d (insert j D)).idxOf i] := by
  have lt := List.idxOf_lt_length_of_mem hi
  rw [(firsts_facts H.okE H.ok H.plan.2).1, ← (firsts_facts H.okD H.ok H.plan.2).1] at lt
  exact ⟨lt, List.getD_eq_getElem _ _ lt⟩

theorem source_bij (H : Due D j X) : Bijective (source D j X.d) := by
  refine Finite.injective_iff_bijective.1 fun a b e => ?_
  by_cases hj : j ∈ firsts X.d D
  swap
  · simpa only [source_eq, hj, not_false_eq_true, if_true] using e
  simp only [source_eq, hj, not_true_eq_false, if_false] at e
  have step {i : Party G} (hi : i ∈ firsts X.d D) (hij : i ≠ j) := firsts_step hi hij
  split_ifs at e with a1 b1 b2 a2 b1 b2 b1 b2
  · rw [a1, b1]
  · obtain ⟨lt, q⟩ := firsts_at H b2
    exact absurd (e ▸ q ▸ List.getElem_mem lt) (firsts_last H hj a).2
  · exact absurd (e ▸ (firsts_last H hj a).1) b2
  · obtain ⟨lt, q⟩ := firsts_at H a2
    exact absurd (e ▸ q ▸ List.getElem_mem lt) (firsts_last H hj b).2
  · obtain ⟨lt, q⟩ := firsts_at H a2; obtain ⟨lt', q'⟩ := firsts_at H b2
    rw [q, q', (firsts_nodup _ _).getElem_inj_iff] at e
    exact (List.idxOf_inj a2).1 e
  · obtain ⟨lt, q⟩ := firsts_at H a2
    exact absurd (step (e ▸ q ▸ List.getElem_mem lt) b1) b2
  · exact absurd (e ▸ (firsts_last H hj b).1) a2
  · obtain ⟨lt, q⟩ := firsts_at H b2
    exact absurd (step (e ▸ q ▸ List.getElem_mem lt) a1) a2
  · exact e
theorem source_cases (H : Due D j X) (i : Party G) :
    source D j X.d i = i ∨ i ∈ X.d.task.rounders \ D ∧ source D j X.d i ∈ X.d.task.rounders \ D := by
  have new (k) (hk : k ∈ firsts X.d (insert j D)) : k ∈ X.d.task.rounders \ D :=
    sdiff_subset_sdiff subset_rfl (subset_insert _ _) ((firsts_facts H.okE H.ok H.plan.2).2 k hk)
  have old := (firsts_facts H.okD H.ok H.plan.2).2
  by_cases hj : j ∈ firsts X.d D
  swap
  · exact .inl (by simp only [source_eq, hj, not_false_eq_true, if_true])
  simp only [source_eq, hj, not_true_eq_false, if_false]
  split_ifs with a1 a2
  · exact .inr ⟨a1 ▸ old j hj, new _ (firsts_last H hj i).1⟩
  · obtain ⟨lt, q⟩ := firsts_at H a2
    exact .inr ⟨new i a2, old _ (q ▸ List.getElem_mem lt)⟩
  · exact .inl rfl
theorem source_mem (H : Due D j X) (i : Party G) : source D j X.d i ∈ X.d.task.rounders \ D ↔ i ∈ X.d.task.rounders \ D := by
  rcases source_cases H i with e | e
  · rw [e]
  · exact iff_of_true e.2 e.1
theorem source_home (H : Due D j X) (i : Party G) : G.committee (source D j X.d i) = G.committee i := by
  let := Bad.of D
  rcases source_cases H i with e | e
  · rw [e]
  · rw [home_eq H.ok (rounders_old (mem_sdiff.1 e.1).1), home_eq H.ok (rounders_old (mem_sdiff.1 e.2).1)]
theorem sum_source (H : Due D j X) {M : Type} [AddCommMonoid M] (v : Party G → M) :
    ∑ i ∈ X.d.task.rounders \ D, v (source D j X.d i) = ∑ i ∈ X.d.task.rounders \ D, v i :=
  sum_bijective _ (source_bij H) (fun i => (source_mem H i).symm) fun _ _ => rfl
end MoulinHelped.Adaptive.Patch
