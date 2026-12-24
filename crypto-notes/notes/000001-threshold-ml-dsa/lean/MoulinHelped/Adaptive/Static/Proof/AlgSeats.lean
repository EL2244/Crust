-- Counterpart under static corruption: `MoulinHelped.Proof.AlgSeats`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G} {i j : Party G}

theorem point_le (hG : G.Ok) (j : Party G) : 1 ≤ G.point j ∧ G.point j ≤ 128 := hG.1 j
theorem point_injOn (hG : G.Ok) (ρ : ℕ) : Set.InjOn G.point (G.members ρ : Set (Party G)) := (hG.2 ρ).1.injOn
theorem old_subset (ht : t.Ok) : t.parties ⊆ G.members t.committee := ht.1
theorem roster_bounds (hG : G.Ok) {ρ : ℕ} (hne : (G.members ρ).Nonempty) :
    1 ≤ G.f ρ ∧ 2 * G.f ρ + 1 ≤ G.minBatch ρ ∧ G.minBatch ρ ≤ #(G.members ρ) ∧ #(G.members ρ ∩ G.corrupt) ≤ G.f ρ :=
  have h := (hG.2 ρ).2.2.resolve_left hne.ne_empty
  ⟨h.1.1, (G.le_least ρ).2, h.2.1, (hG.2 ρ).2.1⟩
theorem f_lt (hG : G.Ok) (ht : t.Ok) : 1 ≤ t.f ∧ t.f + 1 ≤ #t.parties := by have := ht.counts hG; omega
theorem holders_ge (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : 2 * t.f + 1 ≤ #t.holders :=
  (G.le_least _).2.trans (ht.least_holders hG hn)
theorem f_bounds (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : 1 ≤ t.f ∧ 2 * t.f + 1 ≤ #t.parties :=
  ⟨(f_lt hG ht).1, (holders_ge hG ht hn).trans (card_le_card t.holders_subset)⟩
theorem corrupt_le (hG : G.Ok) (ht : t.Ok) : #(t.parties ∩ G.corrupt) ≤ t.f :=
  (card_le_card (inter_subset_inter_right (old_subset ht))).trans (hG.2 _).2.1
theorem new_eq_empty (ht : t.Ok) : t.receivers = ∅ ↔ ∀ S k ρ, t ≠ .reshare S k ρ := by
  cases t with
  | keygen ρ => exact iff_of_true rfl fun _ _ _ h => by cases h
  | batch S k K => exact iff_of_true rfl fun _ _ _ h => by cases h
  | reshare S k ρ => exact iff_of_false ht.2.2.2.2.2.ne_empty fun h => h S k ρ rfl
theorem disjoint_old_new (ht : t.Ok) : Disjoint t.parties t.receivers := by
  cases t with
  | keygen ρ => exact disjoint_empty_right _
  | batch S k K => exact disjoint_empty_right _
  | reshare S k ρ =>
    refine disjoint_left.2 fun j hj hj' => ht.2.2.2.1 ?_
    have a : G.committee j = k.committee := (Finset.mem_filter.1 (ht.1 hj)).2
    simp [Task.receivers, Setup.members] at hj'
    omega

theorem dealers_nodup (t : Task G) : t.dealers.Nodup := by
  cases t with
  | keygen ρ => exact (sort_nodup _ _).sublist (List.take_sublist _ _)
  | batch S k K => exact (sort_nodup _ _).sublist (List.take_sublist _ _)
  | reshare S k ρ => exact sort_nodup _ _
theorem dealers_holders (t : Task G) : t.dealers.toFinset ⊆ t.holders := by
  intro j hj
  rw [List.mem_toFinset] at hj
  cases t with
  | keygen ρ => exact (mem_sort _).1 (List.mem_of_mem_take hj)
  | batch S k K => exact (mem_sort _).1 (List.mem_of_mem_take hj)
  | reshare S k ρ => exact (mem_sort _).1 hj
theorem dealers_subset (t : Task G) : t.dealers.toFinset ⊆ t.parties := (dealers_holders t).trans t.holders_subset
theorem dealers_length (hG : G.Ok) (ht : t.Ok) : t.dealers.length = if t.receivers = ∅ then 2 * t.f + 1 else #t.parties := by
  have hf := holders_ge hG ht
  cases t with
  | keygen ρ =>
    have hf := hf rfl
    rw [show (Task.keygen ρ : Task G).receivers = ∅ from rfl, if_pos rfl]; simp only [Task.dealers, List.length_take, length_sort]; omega
  | batch S k K =>
    have hf := hf rfl
    rw [show (Task.batch S k K : Task G).receivers = ∅ from rfl, if_pos rfl]
    simp only [Task.dealers, List.length_take, length_sort]; omega
  | reshare S k ρ =>
    rw [show (Task.reshare S k ρ : Task G).receivers = G.members ρ from rfl, if_neg ht.2.2.2.2.2.ne_empty]
    simp only [Task.dealers, length_sort]; rfl
theorem dealers_card (hG : G.Ok) (ht : t.Ok) :
    #t.dealers.toFinset = t.dealers.length ∧ t.dealers.length = if t.receivers = ∅ then 2 * t.f + 1 else #t.parties :=
  ⟨List.toFinset_card_of_nodup (dealers_nodup t), dealers_length hG ht⟩
theorem dealers_ge (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : 2 * t.f + 1 ≤ t.dealers.length := by
  rw [dealers_length hG ht, if_pos hn]
theorem dealers_gt (hG : G.Ok) (ht : t.Ok) : t.f + 1 ≤ t.dealers.length := by
  have hf := f_lt hG ht
  have hl := dealers_length hG ht
  split_ifs at hl <;> omega
theorem width_eq (hG : G.Ok) (ht : t.Ok) : t.width + t.f = t.dealers.length ∧ 1 ≤ t.width ∧
    (t.receivers = ∅ → t.width = t.f + 1) := by
  have hl := dealers_length hG ht
  have hg := dealers_gt hG ht
  unfold Task.width
  refine ⟨by omega, by omega, fun hn => ?_⟩
  rw [if_pos hn] at hl
  omega
theorem dealers_honest (hG : G.Ok) (ht : t.Ok) : t.width ≤ #(t.dealers.toFinset \ G.corrupt) := by
  have h1 := card_sdiff_add_card_inter t.dealers.toFinset G.corrupt
  have h2 : #(t.dealers.toFinset ∩ G.corrupt) ≤ t.f :=
    (card_le_card (inter_subset_inter_right (dealers_subset t))).trans (corrupt_le hG ht)
  have h3 := (dealers_card hG ht).1
  have h4 := (width_eq hG ht).1
  omega

theorem rounders_card (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : #t.rounders = 2 * t.f + 1 := by
  have hf := holders_ge hG ht hn
  rw [Task.rounders, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take,
    length_sort]
  omega
theorem rounders_subset (hG : G.Ok) (ht : t.Ok) : t.rounders ⊆ t.dealers.toFinset := by
  intro j hj
  rw [Task.rounders, List.mem_toFinset] at hj
  rw [List.mem_toFinset]
  cases t with
  | keygen ρ => exact List.take_subset_take_left _ (by omega) hj
  | batch S k K => exact List.take_subset_take_left _ (by omega) hj
  | reshare S k ρ => exact List.mem_of_mem_take hj
theorem corrupt_holders (hG : G.Ok) (ht : t.Ok) : #(t.holders ∩ G.corrupt) ≤ t.f :=
  (card_le_card (inter_subset_inter_right t.holders_subset)).trans (corrupt_le hG ht)
theorem least_honest (hG : G.Ok) (ht : t.Ok) {h : Party G} (hh : h ∈ t.holders \ G.corrupt) (hmin : ∀ j ∈ t.holders \ G.corrupt, h ≤ j) :
    h ∈ t.rounders ∧ h ∈ t.dealers := by
  have hr : h ∈ t.rounders := by
    have hmem : h ∈ t.holders.sort (· ≤ ·) := (mem_sort _).2 (mem_sdiff.1 hh).1
    have hnd : (t.holders.sort (· ≤ ·)).Nodup := sort_nodup _ _
    have hk := List.idxOf_lt_length_of_mem hmem
    have hsub : ((t.holders.sort (· ≤ ·)).take ((t.holders.sort (· ≤ ·)).idxOf h)).toFinset ⊆ t.holders ∩ G.corrupt := by
      intro j hj
      rw [List.mem_toFinset, List.mem_take_iff_getElem] at hj
      obtain ⟨m, hm, rfl⟩ := hj
      have hm' : m < (t.holders.sort (· ≤ ·)).idxOf h := lt_of_lt_of_le hm (min_le_left _ _)
      have hml : m < (t.holders.sort (· ≤ ·)).length := by omega
      have hjo : (t.holders.sort (· ≤ ·))[m] ∈ t.holders := (mem_sort (· ≤ ·)).1 (List.getElem_mem _)
      refine mem_inter.2 ⟨hjo, by_contra fun hc => ?_⟩
      have h1 := hmin _ (mem_sdiff.2 ⟨hjo, hc⟩)
      have h2 : (t.holders.sort (· ≤ ·))[m] ≤ (t.holders.sort (· ≤ ·))[(t.holders.sort (· ≤ ·)).idxOf h] :=
        List.pairwise_iff_getElem.1 (pairwise_sort t.holders (· ≤ ·)) m _ hml hk hm'
      rw [List.getElem_idxOf hk] at h2
      have h4 : (t.holders.sort (· ≤ ·))[m] = (t.holders.sort (· ≤ ·))[(t.holders.sort (· ≤ ·)).idxOf h] := by
        rw [List.getElem_idxOf hk]; exact le_antisymm h2 h1
      have h3 := (hnd.getElem_inj_iff).1 h4
      omega
    have hc := card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take] at hc
    have := corrupt_holders hG ht
    rw [Task.rounders, List.mem_toFinset, List.mem_take_iff_getElem]
    exact ⟨_, by omega, List.getElem_idxOf hk⟩
  exact ⟨hr, List.mem_toFinset.1 (rounders_subset hG ht hr)⟩
theorem honest_nonempty (hG : G.Ok) (ht : t.Ok) : (t.parties \ G.corrupt).Nonempty := by
  have h1 := card_sdiff_add_card_inter t.parties G.corrupt
  have h2 := f_lt hG ht
  have h3 := corrupt_le hG ht
  exact card_pos.1 (by omega)
theorem honest_holder (hG : G.Ok) (ht : t.Ok) : (t.holders \ G.corrupt).Nonempty := by
  by_cases hn : t.receivers = ∅
  · have h1 := card_sdiff_add_card_inter t.holders G.corrupt
    have h2 := holders_ge hG ht hn
    have h3 := corrupt_holders hG ht
    exact card_pos.1 (by omega)
  · rw [Task.holders_plain (Task.plain_of_new hn)]; exact honest_nonempty hG ht
theorem holders_honest (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : t.f + 1 ≤ #(t.holders \ G.corrupt) := by
  have h1 := card_sdiff_add_card_inter t.holders G.corrupt
  have h2 := holders_ge hG ht hn
  have h3 := corrupt_holders hG ht
  omega

theorem seats_nodup (t : Task G) (b : Bool) : (t.dealtTo b).Nodup := by
  cases b
  · simpa [Task.dealtTo] using dealers_nodup t
  · simp only [Task.dealtTo, if_true]; exact sort_nodup _ _
theorem seats_toFinset (t : Task G) (b : Bool) : (t.dealtTo b).toFinset =
    if b then (if t.receivers = ∅ then t.parties else t.receivers) else t.dealers.toFinset := by
  cases b
  · simp [Task.dealtTo]
  · simp only [Task.dealtTo, if_true]; exact sort_toFinset _ _
theorem dealer_mem_seats (ht : t.Ok) (hi : i ∈ t.dealers) (b : Bool) : i ∈ t.dealtTo b ↔ (b = false ∨ t.receivers = ∅) := by
  have hio : i ∈ t.parties := dealers_subset t (List.mem_toFinset.2 hi)
  rw [← List.mem_toFinset, seats_toFinset]
  cases b
  · simpa using hi
  · by_cases hn : t.receivers = ∅
    · simpa [hn] using hio
    · simpa [hn] using disjoint_left.1 (disjoint_old_new ht) hio
theorem degree_of (ht : t.Ok) (b : Bool) (h : b = false ∨ t.receivers = ∅) : t.degree b = t.f := by
  cases t with
  | keygen ρ => cases b <;> rfl
  | batch S k K => cases b <;> rfl
  | reshare S k ρ =>
    cases b
    · rfl
    · exact absurd (h.resolve_left (by decide)) ht.2.2.2.2.2.ne_empty
theorem seats_roster (hG : G.Ok) (ht : t.Ok) (b : Bool) (hd : b = true ∨ t.receivers = ∅) : ∃ ρ, (t.dealtTo b).toFinset ⊆ G.members ρ ∧ t.degree b = G.f ρ ∧
    1 ≤ t.degree b ∧ 2 * t.degree b + 1 ≤ #(t.dealtTo b).toFinset ∧ #((t.dealtTo b).toFinset ∩ G.corrupt) ≤ t.degree b := by
  have hc := corrupt_le hG ht
  by_cases hb : b = false ∨ t.receivers = ∅
  · have hn : t.receivers = ∅ := hb.elim (fun e => hd.resolve_left (by simp [e])) id
    have hf := f_bounds hG ht hn
    have hso : (t.dealtTo b).toFinset ⊆ t.parties := by
      rw [seats_toFinset]
      cases b
      · exact dealers_subset t
      · simp only [if_true, hb.resolve_left (by decide)]; exact Subset.rfl
    have hlen : 2 * t.f + 1 ≤ #(t.dealtTo b).toFinset := by
      rw [seats_toFinset]
      cases b
      · obtain ⟨h1, h2⟩ := dealers_card hG ht
        simp only [Bool.false_eq_true, if_false]
        rw [if_pos hn] at h2; omega
      · simp only [if_true, hb.resolve_left (by decide)]; omega
    rw [degree_of ht b hb]
    exact ⟨t.committee, hso.trans (old_subset ht), rfl, hf.1, hlen, (card_le_card (inter_subset_inter_right hso)).trans hc⟩
  · obtain ⟨hb1, hn⟩ := not_or.1 hb
    obtain rfl : b = true := by simpa using hb1
    cases t with
    | keygen ρ => exact absurd rfl hn
    | batch S k K => exact absurd rfl hn
    | reshare S k ρ =>
      have hr := roster_bounds hG ht.2.2.2.2.2
      have hs : (Task.dealtTo (.reshare S k ρ) true).toFinset = G.members ρ := by
        rw [seats_toFinset]; simp only [if_true, if_neg hn]; rfl
      have hd : (Task.reshare S k ρ : Task G).degree true = G.f ρ := rfl
      rw [hs, hd]
      exact ⟨ρ, Subset.rfl, rfl, hr.1, by omega, hr.2.2.2⟩
theorem exists_core (hG : G.Ok) (ht : t.Ok) : ∃ K ⊆ t.dealers.toFinset \ G.corrupt, #K = t.width :=
  exists_subset_card_eq (dealers_honest hG ht)
theorem exists_core_seats (hG : G.Ok) (ht : t.Ok) (b : Bool) (hd : b = true ∨ t.receivers = ∅) :
    ∃ K ⊆ (t.dealtTo b).toFinset \ G.corrupt, #K = t.degree b + 1 := by
  obtain ⟨ρ, -, -, h1, h2, h3⟩ := seats_roster hG ht b hd
  have := card_sdiff_add_card_inter (t.dealtTo b).toFinset G.corrupt
  exact exists_subset_card_eq (by omega)

theorem around_nodup {α : Type} [BEq α] [LawfulBEq α] {d : List α} (hd : d.Nodup) (i : α) :
    (d.drop (d.idxOf i + 1) ++ d.take (d.idxOf i)).Nodup ∧ i ∉ d.drop (d.idxOf i + 1) ++ d.take (d.idxOf i) := by
  by_cases hi : i ∈ d
  · have hl := List.idxOf_lt_length_of_mem hi
    have e : d = d.take (d.idxOf i) ++ i :: d.drop (d.idxOf i + 1) := by
      conv_lhs => rw [← List.take_append_drop (d.idxOf i) d, List.drop_eq_getElem_cons hl, List.getElem_idxOf]
    have p : d.Perm (i :: (d.drop (d.idxOf i + 1) ++ d.take (d.idxOf i))) := by
      conv_lhs => rw [e]
      exact List.perm_append_comm
    have := List.nodup_cons.1 (p.nodup_iff.1 hd)
    exact ⟨this.2, this.1⟩
  · rw [List.idxOf_of_notMem hi, List.drop_of_length_le (Nat.le_succ _), List.take_length, List.nil_append]
    exact ⟨hd, hi⟩
theorem rotate_last {α : Type} [BEq α] [LawfulBEq α] {d : List α} {i : α} (hi : i ∈ d) :
    d.rotate (d.idxOf i + 1) = (d.drop (d.idxOf i + 1) ++ d.take (d.idxOf i)) ++ [i] := by
  have hl := List.idxOf_lt_length_of_mem hi
  rw [List.rotate_eq_drop_append_take (by omega), List.take_add_one, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
  simp
theorem seeded_nodup (hG : G.Ok) (ht : t.Ok) (b : Bool) (hi : i ∈ t.dealers) : (t.seeded b i).Nodup := by
  unfold Task.seeded
  refine (List.nodup_rotate.2 ?_).sublist (List.take_sublist _ _)
  split_ifs
  · exact dealers_nodup t
  · exact seats_nodup t b
theorem seeded_subset (hG : G.Ok) (ht : t.Ok) (b : Bool) (hi : i ∈ t.dealers) : (t.seeded b i).toFinset ⊆ (t.dealtTo b).toFinset := by
  intro j hj
  rw [List.mem_toFinset] at hj
  unfold Task.seeded at hj
  have hj' := (List.rotate_perm _ _).subset (List.mem_of_mem_take hj)
  split_ifs at hj' with h
  · have hb := (dealer_mem_seats ht hi b).1 h
    rw [seats_toFinset]
    cases b
    · simpa using hj'
    · simp only [if_true, hb.resolve_left (by decide)]; exact dealers_subset t (List.mem_toFinset.2 hj')
  · exact List.mem_toFinset.2 hj'
theorem new_of_mem (ht : t.Ok) (hi : i ∈ t.dealers) {b : Bool} (hd : b = true ∨ t.receivers = ∅) (h : i ∈ t.dealtTo b) : t.receivers = ∅ :=
  hd.elim (fun e => ((dealer_mem_seats ht hi b).1 h).resolve_left (by simp [e])) id
theorem seeded_card (hG : G.Ok) (ht : t.Ok) (b : Bool) (hd : b = true ∨ t.receivers = ∅) (hi : i ∈ t.dealers) :
    #(t.seeded b i).toFinset = t.degree b + 1 := by
  rw [List.toFinset_card_of_nodup (seeded_nodup hG ht b hi)]
  obtain ⟨ρ, -, -, h1, h2, h3⟩ := seats_roster hG ht b hd
  rw [List.toFinset_card_of_nodup (seats_nodup t b)] at h2
  unfold Task.seeded
  rw [List.length_take, List.length_rotate]
  split_ifs with h
  · have := dealers_ge hG ht (new_of_mem ht hi hd h)
    have hd := degree_of ht b ((dealer_mem_seats ht hi b).1 h)
    omega
  · omega
theorem not_mem_seeded (hG : G.Ok) (ht : t.Ok) (b : Bool) (hd : b = true ∨ t.receivers = ∅) (hi : i ∈ t.dealers) : i ∉ t.seeded b i := by
  unfold Task.seeded
  split_ifs with h
  · rw [rotate_last hi]
    intro hm
    have hlen : t.degree b + 1 ≤ (t.dealers.drop (t.dealers.idxOf i + 1) ++ t.dealers.take (t.dealers.idxOf i)).length := by
      simp only [List.length_append, List.length_drop, List.length_take]
      have := List.idxOf_lt_length_of_mem hi
      have := dealers_ge hG ht (new_of_mem ht hi hd h)
      have hd := degree_of ht b ((dealer_mem_seats ht hi b).1 h)
      have := (f_lt hG ht).1
      omega
    rw [List.take_append_of_le_length hlen] at hm
    exact (around_nodup (dealers_nodup t) i).2 (List.mem_of_mem_take hm)
  · intro hm
    exact h ((List.rotate_perm _ _).subset (List.mem_of_mem_take hm))
theorem seats_cases (hi : i ∈ t.dealers) (b : Bool) (hj : j ∈ t.dealtTo b) : j = i ∨ j ∈ t.seeded b i ∨ t.Unseeded b i j := by
  by_cases h1 : j = i
  · exact .inl h1
  by_cases h2 : j ∈ t.seeded b i
  · exact .inr (.inl h2)
  exact .inr (.inr ⟨hi, hj, h1, h2⟩)
end MoulinHelped.Adaptive
