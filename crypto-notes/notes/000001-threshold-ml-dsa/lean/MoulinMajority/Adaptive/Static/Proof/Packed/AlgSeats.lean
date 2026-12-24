-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.AlgSeats`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset
variable {G : Setup} {t : Task G}

theorem seat_counts (ht : Ok t) : 1 ≤ t.f ∧ 2 ≤ t.slots ∧ t.slots ≤ 63 ∧ 2 * deg t + 1 ≤ #t.parties ∧ #t.parties ≤ 128 ∧
    2 * t.f + 1 ≤ #t.signers ∧ #t.signers ≤ #t.parties ∧ #(t.parties ∩ G.corrupt) ≤ t.f := by
  obtain ⟨hG, htk, hk⟩ := ht
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  obtain ⟨h1, h2, h3, -, -, -, h7⟩ := htk
  obtain ⟨-, hS, hw, hwS⟩ := h7.resolve_left fun e => Nat.succ_ne_zero _ e.1
  have hS' : 2 * (G.f key.committee + (k + 1) - 1) + 1 ≤ #S := hS
  have hw' : G.threshold key.committee ≤ w := hw
  have h1' : S ⊆ G.members key.committee := h1
  obtain ⟨j, hj⟩ := h2
  have hr := roster_bounds hG ⟨j, h1' hj⟩
  have h128 : #S ≤ 128 := by
    have := card_le_card_of_injOn G.point (t := Icc 1 128) (fun a _ => mem_Icc.2 (point_le hG a))
      ((point_injOn hG key.committee).mono (coe_subset.2 h1'))
    simpa using this
  have hc : #(S ∩ G.corrupt) ≤ G.f key.committee := (card_le_card (inter_subset_inter_right h1')).trans (hG.2 _).2.1
  have card : #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers = w := by
    show #((S.sort (· ≤ ·)).take w).toFinset = w
    rw [List.toFinset_card_of_nodup ((S.sort_nodup _).sublist (List.take_sublist _ _)), List.length_take, Finset.length_sort]
    omega
  change 1 ≤ G.f key.committee ∧ 2 ≤ k + 1 ∧ k + 1 ≤ 63 ∧ 2 * (G.f key.committee + (k + 1) - 1) + 1 ≤ #S ∧ #S ≤ 128 ∧
    2 * G.f key.committee + 1 ≤ #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers ∧
    #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers ≤ #S ∧ #(S ∩ G.corrupt) ≤ G.f key.committee
  rw [card]
  omega
theorem point_injOn_old (ht : Ok t) : Set.InjOn G.point (t.parties : Set (Party G)) :=
  (point_injOn ht.setup t.committee).mono (coe_subset.2 ht.task.1)
theorem seats_nodup (b : Bool) : (holders t b).Nodup := Finset.sort_nodup _ _
theorem seats_sub (b : Bool) : (holders t b).toFinset ⊆ t.parties := by
  unfold holders
  rw [Finset.sort_toFinset]
  split_ifs
  · exact Task.keepers_subset t
  · exact subset_rfl
theorem seats_length (b : Bool) : (holders t b).length = if b then #t.signers else #t.parties := by
  unfold holders; cases b <;> simp [Finset.length_sort]
theorem exists_honest (ht : Ok t) : ∃ H ⊆ t.parties \ G.corrupt, #H = width t := by
  have h := seat_counts ht
  have := card_sdiff_add_card_inter t.parties G.corrupt
  exact exists_subset_card_eq (by unfold width; omega)

theorem fixers (ht : Ok t) (b : Bool) (i : Party G) (g : ℕ) :
    (toldParties t b i g).toFinset ⊆ (holders t b).toFinset.erase i ∧
    #((holders t b).toFinset.erase i \ (toldParties t b i g).toFinset) = degree t b + 1 := by
  have hN : degree t b + 2 ≤ (holders t b).length := by
    have h := seat_counts ht; simp only [deg] at h
    rw [seats_length]; cases b <;> simp only [degree, deg, if_true, if_false, Bool.false_eq_true] <;> omega
  have hLn := seats_nodup (t := t) b
  have hOn : (openParties t b g).Nodup := (List.nodup_rotate.2 hLn).sublist (List.take_sublist _ _)
  have hOL : ∀ a ∈ openParties t b g, a ∈ holders t b := fun a ha => List.mem_rotate.1 (List.mem_of_mem_take ha)
  have hOc : (openParties t b g).length = (holders t b).length - degree t b - 1 := by
    rw [openParties, List.length_take, List.length_rotate]; omega
  have hcL := List.toFinset_card_of_nodup hLn
  have hcO := List.toFinset_card_of_nodup hOn
  have key (A : Finset (Party G)) (hA : A ⊆ (holders t b).toFinset.erase i) :
      #((holders t b).toFinset.erase i \ A) = #((holders t b).toFinset.erase i) - #A := card_sdiff_of_subset hA
  unfold toldParties; dsimp only
  by_cases hi : i ∈ holders t b
  · rw [if_neg (not_not.2 hi)]
    have hce : #((holders t b).toFinset.erase i) = (holders t b).length - 1 := by
      rw [card_erase_of_mem (List.mem_toFinset.2 hi), hcL]
    by_cases hiO : i ∈ openParties t b g
    · rw [if_pos hiO]
      have hsub : ((openParties t b g).erase i).toFinset ⊆ (holders t b).toFinset.erase i := fun a ha => by
        rw [List.mem_toFinset, hOn.mem_erase_iff] at ha
        exact mem_erase.2 ⟨ha.1, List.mem_toFinset.2 (hOL a ha.2)⟩
      refine ⟨hsub, ?_⟩
      rw [key _ hsub, hce, List.toFinset_card_of_nodup (hOn.erase i), List.length_erase_of_mem hiO, hOc]; omega
    · rw [if_neg hiO]
      have hsub : (openParties t b g).tail.toFinset ⊆ (holders t b).toFinset.erase i := fun a ha => by
        rw [List.mem_toFinset] at ha
        have ha' := List.mem_of_mem_tail ha
        exact mem_erase.2 ⟨fun e => hiO (e ▸ ha'), List.mem_toFinset.2 (hOL a ha')⟩
      refine ⟨hsub, ?_⟩
      rw [key _ hsub, hce, List.toFinset_card_of_nodup (hOn.sublist (List.tail_sublist _)), List.length_tail, hOc]; omega
  · rw [if_pos hi]
    have he : (holders t b).toFinset.erase i = (holders t b).toFinset :=
      erase_eq_of_notMem fun h => hi (List.mem_toFinset.1 h)
    have hsub : (openParties t b g).toFinset ⊆ (holders t b).toFinset.erase i := by
      rw [he]; exact fun a ha => List.mem_toFinset.2 (hOL a (List.mem_toFinset.1 ha))
    refine ⟨hsub, ?_⟩
    rw [key _ hsub, he, hcL, hcO, hOc]; omega

theorem honest_length {l : List (Party G)} (hl : l.Nodup) : (l.filter (· ∉ G.corrupt)).length = #(l.toFinset \ G.corrupt) := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]; congr 1; ext a; simp
theorem core_facts (ht : Ok t) (b : Bool) : core t b ⊆ (holders t b).toFinset \ G.corrupt ∧ #(core t b) = degree t b + 1 := by
  have hLn := seats_nodup (t := t) b
  refine ⟨fun a ha => ?_, ?_⟩
  · have := List.mem_of_mem_take (List.mem_toFinset.1 ha)
    rw [List.mem_filter] at this
    exact mem_sdiff.2 ⟨List.mem_toFinset.2 this.1, by simpa using this.2⟩
  · rw [core, List.toFinset_card_of_nodup ((hLn.filter _).sublist (List.take_sublist _ _)), List.length_take,
      honest_length hLn]
    have hsd := card_sdiff_add_card_inter (holders t b).toFinset G.corrupt
    have hC : #((holders t b).toFinset ∩ G.corrupt) ≤ t.f :=
      (card_le_card (inter_subset_inter_right (seats_sub b))).trans (seat_counts ht).2.2.2.2.2.2.2
    have h := seat_counts ht; simp only [deg] at h
    rw [List.toFinset_card_of_nodup hLn, seats_length] at hsd
    cases b <;> simp only [degree, deg, if_true, if_false, Bool.false_eq_true] at hsd ⊢ <;> omega
theorem take_filter_take {α : Type} {l : List α} {p : α → Bool} {m n : ℕ} (h : n ≤ ((l.take m).filter p).length) :
    (l.filter p).take n = ((l.take m).filter p).take n := by
  conv_lhs => rw [← List.take_append_drop m l, List.filter_append]
  exact List.take_append_of_le_length h
theorem honest_take (ht : Ok t) {m : ℕ} (hm : m ≤ #t.parties) :
    m - t.f ≤ (((t.parties.sort (· ≤ ·)).take m).filter (· ∉ G.corrupt)).length := by
  have hn : ((t.parties.sort (· ≤ ·)).take m).Nodup := (t.parties.sort_nodup _).sublist (List.take_sublist _ _)
  rw [honest_length hn]
  have hsd := card_sdiff_add_card_inter ((t.parties.sort (· ≤ ·)).take m).toFinset G.corrupt
  have hsub : ((t.parties.sort (· ≤ ·)).take m).toFinset ⊆ t.parties := fun a ha =>
    (Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 ha))
  have hC := (card_le_card (inter_subset_inter_right hsub)).trans (seat_counts ht).2.2.2.2.2.2.2
  rw [List.toFinset_card_of_nodup hn, List.length_take, Finset.length_sort] at hsd
  omega
theorem core_true (ht : Ok t) : core t true = t.core true ∧ t.afterCommit.core true = t.core true ∧
    t.core true ⊆ t.dealers.toFinset := by
  have hseats : ∀ u : Task G, u.receivers = ∅ → u.holders true = u.parties.sort (· ≤ ·) := fun u hu => by
    unfold Task.holders; rw [if_pos rfl, if_pos hu]
  have hcore : ∀ u : Task G, u.receivers = ∅ →
      u.core true = (((u.parties.sort (· ≤ ·)).filter (· ∉ G.corrupt)).take (u.degree true + 1)).toFinset :=
    fun u hu => by unfold Task.core; rw [hseats u hu]
  have h := seat_counts ht; simp only [deg] at h
  have hw := honest_take ht h.2.2.2.2.2.2.1
  have hb := honest_take ht (m := 2 * t.f + 1) (by omega)
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed ht.packed
  have hwS : w ≤ #S := by
    obtain ⟨-, -, -, -, -, -, h7⟩ := ht.task
    exact (h7.resolve_left fun e => Nat.succ_ne_zero _ e.1).2.2.2
  have hwk : #(Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers = w := by
    show #((S.sort (· ≤ ·)).take w).toFinset = w
    rw [List.toFinset_card_of_nodup ((S.sort_nodup _).sublist (List.take_sublist _ _)), List.length_take,
      Finset.length_sort]
    omega
  have hK : (Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers.sort (· ≤ ·) = (S.sort (· ≤ ·)).take w := by
    refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
      ((((Finset.sortedLT_sort S).pairwise).sublist (List.take_sublist _ _)).sortedLT) fun a => ?_
    rw [Finset.mem_sort]; exact List.mem_toFinset
  rw [hwk] at hw h
  have hw' : G.f key.committee + 1 ≤ (((S.sort (· ≤ ·)).take w).filter (· ∉ G.corrupt)).length := by
    have : w - G.f key.committee ≤ (((S.sort (· ≤ ·)).take w).filter (· ∉ G.corrupt)).length := hw
    have h6 : 2 * G.f key.committee + 1 ≤ w := h.2.2.2.2.2.1; omega
  have hb' : G.f key.committee + 1 ≤ (((S.sort (· ≤ ·)).take (2 * G.f key.committee + 1)).filter (· ∉ G.corrupt)).length := by
    have : 2 * G.f key.committee + 1 - G.f key.committee ≤
      (((S.sort (· ≤ ·)).take (2 * G.f key.committee + 1)).filter (· ∉ G.corrupt)).length := hb
    omega
  have e1 := take_filter_take (l := S.sort (· ≤ ·)) (p := (· ∉ G.corrupt)) hw'
  have e2 := take_filter_take (l := S.sort (· ≤ ·)) (p := (· ∉ G.corrupt)) hb'
  have hT : (Task.batch S key ⟨K, k + 1, w⟩ : Task G).core true =
      (((S.sort (· ≤ ·)).filter (· ∉ G.corrupt)).take (G.f key.committee + 1)).toFinset := hcore _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show ((((Task.batch S key ⟨K, k + 1, w⟩ : Task G).signers.sort (· ≤ ·)).filter (· ∉ G.corrupt)).take
      (G.f key.committee + 1)).toFinset = _
    rw [hK, hT, e1]
  · rw [hcore _ (by rw [Task.after_new]; rfl), Task.after_old, hK, hT, e1]; rfl
  · rw [hT, e2]
    intro a ha
    exact List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_of_mem_take (List.mem_toFinset.1 ha)))
end MoulinMajority.Adaptive.Packed
