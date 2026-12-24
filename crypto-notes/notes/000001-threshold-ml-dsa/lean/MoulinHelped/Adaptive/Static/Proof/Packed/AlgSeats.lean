-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.AlgSeats`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset
variable {G : Setup} {t : Task G}

theorem seat_counts (ht : Ok t) : 1 ≤ t.f ∧ 2 ≤ t.slots ∧ t.slots ≤ 63 ∧ 2 * deg t + 1 ≤ #t.parties ∧ #t.parties ≤ 128 ∧
    2 * t.f + 1 ≤ #t.holders ∧ #t.holders ≤ #t.parties ∧ #(t.parties ∩ G.corrupt) ≤ t.f := by
  obtain ⟨hG, htk, hk⟩ := ht
  have hw := holders_ge hG htk (Task.new_packed hk)
  have hf := f_lt hG htk
  have hc := corrupt_le hG htk
  have hs := card_le_card t.holders_subset
  have h128 : #t.parties ≤ 128 := by
    have := card_le_card_of_injOn G.point (s := t.parties) (t := Icc 1 128) (fun a _ => mem_Icc.2 (point_le hG a))
      ((point_injOn hG t.committee).mono (coe_subset.2 htk.1))
    simpa using this
  have h2 : 2 ≤ t.slots ∧ 2 * (t.f + t.slots - 1) + 1 ≤ #t.parties := by
    obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
    obtain ⟨h1, h2, -⟩ := htk.2.2.2.2.2.2.resolve_left fun e => Nat.succ_ne_zero _ e.1
    exact ⟨h1, h2⟩
  unfold deg
  omega
theorem point_injOn_old (ht : Ok t) : Set.InjOn G.point (t.parties : Set (Party G)) :=
  (point_injOn ht.setup t.committee).mono (coe_subset.2 ht.task.1)
theorem seats_nodup (b : Bool) : (dealtTo t b).Nodup := Finset.sort_nodup _ _
theorem seats_sub (b : Bool) : (dealtTo t b).toFinset ⊆ t.parties := by
  unfold dealtTo
  rw [Finset.sort_toFinset]
  split_ifs
  · exact Task.holders_subset t
  · exact subset_rfl
theorem seats_length (b : Bool) : (dealtTo t b).length = if b then #t.holders else #t.parties := by
  unfold dealtTo; cases b <;> simp [Finset.length_sort]
theorem exists_honest (ht : Ok t) : ∃ H ⊆ t.parties \ G.corrupt, #H = width t := by
  have h := seat_counts ht
  have := card_sdiff_add_card_inter t.parties G.corrupt
  exact exists_subset_card_eq (by unfold width; omega)

theorem fixers (ht : Ok t) (b : Bool) (i : Party G) (g : ℕ) :
    (toldParties t b i g).toFinset ⊆ (dealtTo t b).toFinset.erase i ∧
    #((dealtTo t b).toFinset.erase i \ (toldParties t b i g).toFinset) = degree t b + 1 := by
  have hN : degree t b + 2 ≤ (dealtTo t b).length := by
    have h := seat_counts ht; simp only [deg] at h
    rw [seats_length]; cases b <;> simp only [degree, deg, if_true, if_false, Bool.false_eq_true] <;> omega
  have hLn := seats_nodup (t := t) b
  have hOn : (openParties t b g).Nodup := (List.nodup_rotate.2 hLn).sublist (List.take_sublist _ _)
  have hOL : ∀ a ∈ openParties t b g, a ∈ dealtTo t b := fun a ha => List.mem_rotate.1 (List.mem_of_mem_take ha)
  have hOc : (openParties t b g).length = (dealtTo t b).length - degree t b - 1 := by
    rw [openParties, List.length_take, List.length_rotate]; omega
  have hcL := List.toFinset_card_of_nodup hLn
  have hcO := List.toFinset_card_of_nodup hOn
  have key (A : Finset (Party G)) (hA : A ⊆ (dealtTo t b).toFinset.erase i) :
      #((dealtTo t b).toFinset.erase i \ A) = #((dealtTo t b).toFinset.erase i) - #A := card_sdiff_of_subset hA
  unfold toldParties; dsimp only
  by_cases hi : i ∈ dealtTo t b
  · rw [if_neg (not_not.2 hi)]
    have hce : #((dealtTo t b).toFinset.erase i) = (dealtTo t b).length - 1 := by
      rw [card_erase_of_mem (List.mem_toFinset.2 hi), hcL]
    by_cases hiO : i ∈ openParties t b g
    · rw [if_pos hiO]
      have hsub : ((openParties t b g).erase i).toFinset ⊆ (dealtTo t b).toFinset.erase i := fun a ha => by
        rw [List.mem_toFinset, hOn.mem_erase_iff] at ha
        exact mem_erase.2 ⟨ha.1, List.mem_toFinset.2 (hOL a ha.2)⟩
      refine ⟨hsub, ?_⟩
      rw [key _ hsub, hce, List.toFinset_card_of_nodup (hOn.erase i), List.length_erase_of_mem hiO, hOc]; omega
    · rw [if_neg hiO]
      have hsub : (openParties t b g).tail.toFinset ⊆ (dealtTo t b).toFinset.erase i := fun a ha => by
        rw [List.mem_toFinset] at ha
        have ha' := List.mem_of_mem_tail ha
        exact mem_erase.2 ⟨fun e => hiO (e ▸ ha'), List.mem_toFinset.2 (hOL a ha')⟩
      refine ⟨hsub, ?_⟩
      rw [key _ hsub, hce, List.toFinset_card_of_nodup (hOn.sublist (List.tail_sublist _)), List.length_tail, hOc]; omega
  · rw [if_pos hi]
    have he : (dealtTo t b).toFinset.erase i = (dealtTo t b).toFinset :=
      erase_eq_of_notMem fun h => hi (List.mem_toFinset.1 h)
    have hsub : (openParties t b g).toFinset ⊆ (dealtTo t b).toFinset.erase i := by
      rw [he]; exact fun a ha => List.mem_toFinset.2 (hOL a (List.mem_toFinset.1 ha))
    refine ⟨hsub, ?_⟩
    rw [key _ hsub, he, hcL, hcO, hOc]; omega

theorem honest_length {l : List (Party G)} (hl : l.Nodup) : (l.filter (· ∉ G.corrupt)).length = #(l.toFinset \ G.corrupt) := by
  rw [← List.toFinset_card_of_nodup (hl.filter _)]; congr 1; ext a; simp
theorem core_facts (ht : Ok t) (b : Bool) : core t b ⊆ (dealtTo t b).toFinset \ G.corrupt ∧ #(core t b) = degree t b + 1 := by
  have hLn := seats_nodup (t := t) b
  refine ⟨fun a ha => ?_, ?_⟩
  · have := List.mem_of_mem_take (List.mem_toFinset.1 ha)
    rw [List.mem_filter] at this
    exact mem_sdiff.2 ⟨List.mem_toFinset.2 this.1, by simpa using this.2⟩
  · rw [core, List.toFinset_card_of_nodup ((hLn.filter _).sublist (List.take_sublist _ _)), List.length_take,
      honest_length hLn]
    have hsd := card_sdiff_add_card_inter (dealtTo t b).toFinset G.corrupt
    have hC : #((dealtTo t b).toFinset ∩ G.corrupt) ≤ t.f :=
      (card_le_card (inter_subset_inter_right (seats_sub b))).trans (seat_counts ht).2.2.2.2.2.2.2
    have h := seat_counts ht; simp only [deg] at h
    rw [List.toFinset_card_of_nodup hLn, seats_length] at hsd
    cases b <;> simp only [degree, deg, if_true, if_false, Bool.false_eq_true] at hsd ⊢ <;> omega
theorem take_filter_take {α : Type} {l : List α} {p : α → Bool} {m n : ℕ} (h : n ≤ ((l.take m).filter p).length) :
    (l.filter p).take n = ((l.take m).filter p).take n := by
  conv_lhs => rw [← List.take_append_drop m l, List.filter_append]
  exact List.take_append_of_le_length h
theorem honest_take (ht : Ok t) {m : ℕ} (hm : m ≤ #t.holders) :
    m - t.f ≤ (((t.holders.sort (· ≤ ·)).take m).filter (· ∉ G.corrupt)).length := by
  have hn : ((t.holders.sort (· ≤ ·)).take m).Nodup := (t.holders.sort_nodup _).sublist (List.take_sublist _ _)
  rw [honest_length hn]
  have hsd := card_sdiff_add_card_inter ((t.holders.sort (· ≤ ·)).take m).toFinset G.corrupt
  have hsub : ((t.holders.sort (· ≤ ·)).take m).toFinset ⊆ t.parties := fun a ha =>
    t.holders_subset ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 ha)))
  have hC := (card_le_card (inter_subset_inter_right hsub)).trans (seat_counts ht).2.2.2.2.2.2.2
  rw [List.toFinset_card_of_nodup hn, List.length_take, Finset.length_sort] at hsd
  omega
theorem core_true (ht : Ok t) : core t true = t.afterCommit.core true ∧ core t true ⊆ t.dealers.toFinset := by
  have h := seat_counts ht
  have hb := honest_take ht (m := 2 * t.f + 1) h.2.2.2.2.2.1
  have e2 := take_filter_take ((show t.f + 1 ≤ 2 * t.f + 1 - t.f by omega).trans hb)
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed ht.packed
  refine ⟨rfl, fun a ha => ?_⟩
  have ha' := List.mem_toFinset.1 ha
  change a ∈ List.take (_ + 1) (List.filter _ (Finset.sort _ _)) at ha'
  exact List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_of_mem_take (e2 ▸ ha')))
end MoulinHelped.Adaptive.Packed
