import MoulinMajority.Proof.Selection.SkewPlan
import MoulinMajority.Proof.Selection.Text
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem findSome_top {β : Type} (f : ℕ → Option β) : ∀ (N : ℕ) (y : β), (List.range (N + 1)).reverse.findSome? f = some y →
    ∃ j ≤ N, f j = some y ∧ ∀ j', j < j' → j' ≤ N → f j' = none := by
  intro N
  induction N with
  | zero => intro y h; simp at h; exact ⟨0, le_rfl, h, fun j' h1 h2 => by omega⟩
  | succ N ih =>
    intro y h
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons] at h
    cases hN : f (N + 1) with
    | some y' =>
      rw [hN] at h; obtain rfl := Option.some.inj h
      exact ⟨N + 1, le_rfl, hN, fun j' h1 h2 => by omega⟩
    | none =>
      rw [hN] at h
      obtain ⟨j, hj, hfj, hmax⟩ := ih y h
      refine ⟨j, by omega, hfj, fun j' h1 h2 => ?_⟩
      by_cases hj' : j' = N + 1
      · rw [hj']; exact hN
      · exact hmax j' h1 (by omega)

theorem pick_reg {L K : Finset (Party G)} {p : Selector G} (z : Search G) (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) (hs0 : p.suspects = []) {W S : List (Party G)} (hS : (p.pick ρ z).2 = some W)
    (hA : S.Sublist (p.pick ρ z).1.allowed) :
    ∃ j U, j ≤ (apart (among p.disputes p.marked)).length ∧
      z.cover (among (among p.disputes p.marked) (ends ((apart (among p.disputes p.marked)).take j)))
        (places G ρ - #p.marked - 2 * j) = some U ∧
      (∀ i ∈ S, i ∈ G.members ρ ∧ i ∉ p.marked ∧ i ∉ U ∧ i ∉ ends ((apart (among p.disputes p.marked)).take j)) ∧ S.Nodup ∧
      ∀ j', j < j' → j' ≤ (apart (among p.disputes p.marked)).length →
        z.cover (among (among p.disputes p.marked) (ends ((apart (among p.disputes p.marked)).take j')))
          (places G ρ - #p.marked - 2 * j') = none := by
  have hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count) := fun h => h.1 hs0
  have hprep := prep_eq (ρ := ρ) hnt
  obtain ⟨o1, o2, o3⟩ := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
    (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
    (fun i hi => List.mem_reverse.1 hi)
  have hout : (p.prep ρ).outOf ρ z = p.marked := by
    apply Subset.antisymm
    · have h := o2; rw [hprep] at h ⊢; exact h
    · intro i hi
      rcases mem_marked.1 hi with h | h | h
      · exact o1 (by rw [hprep]; simp [narrowed, h])
      · exact o3 i (List.mem_reverse.2 (by rw [hprep]; exact h))
      · exact o1 (by rw [hprep]; simp [narrowed, h])
  have hS2 := hS
  have hA2 := hA
  rw [pick_split] at hS2 hA2; dsimp only at hS2 hA2
  rw [hout, hprep] at hS2 hA2
  set A := apart (among p.disputes p.marked) with hA
  have hpairs : (narrowed ρ p).disputes = p.disputes := rfl
  generalize hy : (List.range ((apart (among (narrowed ρ p).disputes p.marked)).length + 1)).reverse.findSome?
    ((narrowed ρ p).cand ρ z p.marked) = y at hS2 hA2
  cases y with
  | none => simp at hS2
  | some y0 =>
    have hst : (narrowed ρ p).stuck = false := hH.stuck
    simp only [Option.filter, hst, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, Option.elim] at hS2 hA2
    obtain ⟨j, hj, hc, hmax⟩ := findSome_top _ _ _ hy
    simp only [Selector.cand, hpairs] at hc
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hc
    have hsub : S.Sublist ((G.members ρ \ (p.marked ∪ U ∪ ends (A.take j))).sort (· ≤ ·)) := hA2
    refine ⟨j, U, hj, hU, fun i hi => ?_, (Finset.sort_nodup _ _).sublist hsub, fun j' h1 h2 => ?_⟩
    · have := (Finset.mem_sort _).1 (hsub.subset hi)
      simp only [mem_sdiff, mem_union, not_or] at this
      exact ⟨this.1, this.2.1.1, this.2.1.2, this.2.2⟩
    · have := hmax j' h1 h2
      simp only [Selector.cand, hpairs] at this
      exact Option.map_eq_none_iff.1 this

theorem ends_append (a b : List (Finset (Party G))) : ends (a ++ b) = ends a ∪ ends b := by
  ext i; simp only [mem_union, mem_ends, List.mem_append]
  constructor
  · rintro ⟨e, he | he, hie⟩
    · exact Or.inl ⟨e, he, hie⟩
    · exact Or.inr ⟨e, he, hie⟩
  · rintro (⟨e, he, hie⟩ | ⟨e, he, hie⟩)
    · exact ⟨e, Or.inl he, hie⟩
    · exact ⟨e, Or.inr he, hie⟩

theorem post_reach {L K : Finset (Party G)} {p : Selector G} (z : Search G) (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) (hs0 : p.suspects = []) (hmK : p.marked ⊆ K)
    (hDl : #(G.members ρ) - G.threshold ρ - #K ≤ (apart (among p.disputes p.marked)).length) {W S : List (Party G)}
    (hS : (p.pick ρ z).2 = some W) (hA : S.Sublist (p.pick ρ z).1.allowed) :
    ∃ X : Finset (Party G), (∀ i ∈ S, i ∉ X) ∧
      ends ((apart (among p.disputes p.marked)).take (#(G.members ρ) - G.threshold ρ - #K)) ⊆ X ∧ p.marked ⊆ X ∧
      #(X \ ends ((apart (among p.disputes p.marked)).take (#(G.members ρ) - G.threshold ρ - #K))) ≤ 2 * #K - (#(G.members ρ) - G.threshold ρ) ∧
      ∀ e ∈ p.disputes, ¬ Disjoint e X := by
  obtain ⟨j, U, hj, hU, hSX, -, hmax⟩ := pick_reg z hLK hK hI hH hs0 hS hA
  set A := apart (among p.disputes p.marked) with hA
  set s := #(G.members ρ) - G.threshold ρ - #K with hs
  have hA2 : ∀ e ∈ A, #e = 2 ∧ ¬ Disjoint e L ∧ Disjoint e p.marked := fun e he => by
    obtain ⟨he, hd⟩ := mem_among.1 ((apart_sublist _).subset he)
    exact ⟨(hI.pairs e he).1, (hI.pairs e he).2.2, hd⟩
  have hjs : s ≤ j := by
    by_contra hlt; push Not at hlt
    have hnone := hmax s hlt hDl
    set Us := (L \ p.marked) \ ends (A.take s)
    have hcov : IsCover (among (among p.disputes p.marked) (ends (A.take s))).toFinset Us := by
      rw [covers_iff]; intro e he
      obtain ⟨he1, hd1⟩ := mem_among.1 he
      obtain ⟨he2, hd2⟩ := mem_among.1 he1
      obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 (hI.pairs e he2).2.2
      exact ⟨i, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hiL, disjoint_left.1 hd2 hie⟩, disjoint_left.1 hd1 hie⟩, hie⟩
    have hD := liars_in_pairs (L := L \ p.marked) (A.take s) ((apart_pairwise _).sublist (List.take_sublist _ _))
      fun e he => by
        obtain ⟨h2, hL', hdm⟩ := hA2 e ((List.take_sublist _ _).subset he)
        obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 hL'
        exact not_disjoint_iff.2 ⟨i, hie, mem_sdiff.2 ⟨hiL, disjoint_left.1 hdm hie⟩⟩
    have hlen : (A.take s).length = s := by rw [List.length_take]; omega
    have h1 := card_sdiff_add_card_inter (L \ p.marked) (ends (A.take s))
    have h2 := card_sdiff_add_card L p.marked
    have h3 := card_le_card (union_subset hLK hmK)
    have hUs : #Us + #((L \ p.marked) ∩ ends (A.take s)) = #(L \ p.marked) := h1
    have hsome := search_isSome z hcov (n := places G ρ - #p.marked - 2 * s) (by
      have : (A.take s).length ≤ #((L \ p.marked) ∩ ends (A.take s)) := hD
      unfold places; omega)
    rw [hnone] at hsome; simp at hsome
  have htt : (A.take j).take s = A.take s := by rw [List.take_take, min_eq_left hjs]
  have hsplit : A.take j = A.take s ++ (A.take j).drop s := by rw [← htt]; exact (List.take_append_drop s (A.take j)).symm
  refine ⟨p.marked ∪ U ∪ ends (A.take j), fun i hi => ?_, ?_, fun i hi => ?_, ?_, fun e he => ?_⟩
  · obtain ⟨-, h1, h2, h3⟩ := hSX i hi
    simp [h1, h2, h3]
  · intro i hi; apply mem_union_right
    obtain ⟨e, he, hie⟩ := mem_ends.1 hi
    exact mem_ends.2 ⟨e, by rw [hsplit]; exact List.mem_append_left _ he, hie⟩
  · exact mem_union_left _ (mem_union_left _ hi)
  · have hsub : (p.marked ∪ U ∪ ends (A.take j)) \ ends (A.take s) ⊆ p.marked ∪ U ∪ ends ((A.take j).drop s) := by
      intro i hi
      obtain ⟨hi, hin⟩ := mem_sdiff.1 hi
      rw [hsplit, ends_append] at hi
      simp only [mem_union] at hi ⊢; tauto
    have hc1 := card_le_card hsub
    have hc2 := card_union_le (p.marked ∪ U) (ends ((A.take j).drop s))
    have hc3 := card_union_le p.marked U
    have hc4 : #(ends ((A.take j).drop s)) ≤ 2 * ((A.take j).drop s).length := ends_card ((A.take j).drop s) fun e he =>
      (hA2 e ((List.take_sublist _ _).subset ((List.drop_sublist _ _).subset he))).1
    have hc5 : ((A.take j).drop s).length = j - s := by rw [List.length_drop, List.length_take]; omega
    have hU2 : (#U : ℤ) ≤ places G ρ - #p.marked - 2 * j := ((z.least _ _).1 U hU).2
    unfold places at hU2
    omega
  · by_cases hm : Disjoint e p.marked
    · by_cases he2 : Disjoint e (ends (A.take j))
      · have hlc := ((z.least _ _).1 U hU).1.1
        rw [covers_iff] at hlc
        obtain ⟨i, hiU, hie⟩ := hlc e (mem_among.2 ⟨mem_among.2 ⟨he, hm⟩, he2⟩)
        exact not_disjoint_iff.2 ⟨i, hie, by simp [hiU]⟩
      · obtain ⟨i, hie, hi⟩ := not_disjoint_iff.1 he2
        exact not_disjoint_iff.2 ⟨i, hie, by simp [hi]⟩
    · obtain ⟨i, hie, hi⟩ := not_disjoint_iff.1 hm
      exact not_disjoint_iff.2 ⟨i, hie, by simp [hi]⟩
end MoulinMajority.Bound
