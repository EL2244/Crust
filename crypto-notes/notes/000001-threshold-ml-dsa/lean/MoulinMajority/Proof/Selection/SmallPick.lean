import MoulinMajority.Proof.Selection.WideJudge
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup} {ρ : ℕ}

def Selector.count (p : Selector G) : ℕ := #p.marked + (apart (among p.disputes p.marked)).length

theorem mem_marked {p : Selector G} {i : Party G} : i ∈ p.marked ↔ i ∈ p.blamed ∨ i ∈ p.queue ∨ i ∈ p.suspects := by
  simp [Selector.marked]

theorem pairs_le {M : Finset (Party G)} (A : List (Finset (Party G))) (hA : A.Pairwise Disjoint) (h : ∀ e ∈ A, ¬ Disjoint e M) :
    A.length ≤ #M :=
  (liars_in_pairs A hA h).trans (card_le_card inter_subset_left)

theorem count_le_bound {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hI : p.Inv ρ L) (hq : ∀ i ∈ p.queue, i ∈ K)
    (hs : ∀ i ∈ p.suspects, i ∈ L) : p.count ≤ #K := by
  have hmK : p.marked ⊆ K := fun i hi => by
    rcases mem_marked.1 hi with h | h | h
    · exact hLK (hI.named i h).1
    · exact hq i h
    · exact hLK (hs i h)
  have hA := pairs_le (M := L \ p.marked) (apart (among p.disputes p.marked)) (apart_pairwise _) fun e he => by
    obtain ⟨he, hd⟩ := mem_among.1 ((apart_sublist _).subset he)
    obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 (hI.pairs e he).2.2
    exact not_disjoint_iff.2 ⟨i, hie, mem_sdiff.2 ⟨hiL, disjoint_left.1 hd hie⟩⟩
  have h1 := card_sdiff_add_card L p.marked
  have h2 := card_le_card (union_subset hLK hmK)
  unfold Selector.count; omega

theorem prep_small {p : Selector G} (hw : p.wide = false)
    (hc : (p.count : ℤ) ≤ min (G.f ρ : ℤ) (places G ρ) / 2) : p.prep ρ = p := by
  unfold Selector.prep
  rw [if_neg (by unfold Selector.count at hc; omega)]
  cases p; simp_all

theorem among_ends_apart {l : List (Finset (Party G))} (hl : ∀ e ∈ l, e.Nonempty) :
    among l ((apart l).foldr (· ∪ ·) ∅) = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨he, hd⟩ := mem_among.1 he
  obtain ⟨d, hd', hed⟩ := apart_meets he (hl e he)
  obtain ⟨i, hie, hid⟩ := not_disjoint_iff.1 hed
  exact disjoint_left.1 hd hie (mem_ends.2 ⟨d, hd', hid⟩)

theorem cover_nil (z : Search G) {n : ℤ} (hn : 0 ≤ n) : z.cover [] n = some ∅ := by
  have hs := search_isSome z (l := []) (U := ∅) (fun e he => by simp at he) (by simpa using hn)
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.1 hs
  have hl := ((z.least [] n).1 U hU).1
  have : #U ≤ #(∅ : Finset (Party G)) := hl.2 ∅ (fun e he => by simp at he)
  have hU0 : U = ∅ := card_eq_zero.1 (by simpa using this)
  rw [hU, hU0]

theorem pick_small {L K : Finset (Party G)} {p : Selector G} (z : Search G) (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) (hw : p.wide = false) (hc : 2 * p.count ≤ min (G.f ρ) (#(G.members ρ) - G.threshold ρ)) :
    p.pick ρ z = ({ p with
        matched := apart (among p.disputes p.marked) ++ z.pairs ∅ [],
        allowed := (G.members ρ \ (p.marked ∪ (apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)).sort (· ≤ ·) },
      some (((G.members ρ \ (p.marked ∪ (apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)).sort (· ≤ ·)).take (G.threshold ρ))) := by
  have hc' : (p.count : ℤ) ≤ min (G.f ρ : ℤ) (places G ρ) / 2 := by unfold places; omega
  have hprep := prep_small hw hc'
  obtain ⟨o1, o2, o3⟩ := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
    (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
    (fun i hi => List.mem_reverse.1 hi)
  have hout : (p.prep ρ).outOf ρ z = p.marked := by
    apply Subset.antisymm
    · have h := o2; rw [hprep] at h ⊢; exact h
    · intro i hi
      rcases mem_marked.1 hi with h | h | h
      · exact o1 (by rw [hprep]; simp [h])
      · exact o3 i (List.mem_reverse.2 (by rw [hprep]; exact h))
      · exact o1 (by rw [hprep]; simp [h])
  rw [pick_split]; dsimp only
  rw [hout, hprep]
  set A := apart (among p.disputes p.marked) with hA
  have hAl : A.length = (apart (among p.disputes p.marked)).length := rfl
  have hrest : among (among p.disputes p.marked) (A.foldr (· ∪ ·) ∅) = [] :=
    among_ends_apart fun e he => card_pos.1 (by rw [(hI.pairs e (mem_among.1 he).1).1]; omega)
  have hends := ends_card A fun e he => (hI.pairs e (mem_among.1 ((apart_sublist _).subset he)).1).1
  have hcand : p.cand ρ z p.marked A.length = some (A ++ z.pairs ∅ [], (G.members ρ \ (p.marked ∪ ∅ ∪ A.foldr (· ∪ ·) ∅)).sort (· ≤ ·)) := by
    unfold Selector.cand; dsimp only
    rw [← hA, List.take_length, hrest, cover_nil z (by unfold places Selector.count at *; omega)]
    rfl
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons, hcand]
  simp [Option.filter, hH.stuck, hw]
end MoulinMajority
