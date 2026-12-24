import MoulinHelped.Proof.Selection.SkewKey
import MoulinHelped.Proof.Selection.Wide
noncomputable section
namespace MoulinHelped.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem pick_len {L : Finset (Party G)} {p : Selector G} {z : Search G} {S : List (Party G)} (hI : p.Inv ρ L)
    (hpick : (p.pick ρ z).2 = some S) (hw : (p.prep ρ).wide = false) (ht : G.minBatch ρ ≤ #(G.members ρ)) : S.length = G.minBatch ρ := by
  obtain ⟨j, U, -, hU, -, hS⟩ := pick_spec hpick
  rw [hS, if_neg (by simp [hw]), List.length_take, Finset.length_sort]
  have hl := ((z.least _ _).1 U hU).2
  set A := apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))
  have h2 := ends_card (A.take j) (fun e he => by
    have := (mem_among.1 ((apart_sublist _).subset (List.mem_of_mem_take he))).1
    rw [prep_pairs] at this
    exact (hI.pairs e this).1)
  have hj : (A.take j).length ≤ j := List.length_take_le _ _
  set X := (p.prep ρ).outOf ρ z ∪ U ∪ (A.take j).foldr (· ∪ ·) ∅
  have h3 : #X ≤ #((p.prep ρ).outOf ρ z) + #U + #((A.take j).foldr (· ∪ ·) ∅) :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h4 := card_sdiff_add_card_inter (G.members ρ) X
  have h5 := card_le_card (inter_subset_right : G.members ρ ∩ X ⊆ X)
  unfold places at hl
  omega

theorem post_key {L K : Finset (Party G)} {p : Selector G} {z : Search G} {S T : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.minBatch ρ ≤ #(G.members ρ)) (hI : p.Inv ρ L) (hH : p.Held ρ K) (hpick : (p.pick ρ z).2 = some S)
    (hy : y.TrueOn ρ L K S T) (hw : (p.prep ρ).wide = true ∨ G.f ρ ≤ 2 * p.blamed.length) {x : Party G → MoulinMajority.Vals}
    (hx : y.misfit = some x) (N0 : List (Party G)) (hN0 : ∃ l, N0 = p.blamed ++ l) :
    (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) N0).2 = none ∨
      p.blamed.length < (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) N0).1.length := by
  by_cases hwide : (p.prep ρ).wide = true
  · exact wide_key b hG hne hLK hKon hL hK hI hH hpick hy hwide hx N0 hN0
  have hf : G.f ρ ≤ 2 * p.blamed.length := hw.resolve_left hwide
  obtain ⟨l, rfl⟩ := hN0
  by_cases hl : l = []
  · subst hl
    rw [List.append_nil]
    have hb := roster_bounds hG hne
    obtain ⟨j, U, -, hU, hp1, -⟩ := pick_spec hpick
    have hPI := pickInv G ρ L p z hI
    have hI1 := hPI.1
    have hPk : Picked ρ (p.pick ρ z).1 S := hPI.2.1 S hpick
    have hnm : (p.pick ρ z).1.blamed = p.blamed := hPI.2.2.1
    obtain ⟨o1, -, -⟩ := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse
      ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
      (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
      (fun i hi => List.mem_reverse.1 hi)
    have hlc := ((z.least _ _).1 U hU).1
    have hrest2 : ∀ e ∈ among (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))
        (((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅), #e = 2 := fun e he => by
      rw [prep_pairs] at he
      exact (hI.pairs e (mem_among.1 (mem_among.1 he).1).1).1
    obtain ⟨hz1, -, -⟩ := z.holds _ U hrest2 hlc
    have hMout : ∀ e ∈ (p.pick ρ z).1.matched, Disjoint e ((p.prep ρ).outOf ρ z) := by
      rw [hp1]; intro e he
      rcases List.mem_append.1 he with he | he
      · exact (mem_among.1 ((apart_sublist _).subset (List.mem_of_mem_take he))).2
      · exact (mem_among.1 (mem_among.1 (hz1 he)).1).2
    have hnout : p.blamed.toFinset ⊆ (p.prep ρ).outOf ρ z := fun i hi => o1 (by
      simp only [List.mem_toFinset, List.mem_append, prep_named] at hi ⊢; exact Or.inl hi)
    refine narrow_key2 hG hL hb.2.1 ({ (p.pick ρ z).1 with failed := b }) hPk.1 (fun i hi => (hPk.2.1 i hi).1)
      (pick_len hI hpick (by simpa using hwide) hb.2.2.1) (fun i hi => (hI.named i hi).1) hI.nodup
      (fun i hi => hnm ▸ (hPk.2.1 i hi).2) hf hI1.apart
      (fun e he => ⟨(hI1.pairs e (hI1.matched e he)).1, (hI1.pairs e (hI1.matched e he)).2.2,
        disjoint_of_subset_right hnout (hMout e he)⟩) (hy.2.2.2 x hx).1 S.length
  · right
    obtain ⟨l', hl'⟩ := judge_append ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) (p.blamed ++ l)
    rw [hl']
    have := List.length_pos_of_ne_nil hl
    simp only [List.length_append]; omega
end MoulinHelped.Bound
