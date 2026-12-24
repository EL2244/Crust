import MoulinHelped.Proof.Selection.Always
import MoulinHelped.Proof.Selection.Life
import MoulinHelped.Proof.Selection.PickSpec
import MoulinHelped.Proof.Selection.WideJudge
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem prep_narrow {K : Finset (Party G)} {p : Selector G} (hH : p.Held ρ K) (hw : (p.prep ρ).wide = true) :
    (p.prep ρ).suspects = [] := by
  unfold Selector.prep at hw ⊢
  split_ifs at hw ⊢ with h
  · rfl
  · simp only [decide_eq_true_eq] at hw
    exact hH.narrow hw.1

theorem wide_key {L K : Finset (Party G)} {p : Selector G} {z : Search G} {S T : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.minBatch ρ ≤ #(G.members ρ)) (hI : p.Inv ρ L) (hH : p.Held ρ K) (hpick : (p.pick ρ z).2 = some S)
    (hy : y.TrueOn ρ L K S T) (hw : (p.prep ρ).wide = true) {x : Party G → MoulinMajority.Vals} (hx : y.misfit = some x)
    (N0 : List (Party G)) (hN0 : ∃ l, N0 = p.blamed ++ l) :
    (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) N0).2 = none ∨
      p.blamed.length < (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) N0).1.length := by
  obtain ⟨l, rfl⟩ := hN0
  by_cases hl : l = []
  · subst hl
    rw [List.append_nil]
    have hb := roster_bounds hG hne
    obtain ⟨j, U, -, hU, hp1, hS⟩ := pick_spec hpick
    have hPI := pickInv G ρ L p z hI
    have hI1 := hPI.1
    have hPk : Picked ρ (p.pick ρ z).1 S := hPI.2.1 S hpick
    have hnm : (p.pick ρ z).1.blamed = p.blamed := hPI.2.2.1
    obtain ⟨o1, o2, -⟩ := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse
      ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
      (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
      (fun i hi => List.mem_reverse.1 hi)
    have hsusp := prep_narrow hH hw
    have hlc := ((z.least _ _).1 U hU).1
    have hrest2 : ∀ e ∈ among (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))
        (((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅), #e = 2 := fun e he => by
      rw [prep_pairs] at he
      exact (hI.pairs e (mem_among.1 (mem_among.1 he).1).1).1
    obtain ⟨hz1, -, hz3⟩ := z.holds _ U hrest2 hlc
    have hMout : ∀ e ∈ (p.pick ρ z).1.matched, Disjoint e ((p.prep ρ).outOf ρ z) := by
      rw [hp1]; intro e he
      rcases List.mem_append.1 he with he | he
      · exact (mem_among.1 ((apart_sublist _).subset (List.mem_of_mem_take he))).2
      · exact (mem_among.1 (mem_among.1 (hz1 he)).1).2
    have hnout : p.blamed.toFinset ⊆ (p.prep ρ).outOf ρ z := fun i hi => o1 (by
      simp only [List.mem_toFinset, List.mem_append, prep_named] at hi ⊢; exact Or.inl hi)
    have hSw : S = (G.members ρ \ ((p.prep ρ).outOf ρ z ∪ U ∪ ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅)).sort (· ≤ ·) := by
      rw [hS, if_pos hw]
    refine wide_judge hG hLK hKon hL hK hb.2.1 ({ (p.pick ρ z).1 with failed := b }) hPk.1 (fun i hi => (hPk.2.1 i hi).1)
      (fun i hi => (hI.named i hi).1) hI.nodup (fun i hi => hnm ▸ (hPk.2.1 i hi).2) hI1.apart
      (fun e he => ⟨(hI1.pairs e (hI1.matched e he)).1, (hI1.pairs e (hI1.matched e he)).2.2,
        disjoint_of_subset_right hnout (hMout e he)⟩) ?_ (hy.2.2.2 x hx).1 S.length
    intro i hion hiL hiS
    have hi : i ∈ (p.prep ρ).outOf ρ z ∪ U ∪ ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅ := by
      by_contra h; exact hiS (by rw [hSw, Finset.mem_sort]; exact mem_sdiff.2 ⟨hion, h⟩)
    rcases mem_union.1 hi with hi | hi
    · rcases mem_union.1 hi with hi | hi
      · have := o2 hi
        simp only [Selector.marked, hsusp, List.append_nil, List.mem_toFinset, List.mem_append, prep_named,
          prep_queue] at this
        rcases this with h | h
        · exact absurd (hI.named i h).1 hiL
        · exact Or.inl (hH.queue i h)
      · obtain ⟨e, he, hie⟩ := hz3 i hi
        exact Or.inr ⟨e, by rw [hp1]; exact List.mem_append_right _ he, hie⟩
    · obtain ⟨e, he, hie⟩ := mem_ends.1 hi
      exact Or.inr ⟨e, by rw [hp1]; exact List.mem_append_left _ he, hie⟩
  · right
    obtain ⟨l', hl'⟩ := judge_append ρ { (p.pick ρ z).1 with failed := b } S x (S.length + 1) (p.blamed ++ l)
    rw [hl']
    have := List.length_pos_of_ne_nil hl
    simp only [List.length_append]; omega

theorem wideNames : WideNames := by
  intro G ρ L K p z W S y b hG hne hLK hKon hL hK hI hH hD hy
  have hFew : (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).Few ρ :=
    (noteRaisesOn hG ((card_le_card inter_subset_left).trans hL) ((pickInv G ρ L p z hI).1.failed b)
      (pick_few z hH.few) (hD.picked hI) hD.2.1 hy).1
  suffices h3 : (∀ i ∈ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).queue, i ∈ K) ∧
      ((Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).wide = true →
        (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects = []) ∧
      (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).stuck = false from ⟨h3.1, h3.2.1, h3.2.2, hFew⟩
  obtain ⟨hW, -, -⟩ := hD
  obtain ⟨j, U, hst, hU, hp1, -⟩ := pick_spec hW
  have e_named : ({ (p.pick ρ z).1 with failed := b } : Selector G).blamed = p.blamed := by simp only [hp1, prep_named]
  have e_queue : ({ (p.pick ρ z).1 with failed := b } : Selector G).queue = p.queue := by simp only [hp1, prep_queue]
  have e_wide : ({ (p.pick ρ z).1 with failed := b } : Selector G).wide = (p.prep ρ).wide := by simp only [hp1]
  have e_susp : ({ (p.pick ρ z).1 with failed := b } : Selector G).suspects = (p.prep ρ).suspects := by simp only [hp1]
  have e_stuck : ({ (p.pick ρ z).1 with failed := b } : Selector G).stuck = false := by simp only [hp1]; exact hst
  set p1 : Selector G := { (p.pick ρ z).1 with failed := b } with hp1def
  have hQ : ∀ i ∈ p1.queue.filter (· ∉ y.silent) ++ y.silent, i ∈ K := by
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · exact hH.queue i (e_queue ▸ (List.mem_filter.1 h).1)
    · exact (hy.2.2.1.2 i h).2
  have hN1 : p1.wide = true → p1.suspects = [] := fun h => by rw [e_susp]; exact prep_narrow hH (e_wide ▸ h)
  unfold Selector.note
  dsimp only
  split
  · exact ⟨hQ, hN1, e_stuck⟩
  · rename_i v hnv
    cases hw : p1.wide with
    | true =>
      simp only [↓reduceIte]
      split_ifs with hg
      · exact ⟨hQ, fun _ => hN1 hw, e_stuck⟩
      · exfalso
        cases hx : y.misfit with
        | none => rw [hx] at hnv; simp at hnv
        | some x =>
          rw [hx] at hnv hg
          simp only [Option.elim] at hnv hg
          have hk := wide_key b hG hne hLK hKon hL hK hI hH hW hy (e_wide ▸ hw) hx
            (p1.blamed ++ ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl
              (fun l e => if e ∈ l then l else l ++ [e]) p1.disputes).countP (i ∈ ·)).toFinset \ p1.blamed.toFinset).sort (· ≤ ·))
            ⟨_, by rw [e_named]⟩
          rcases hk with hk | hk
          · exact absurd (hnv.symm.trans hk) (by simp)
          · exact hg (lt_of_eq_of_lt (congrArg List.length e_named) hk)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hg
      · exact ⟨hQ, fun h => by simp at h, e_stuck⟩
      · split
        · exact ⟨hQ, fun h => by simp at h, e_stuck⟩
        · exact ⟨hQ, fun _ => rfl, e_stuck⟩
end MoulinHelped
