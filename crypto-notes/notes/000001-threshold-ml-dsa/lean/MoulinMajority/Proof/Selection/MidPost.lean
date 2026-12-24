import MoulinMajority.Proof.Selection.MidKey
import MoulinMajority.Proof.Selection.MidPick
import MoulinMajority.Proof.Selection.SmallStep
import MoulinMajority.Proof.Selection.Wide
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem note_when_names (p1 : Selector G) (S : List (Party G)) (y : Finding G)
    (hname : ∀ v, (noteJ ρ p1 S y).2 = some v → p1.blamed.length < (noteJ ρ p1 S y).1.length) :
    (Selector.note ρ p1 S y).queue = p1.queue.filter (· ∉ y.silent) ++ y.silent ∧
    (Selector.note ρ p1 S y).suspects = p1.suspects ∧ (Selector.note ρ p1 S y).wide = p1.wide := by
  unfold Selector.note
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · rename_i v hnv
    have hg := hname v hnv
    simp only [noteJ, noteNamed] at hg
    simp only [hg, ↓reduceIte]
    exact ⟨trivial, trivial, trivial⟩

theorem pairs_nil (z : Search G) : z.pairs ∅ [] = [] :=
  List.eq_nil_of_subset_nil (z.holds [] ∅ (by simp) ⟨fun e he => by simp at he, fun W _ => by simp⟩).1

theorem note_post {L K : Finset (Party G)} {p : Selector G} {z : Search G} {W S : List (Party G)} {y : Finding G} (b : Bool)
    (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.threshold ρ ≤ #(G.members ρ)) (hI : p.Inv ρ L) (hH : p.Held ρ K) (hs0 : p.suspects = [])
    (hnw : p.wide = false → G.f ρ ≤ 2 * p.blamed.length)
    (hfit : #p.marked + 2 * (apart (among p.disputes p.marked)).length ≤ #(G.members ρ) - G.threshold ρ)
    (hD : FailOn ρ z p W S) (hy : y.TrueOn ρ L K W S) :
    (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).suspects = [] ∧
    ((Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).wide = false →
      G.f ρ ≤ 2 * (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).blamed.length) ∧
    p.count ≤ (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count ∧
    (y.Nonempty → p.count < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).count) := by
  have hb := roster_bounds hG hne
  have hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count) := fun h => h.1 hs0
  have hprep := prep_eq (ρ := ρ) hnt
  have hpk := pick_flat (ρ := ρ) z hLK hK hI hH hnt hfit
  set A := apart (among p.disputes p.marked) with hA
  set X := p.marked ∪ A.foldr (· ∪ ·) ∅ with hX
  have hSsub : S.Sublist ((G.members ρ \ X).sort (· ≤ ·)) := by
    have h := hD.2.2; rw [hpk] at h; exact h.sublist
  have hSnd : S.Nodup := (Finset.sort_nodup _ _).sublist hSsub
  have hSmem : ∀ i ∈ S, i ∈ G.members ρ ∧ i ∉ p.marked ∧ i ∉ A.foldr (· ∪ ·) ∅ := by
    intro i hi
    have := (Finset.mem_sort _).1 (hSsub.subset hi)
    simp only [hX, mem_sdiff, mem_union, not_or] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hWS : ∀ i ∈ W, i ∈ S := fun i hi => hD.2.1.subset hi
  have hWnd : W.Nodup := hSnd.sublist hD.2.1.sublist
  have hSlen : (narrowed ρ p).wide = false → W.length = G.threshold ρ := by
    intro hnw'
    have hS := hD.1
    rw [hpk, hnw'] at hS
    simp only [Bool.false_eq_true, ↓reduceIte] at hS
    rw [← (Option.some.inj hS), List.length_take, Finset.length_sort]
    have h1 : #X ≤ #p.marked + #(A.foldr (· ∪ ·) ∅) := card_union_le _ _
    have h2 := ends_card A (fun e he => (hI.pairs e (mem_among.1 ((apart_sublist _).subset he)).1).1)
    have h3 := card_sdiff_add_card_inter (G.members ρ) X
    have h4 := card_le_card (inter_subset_right : G.members ρ ∩ X ⊆ X)
    omega
  have hMA : ∀ e ∈ A, ¬ Disjoint e L ∧ Disjoint e p.blamed.toFinset ∧ ∀ i ∈ e, i ∉ S := by
    intro e he
    obtain ⟨he, hd⟩ := mem_among.1 ((apart_sublist _).subset he)
    refine ⟨(hI.pairs e he).2.2, disjoint_of_subset_right (fun i hi => mem_marked.2 (Or.inl (List.mem_toFinset.1 hi))) hd,
      fun i hie hiS => (hSmem i hiS).2.2 (mem_ends.2 ⟨e, ‹_›, hie⟩)⟩
  have hkey : ∀ x, y.misfit = some x → (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } W x (W.length + 1)
      (noteNamed ρ { (p.pick ρ z).1 with failed := b } y)).2 = none ∨ p.blamed.length <
      (blameByDecoding ρ { (p.pick ρ z).1 with failed := b } W x (W.length + 1) (noteNamed ρ { (p.pick ρ z).1 with failed := b } y)).1.length := by
    intro x hx
    set new := ((y.blamed ++ ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < (y.disputes.foldl
      (fun l e => if e ∈ l then l else l ++ [e])
      ({ (p.pick ρ z).1 with failed := b } : Selector G).disputes).countP (i ∈ ·)).toFinset \
      ({ (p.pick ρ z).1 with failed := b } : Selector G).blamed.toFinset).sort (· ≤ ·) with hnew
    have hnn : noteNamed ρ { (p.pick ρ z).1 with failed := b } y =
        ({ (p.pick ρ z).1 with failed := b } : Selector G).blamed ++ new := rfl
    have hpn : ({ (p.pick ρ z).1 with failed := b } : Selector G).blamed = p.blamed := by
      rw [pick_flat z hLK hK hI hH hnt hfit]; rfl
    by_cases hwide : (p.prep ρ).wide = true
    · exact wide_key b hG hne hLK hKon hL hK hI hH hD.1 hy hwide hx _ ⟨new, by rw [hnn, hpn]⟩
    · by_cases hnew0 : new = []
      · have hnn0 : noteNamed ρ { (p.pick ρ z).1 with failed := b } y = p.blamed := by
          rw [hnn, hnew0, List.append_nil, hpn]
        rw [hnn0]
        have hnw' : (narrowed ρ p).wide = false := by rw [← hprep]; simpa using hwide
        have h2n : G.f ρ ≤ 2 * p.blamed.length := by
          by_cases hpw : p.wide = true
          · simp [narrowed, hpw] at hnw'; omega
          · exact hnw (by simpa using hpw)
        have hmatched : ({ (p.pick ρ z).1 with failed := b } : Selector G).matched = A := by
          rw [hpk]; simp [pairs_nil]
        have hM : ({ (p.pick ρ z).1 with failed := b } : Selector G).matched.Pairwise Disjoint := by
          rw [hmatched]; exact apart_pairwise _
        exact narrow_key hG hL hb.2.1 _ hWnd (fun i hi => (hSmem i (hWS i hi)).1) (hSlen hnw')
          (fun i hi => (hI.named i hi).1) hI.nodup (fun i hi hin => (hSmem i (hWS i hi)).2.1 (mem_marked.2 (Or.inl hin))) h2n hM
          (by rw [hmatched]; exact fun e he => ⟨(hMA e he).1, (hMA e he).2.1, fun i hie hiW => (hMA e he).2.2 i hie (hWS i hiW)⟩)
          (hy.2.2.2 x hx).1 _
      · right
        obtain ⟨l', hl'⟩ := judge_append ρ { (p.pick ρ z).1 with failed := b } W x (W.length + 1)
          (noteNamed ρ { (p.pick ρ z).1 with failed := b } y)
        rw [hl', hnn, hpn]
        have := List.length_pos_of_ne_nil hnew0
        simp only [List.length_append]; omega
  have hkey' := hkey
  rw [hpk] at hkey' ⊢; dsimp only at hkey' ⊢
  set p1 : Selector G := { ({ narrowed ρ p with matched := A ++ z.pairs ∅ [], allowed := (G.members ρ \ X).sort (· ≤ ·) } :
    Selector G) with failed := b } with hp1
  have hname : ∀ v, (noteJ ρ p1 W y).2 = some v → p1.blamed.length < (noteJ ρ p1 W y).1.length := by
    intro v hv
    obtain ⟨x, k, hx, -, -⟩ := noteJ_value p1 W y hv
    have hJ : noteJ ρ p1 W y = blameByDecoding ρ p1 W x (W.length + 1) (noteNamed ρ p1 y) := by simp [noteJ, hx]
    rcases hkey' x hx with h | h
    · rw [← hJ] at h; rw [h] at hv; simp at hv
    · rw [← hJ] at h; exact h
  obtain ⟨hQ, hXs, hW⟩ := note_when_names p1 W y hname
  obtain ⟨l, hl, hlS, hlnames, hl0⟩ := noteJ_named (ρ := ρ) p1 W S y hWS (fun i hi => (hy.1 i hi).1) hH.few
    fun e he => (hy.2.1 e he).2.1
  have hN : (Selector.note ρ p1 W y).blamed = p.blamed ++ l := by rw [(note_fields ρ p1 W y).1]; exact hl
  obtain ⟨r, hr, hry⟩ := foldl_addNew_append y.disputes p1.disputes
  have hP : (Selector.note ρ p1 W y).disputes = p.disputes ++ r := by rw [(note_fields ρ p1 W y).2.1]; exact hr
  have hSm : Disjoint S.toFinset p.marked := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.1
  have hSA : Disjoint S.toFinset (A.foldr (· ∪ ·) ∅) := by
    rw [disjoint_left]; intro i hi; exact (hSmem i (List.mem_toFinset.1 hi)).2.2
  have hSP : ∀ e ∈ p.disputes, ¬ e ⊆ S.toFinset := by
    intro e he hsub
    by_cases hd : Disjoint e p.marked
    · obtain ⟨d, hd', hed⟩ := apart_meets (mem_among.2 ⟨he, hd⟩) (card_pos.1 (by rw [(hI.pairs e he).1]; omega))
      obtain ⟨i, hie, hid⟩ := not_disjoint_iff.1 hed
      exact disjoint_left.1 hSA (hsub hie) (mem_ends.2 ⟨d, hd', hid⟩)
    · obtain ⟨i, hie, him⟩ := not_disjoint_iff.1 hd
      exact disjoint_left.1 hSm (hsub hie) him
  have hQ' : (Selector.note ρ p1 W y).queue = p.queue ++ y.silent := by
    rw [hQ]; congr 1
    exact List.filter_eq_self.2 fun i hi => by
      have : i ∉ y.silent := fun hs' => (hSmem i (hy.2.2.1.2 i hs').1).2.1 (mem_marked.2 (Or.inr (Or.inl hi)))
      simpa using this
  have hXs' : (Selector.note ρ p1 W y).suspects = p.suspects ++ [] := by rw [hXs, List.append_nil]; rfl
  have hcount := count_after (S := S.toFinset) hN hQ' hXs' hP
    (fun i hi => by
      simp only [List.append_nil, List.mem_append] at hi
      rcases hi with h | h
      · exact List.mem_toFinset.2 (hlS i h)
      · exact List.mem_toFinset.2 (hy.2.2.1.2 i h).1)
    (fun e he => (hy.2.1 e (hry e he)).2.1) hSm hSA
  refine ⟨by rw [hXs]; exact hs0, fun hw' => ?_, hcount.1, fun hsome => hcount.2 ?_⟩
  · rw [hN, List.length_append]
    have hw1 : (narrowed ρ p).wide = false := by rw [← hW]; exact hw'
    by_cases hpw : p.wide = true
    · simp [narrowed, hpw] at hw1; omega
    · have := hnw (by simpa using hpw); omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨hnil, hdis⟩ := hcon
    simp only [List.append_nil, List.append_eq_nil_iff] at hnil
    obtain ⟨rfl, hsil⟩ := hnil
    have hJ1 : (noteJ ρ p1 W y).1 = p.blamed := by rw [hl, List.append_nil]; rfl
    have hSf : W.filter (· ∉ p.blamed) = W := List.filter_eq_self.2 fun i hi => by
      have := (hSmem i (hWS i hi)).2.1; simp only [mem_marked, not_or] at this; simpa using this.1
    rcases hsome with hn | hp | hsl | hm
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hn
      have := hlnames i hi (fun h' => (hSmem i (hy.1 i hi).1).2.1 (mem_marked.2 (Or.inl h')))
      simp at this
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hp
      have heP : e ∈ (Selector.note ρ p1 W y).disputes := by
        rw [(note_fields ρ p1 W y).2.1]; exact ((foldl_addNew y.disputes p1.disputes).2 e).2 (Or.inr he)
      rw [hP] at heP
      rcases List.mem_append.1 heP with h | h
      · exact hSP e h (hy.2.1 e he).2.1
      · exact hdis e h (disjoint_of_subset_left (hy.2.1 e he).2.1 hSm)
    · exact hsl hsil
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
      have hmis := (hy.2.2.2 x hx).2
      cases hv : (noteJ ρ p1 W y).2 with
      | none =>
        have hnn := hl0 rfl
        have := noteJ_none p1 W y hx hv (by rw [hJ1, hnn]; rfl)
        rw [hnn, show W.filter (· ∉ p1.blamed) = W from hSf, hmis] at this; simp at this
      | some v =>
        have := hname v hv
        rw [hJ1] at this
        exact lt_irrefl _ this
end MoulinMajority.Bound
