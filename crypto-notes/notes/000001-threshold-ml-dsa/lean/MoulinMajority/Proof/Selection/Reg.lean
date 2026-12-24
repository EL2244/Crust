import MoulinMajority.Proof.Selection.RegLedger
import MoulinMajority.Proof.Selection.RegNote
import MoulinMajority.Proof.Selection.RegPick
import MoulinMajority.Proof.Selection.SkewSteps
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset

theorem among_split {G : Setup} (P Nw : List (Finset (Party G))) (M D : Finset (Party G)) :
    among (P ++ Nw) (M ∪ D) = (among P M).filter (fun e => decide (Disjoint e D)) ++ among Nw (M ∪ D) := by
  rw [among, List.filter_append, ← among, ← among_among]; rfl

theorem regStep : RegStep := by
  intro G ρ L K p z W S y b r hG hne hLK hKon hL hK hsk hI hH hs0 hacc hD hy
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  have hKe : #K ≤ #(G.members ρ) - G.threshold ρ := by omega
  have hmK : p.marked ⊆ K := fun i hi => by
    rcases mem_marked.1 hi with h | h | h
    · exact hLK (hI.named i h).1
    · exact hH.queue i h
    · simp [hs0] at h
  obtain ⟨f1, f2, f3, f4⟩ := pick_fields (ρ := ρ) p z
  obtain ⟨g1, g2, g3, g4⟩ := pickInv G ρ L p z hI
  have hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count) := fun h => h.1 hs0
  have hprep := prep_eq (ρ := ρ) hnt
  have hpk : RegAcc ρ K r (p.pick ρ z).1 :=
    regAcc_congr (p := p) g3.symm (by rw [f1, hprep]; rfl) (by rw [f4, hprep]; rfl) g4.symm hacc
  obtain ⟨l, r', hN, hQ, hX, hP, hlS, hry, hnames, hypairs⟩ := note_clean b hG hne hLK hKon hL hK hI hH hs0 hD hy
  set p' := clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y) with hp'
  have hI' : p'.Inv ρ L := by
    have h0 := noteInvOn hG hLon (g1.failed b) (hD.picked hI) hD.2.1 hy
    exact ⟨h0.named, h0.nodup, h0.pairs, h0.pairsNodup, h0.matched, h0.apart⟩
  have hm' : p'.marked = p.marked ∪ (l ++ y.silent).toFinset := by
    ext i; simp only [Selector.marked, hN, hQ, hX, hs0, List.mem_toFinset, List.mem_append, mem_union, List.append_nil]
    tauto
  have hmK' : p'.marked ⊆ K := by
    rw [hm']; intro i hi; rcases mem_union.1 hi with h | h
    · exact hmK h
    · rcases List.mem_append.1 (List.mem_toFinset.1 h) with h | h
      · exact hLK (hI'.named i (by rw [hN]; exact List.mem_append_right _ h)).1
      · exact (hy.2.2.1.2 i h).2
  have hnewS : ∀ i ∈ (l ++ y.silent).toFinset, i ∈ S := fun i hi => by
    rcases List.mem_append.1 (List.mem_toFinset.1 hi) with h | h
    · exact hlS i h
    · exact (hy.2.2.1.2 i h).1
  have hP2 : ∀ e ∈ p.disputes, #e ≤ 2 := fun e he => (hI.pairs e he).1.le
  have hcm : p.count ≤ p'.count := by
    have := count_not_fall p.disputes r' p.marked (l ++ y.silent).toFinset hP2
    unfold Selector.count; rw [hm', hP]; exact this
  have hentry : (p.blamed.length < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).blamed.length ∨
      y.blamed ≠ [] ∨ y.disputes ≠ [] ∨ y.silent ≠ []) →
      (l ++ y.silent ≠ []) ∨ ∃ e ∈ y.disputes, e ∈ p'.disputes := by
    intro hreg
    rcases hreg with h | h | h | h
    · left; have : (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).blamed = p.blamed ++ l := hN
      rw [this, List.length_append] at h
      intro h0; rw [List.append_eq_nil_iff] at h0; rw [h0.1] at h; simp at h
    · left; obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
      intro h0; rw [List.append_eq_nil_iff] at h0; have := hnames i hi; rw [h0.1] at this; simp at this
    · right; obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
      refine ⟨e, he, ?_⟩; rw [hP]
      rcases hypairs e he with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ h'
    · left; intro h0; rw [List.append_eq_nil_iff] at h0; exact h h0.2
  rcases hacc with ⟨hm, hr⟩ | ⟨D, fam, hLd, hr⟩
  ·
    have hc := marked_count_le hLK hI hmK
    have hfit : #p.marked + 2 * (apart (among p.disputes p.marked)).length ≤ #(G.members ρ) - G.threshold ρ := by omega
    have hflat := pick_flat z hLK hK hI hH hnt hfit
    have hSsub : ∀ i ∈ S, i ∉ p.marked ∧ i ∉ ends (apart (among p.disputes p.marked)) := by
      intro i hi
      have h := hD.2.2
      rw [hflat] at h
      have hmem : i ∈ (G.members ρ \ (p.marked ∪ ends (apart (among p.disputes p.marked)))).sort (· ≤ ·) := h.subset hi
      have := (Finset.mem_sort _).1 hmem
      simp only [mem_sdiff, mem_union, not_or] at this
      exact ⟨this.2.1, this.2.2⟩
    have hSm : Disjoint S.toFinset p.marked := by
      rw [disjoint_left]; intro i hi; exact (hSsub i (List.mem_toFinset.1 hi)).1
    have hSA : Disjoint S.toFinset ((apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅) := by
      rw [disjoint_left]; intro i hi; exact (hSsub i (List.mem_toFinset.1 hi)).2
    have hcnt := count_after (S := S.toFinset) (p := p) (p' := p') (l := l) (sil := y.silent) (ex := []) hN hQ
      (by rw [hX, hs0]; rfl) hP
      (fun i hi => by
        simp only [List.append_nil] at hi
        exact List.mem_toFinset.2 (hnewS i (List.mem_toFinset.2 hi)))
      (fun e he => (hy.2.1 e (hry e he)).2.1) hSm hSA
    have hpost : ∀ r0, r0 ≤ p'.count → r0 ≤ p.count + 1 → RegAcc ρ K r0 p' := by
      intro r0 h1 h2
      by_cases hlt : (apart (among p'.disputes p'.marked)).length < #(G.members ρ) - G.threshold ρ - #K
      · exact Or.inl ⟨hlt, h1⟩
      · refine Or.inr ⟨_, _, ledger_init hLK hI' hmK' hKe (by omega), ?_⟩
        rw [List.length_map, Finset.length_sort]
        have : #p.marked ≤ #p'.marked := card_le_card (by rw [hm']; exact subset_union_left)
        unfold Selector.count at h2; omega
    refine ⟨hpk, hpost r (hr.trans hcm) (by omega), fun hreg => hpost (r + 1) ?_ (by omega)⟩
    have hs1 := hcnt.2 (by
      rcases hentry hreg with h | ⟨e, he, hep⟩
      · left; simpa using h
      · right
        have heS := (hy.2.1 e he).2.1
        refine ⟨e, ?_, disjoint_of_subset_left heS hSm⟩
        rcases hypairs e he with h' | h'
        · exfalso
          by_cases hd : Disjoint e p.marked
          · obtain ⟨d, hd', hed⟩ := apart_meets (mem_among.2 ⟨h', hd⟩) (card_pos.1 (by rw [(hI.pairs e h').1]; omega))
            obtain ⟨i, hie, hid⟩ := not_disjoint_iff.1 hed
            exact disjoint_left.1 hSA (heS hie) (mem_ends.2 ⟨d, hd', hid⟩)
          · obtain ⟨i, hie, him⟩ := not_disjoint_iff.1 hd
            exact disjoint_left.1 hSm (heS hie) him
        · exact h')
    omega
  ·
    have hDs := hLd.stable
    have hreach : #(G.members ρ) - G.threshold ρ - #K ≤ (apart (among p.disputes p.marked)).length := by
      have := hLd.len; have : D.length ≤ (apart (among p.disputes p.marked)).length := by
        rw [hDs]; exact List.length_take_le' _ _
      omega
    obtain ⟨hW, -, hA⟩ := hD
    obtain ⟨X, hSX, hDX, hmX, hXb, hPX⟩ := post_reach z hLK hK hI hH hs0 hmK hreach hW hA.sublist
    rw [← hDs] at hDX hXb
    have hD' : D = (apart (among p'.disputes p'.marked)).take (#(G.members ρ) - G.threshold ρ - #K) := by
      rw [hm', hP, among_split, apart_take_stable _ _ _ _ hreach, ← hDs]
      intro d hd
      rw [← hDs] at hd
      simp only [decide_eq_true_eq]
      rw [disjoint_right]; intro i hi hid
      exact hSX i (hnewS i hi) (hDX (mem_ends.2 ⟨d, hd, hid⟩))
    have hmem' : ∀ A ∈ fam, Disjoint A (ends D) ∧ ((∃ x ∈ p'.marked, A = {x}) ∨ A ∈ p'.disputes) := fun A hA => by
      obtain ⟨hd, ⟨x, hx, rfl⟩ | hp⟩ := hLd.mem A hA
      · exact ⟨hd, Or.inl ⟨x, by rw [hm']; exact mem_union_left _ hx, rfl⟩⟩
      · exact ⟨hd, Or.inr (by rw [hP]; exact List.mem_append_left _ hp)⟩
    refine ⟨hpk, Or.inr ⟨D, fam, ⟨hD', hLd.len, hmem', hLd.skewed⟩, hr⟩, fun hreg => ?_⟩
    obtain ⟨A0, hA0S, hA0m⟩ : ∃ A0 : Finset (Party G), (∀ i ∈ A0, i ∈ S) ∧ ((∃ x ∈ p'.marked, A0 = {x}) ∨ A0 ∈ p'.disputes) := by
      rcases hentry hreg with h | ⟨e, he, hep⟩
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
        refine ⟨{x}, fun i hi => by rw [mem_singleton.1 hi]; exact hnewS x (List.mem_toFinset.2 hx),
          Or.inl ⟨x, by rw [hm']; exact mem_union_right _ (List.mem_toFinset.2 hx), rfl⟩⟩
      · exact ⟨e, fun i hi => List.mem_toFinset.1 ((hy.2.1 e he).2.1 hi), Or.inr hep⟩
    have hA0X : Disjoint A0 X := by rw [disjoint_left]; intro i hi hiX; exact hSX i (hA0S i hi) hiX
    refine Or.inr ⟨D, fam ++ [A0], ⟨hD', hLd.len, fun A hA => ?_, fun i hi => ?_⟩, by simp; omega⟩
    · rcases List.mem_append.1 hA with h | h
      · exact hmem' A h
      · rw [List.mem_singleton.1 h]
        exact ⟨disjoint_of_subset_right hDX hA0X, hA0m⟩
    · by_cases hif : i < fam.length
      · obtain ⟨B, hB1, hB2, hB3⟩ := hLd.skewed i hif
        refine ⟨B, hB1, by rw [List.getElem_append_left hif]; exact hB2, fun h hh => ?_⟩
        rw [List.getElem_append_left (by omega)]
        exact hB3 h hh
      · have hi' : i = fam.length := by simp at hi; omega
        refine ⟨X \ ends D, hXb, ?_, fun h hh => ?_⟩
        · rw [List.getElem_append_right (by omega)]
          simp only [hi', Nat.sub_self, List.getElem_singleton]
          exact disjoint_of_subset_right sdiff_subset hA0X
        · have hhf : h < fam.length := by omega
          rw [List.getElem_append_left hhf]
          obtain ⟨hd, ⟨x, hx, hxe⟩ | hp⟩ := hLd.mem fam[h] (List.getElem_mem hhf)
          · rw [hxe]
            refine not_disjoint_iff.2 ⟨x, mem_singleton_self x, mem_sdiff.2 ⟨hmX hx, ?_⟩⟩
            exact disjoint_left.1 (hxe ▸ hd) (mem_singleton_self x)
          · obtain ⟨z0, hz, hzX⟩ := not_disjoint_iff.1 (hPX _ hp)
            exact not_disjoint_iff.2 ⟨z0, hz, mem_sdiff.2 ⟨hzX, disjoint_left.1 hd hz⟩⟩
end MoulinMajority.Bound
