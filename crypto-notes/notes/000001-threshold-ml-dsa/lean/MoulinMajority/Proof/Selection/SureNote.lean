import MoulinMajority.Proof.Selection.Plan
import MoulinMajority.Proof.Selection.SureJudge
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup}

theorem foldl_addNew {α : Type} [DecidableEq α] (l : List α) : ∀ o : List α,
    (o.Nodup → (l.foldl (fun l e => if e ∈ l then l else l ++ [e]) o).Nodup) ∧
    ∀ e, e ∈ l.foldl (fun l e => if e ∈ l then l else l ++ [e]) o ↔ e ∈ o ∨ e ∈ l := by
  induction l with
  | nil => intro o; simp
  | cons a l ih =>
    intro o
    simp only [List.foldl_cons]
    by_cases ha : a ∈ o
    · rw [if_pos ha]
      refine ⟨(ih o).1, fun e => ?_⟩
      rw [(ih o).2]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ha
          · exact Or.inr h
    · rw [if_neg ha]
      refine ⟨fun hnd => (ih _).1 (List.nodup_append.mpr ⟨hnd, List.nodup_singleton a,
        fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; exact fun h => ha (h ▸ hx)⟩), fun e => ?_⟩
      rw [(ih _).2]
      simp only [List.mem_append, List.mem_cons]
      tauto

theorem many_liar {ρ : ℕ} {L : Finset (Party G)} (hL : #(L ∩ G.members ρ) ≤ G.f ρ) {P : List (Finset (Party G))}
    (hP : ∀ e ∈ P, #e = 2 ∧ e ⊆ G.members ρ ∧ ¬ Disjoint e L) (hPnd : P.Nodup) {i : Party G}
    (hi : G.f ρ < P.countP (i ∈ ·)) : i ∈ L := by
  by_contra hiL
  set Q := P.filter (i ∈ ·)
  have hQ : ∀ e ∈ Q, e ∈ P ∧ i ∈ e := fun e he => by simpa [Q] using he
  have hpick : ∀ e ∈ Q, ∃ j, j ∈ e ∧ j ∈ L := fun e he => by
    obtain ⟨j, hj1, hj2⟩ := not_disjoint_iff.mp (hP e (hQ e he).1).2.2; exact ⟨j, hj1, hj2⟩
  have : Nonempty (Party G) := ⟨i⟩
  choose! g hg using hpick
  have hform : ∀ e ∈ Q, e = {i, g e} := fun e he => by
    have hne : i ≠ g e := fun h => hiL (h ▸ (hg e he).2)
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨(hQ e he).2,
      Finset.singleton_subset_iff.mpr (hg e he).1⟩) ?_).symm
    rw [(hP e (hQ e he).1).1, Finset.card_pair hne]
  have hgnd : (Q.map g).Nodup := (hPnd.filter _).map_on fun a ha b hb hab => by rw [hform a ha, hform b hb, hab]
  have hsub : (Q.map g).toFinset ⊆ L ∩ G.members ρ := fun j hj => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact Finset.mem_inter.mpr ⟨(hg e he).2, (hP e (hQ e he).1).2.1 (hg e he).1⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hgnd, List.length_map, ← List.countP_eq_length_filter] at hc
  omega
theorem note_fields (ρ : ℕ) (p : Selector G) (S : List (Party G)) (y : Finding G) :
    let pairs := y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes
    let many := ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < pairs.countP (i ∈ ·)
    let named := p.blamed ++ ((y.blamed ++ many).toFinset \ p.blamed.toFinset).sort (· ≤ ·)
    (Selector.note ρ p S y).blamed = (y.misfit.elim (named, none) fun x => blameByDecoding ρ p S x (S.length + 1) named).1 ∧
    (Selector.note ρ p S y).disputes = pairs ∧ (Selector.note ρ p S y).matched = p.matched := by
  intro pairs many named
  unfold Selector.note
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split_ifs <;> (repeat' split) <;> exact ⟨rfl, rfl, rfl⟩
theorem note_set (ρ : ℕ) (p : Selector G) {W S : List (Party G)} (y : Finding G) (h : y.misfit.isSome → S = W) :
    Selector.note ρ p W y = Selector.note ρ p S y := by
  cases hx : y.misfit with
  | none => unfold Selector.note; simp only [hx, Option.elim]
  | some x => rw [h (by simp [hx])]
theorem noteInvOn {ρ : ℕ} {L K : Finset (Party G)} {p : Selector G} {W S : List (Party G)} {y : Finding G} (hG : G.Ok)
    (hL : #(L ∩ G.members ρ) ≤ G.f ρ) (h : p.Inv ρ L) (hS : Picked ρ p S) (hWS : W <+: S) (hy : y.TrueOn ρ L K W S) :
    (Selector.note ρ p W y).Inv ρ L := by
  obtain ⟨hSnd, hSmem, -⟩ := hS
  obtain ⟨hyn, hyp, -, hym⟩ := hy
  have hf := note_fields ρ p W y
  dsimp only at hf
  obtain ⟨hN, hP, hM⟩ := hf
  set pairs := y.disputes.foldl (fun l e => if e ∈ l then l else l ++ [e]) p.disputes with hpairs
  set many := ((G.members ρ).sort (· ≤ ·)).filter fun i => G.f ρ < pairs.countP (i ∈ ·) with hmany
  set named := p.blamed ++ ((y.blamed ++ many).toFinset \ p.blamed.toFinset).sort (· ≤ ·) with hnamed
  have hpe := foldl_addNew y.disputes p.disputes
  have hpairsP : ∀ e ∈ pairs, #e = 2 ∧ e ⊆ G.members ρ ∧ ¬ Disjoint e L := fun e he => by
    rcases (hpe.2 e).mp he with he | he
    · exact h.pairs e he
    · obtain ⟨h1, h2, h3⟩ := hyp e he
      exact ⟨h1, fun i hi => (hSmem i (List.mem_toFinset.mp (h2 hi))).1, h3⟩
  have hpnd : pairs.Nodup := hpe.1 h.pairsNodup
  have hnamedP : ∀ i ∈ named, i ∈ L ∧ i ∈ G.members ρ := fun i hi => by
    rcases List.mem_append.mp hi with hi | hi
    · exact h.named i hi
    · simp only [Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset, List.mem_append] at hi
      rcases hi.1 with hi1 | hi1
      · exact ⟨(hyn i hi1).2, (hSmem i (hyn i hi1).1).1⟩
      · simp only [many, List.mem_filter, decide_eq_true_eq] at hi1
        exact ⟨many_liar hL hpairsP hpnd hi1.2, (Finset.mem_sort _).1 hi1.1⟩
  have hnamednd : named.Nodup := List.nodup_append.mpr ⟨h.nodup, Finset.sort_nodup _ _, fun a ha b hb hab => by
    subst hab
    simp only [Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset] at hb
    exact hb.2 ha⟩
  have hWmem : ∀ i ∈ W, i ∈ S := fun i hi => hWS.subset hi
  have hfinal : (∀ i ∈ (Selector.note ρ p W y).blamed, i ∈ L ∧ i ∈ G.members ρ) ∧ (Selector.note ρ p W y).blamed.Nodup := by
    rw [hN]
    rcases hx : y.misfit with _ | x
    · exact ⟨hnamedP, hnamednd⟩
    · obtain ⟨l, hl, hlS, hlnd⟩ := judge_sound hG hL
        (fun e he => ⟨(h.pairs e (h.matched e he)).2.1, (h.pairs e (h.matched e he)).2.2⟩) h.apart
        (hSnd.sublist hWS.sublist) (fun i hi => (hSmem i (hWmem i hi)).1) (hym x (Option.mem_def.mpr hx)).1
        (W.length + 1) named hnamedP hnamednd
      simp only [Option.elim]
      rw [hl]
      refine ⟨fun i hi => ?_, hlnd⟩
      rcases List.mem_append.mp hi with hi | hi
      · exact hnamedP i hi
      · exact ⟨(hlS i hi).2, (hSmem i (hWmem i (hlS i hi).1)).1⟩
  refine ⟨hfinal.1, hfinal.2, hP ▸ hpairsP, hP ▸ hpnd, fun e he => ?_, hM ▸ h.apart⟩
  rw [hP]; rw [hM] at he; exact (hpe.2 e).mpr (Or.inl (h.matched e he))
theorem noteInv : NoteInv := fun _ _ _ _ _ _ _ hG hL h hS hy => noteInvOn hG hL h hS (List.prefix_refl _) hy
end MoulinMajority
