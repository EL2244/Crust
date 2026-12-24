import Refine.ChainDesk.Proof.EnsuredHeard
/-! # A block is lacked only on f' + 1 announcements that counted -/
namespace Refine.ChainDesk.Spec
open Classical Refine.ChainStreams.Spec
open _root_.Consensus.Receipts (faults)
set_option linter.unusedSectionVars false

variable {P : Type} [LinearOrder P]

theorem put_ne {told : List (ℕ × ℕ)} {k view : ℕ} (hl : ∀ last ∈ look told k, last < view) : put told k view ≠ told := by
  intro e
  have := look_put told k k view
  rw [e, if_pos rfl] at this
  exact lt_irrefl _ (hl view this)

theorem Heard.Reached.logged {voters : List P} {h : Heard P} {log} (r : Heard.Reached voters h log) :
    h.Good voters.length ∧ ∀ x ∈ h.seen, Logged voters log x := by
  induction r with
  | first g e => exact ⟨g, by simp [e]⟩
  | @«have» h log c p x size _ hc ih =>
    have g := Heard.have_good ih.1 c (hc ▸ le_rfl) p x size
    refine ⟨g, ?_⟩
    rcases h.have_cases c p x size with e | ⟨-, w, -, e⟩ | ⟨k, s, hk, -, -, -, hl, es, ask, hask, e, -⟩
    · rw [e, if_pos rfl]; exact ih.2
    · rw [e, if_pos rfl]; exact ih.2
    · rw [if_neg (by rw [e]; exact put_ne hl)]
      have room : ∀ a ∈ h.makeRoom k, Logged voters ((p, x) :: log) a := by
        intro a ha
        obtain ⟨b, hb, e1, e2, e3, e4⟩ := h.makeRoom_same k a ha
        have := (ih.2 b hb).more (p, x)
        exact ⟨fun y hy => e1 ▸ this.1 y (e2 y hy), e3 ▸ e4 ▸ this.2.1, e1 ▸ e3 ▸ e4 ▸ this.2.2⟩
      have old : Logged voters ((p, x) :: log) (x, s) := by
        cases o : look (h.makeRoom k) x with
        | none => rw [o] at es; rw [es]; exact ⟨by simp, by simp, by simp⟩
        | some z => rw [o] at es; exact es ▸ room _ (mem_of_look o)
      rw [e] at g ⊢
      intro a ha
      have ra := (g.voters a ha).1
      rcases mem_put.1 ha with rfl | ⟨ha, -⟩
      · have all : ∀ y ∈ put s.voters k size, ∃ q, place voters q = some y.1 ∧ (q, x) ∈ (p, x) :: log := by
          intro y hy
          rcases mem_put.1 hy with rfl | ⟨hy, -⟩
          exacts [⟨p, hc ▸ hk, by simp⟩, old.1 y hy]
        refine ⟨all, fun q => Bool.or_eq_true_iff.2 (.inl (old.2.1 q)), fun q n => ?_⟩
        rcases Bool.or_eq_true_iff.1 q with q | q
        · exact old.2.2 q n
        · exact lt_of_lt_of_le (hc ▸ (hask.1 q).1) (le_announcers ra all)
      · exact room a ha
  | voted _ ih => exact ⟨Heard.voted_good ih.1 _, Heard.change_logged ih.2 _ _ fun _ _ l => ⟨l.1, by simp, by simp⟩⟩
  | taken _ ih => exact ⟨Heard.taken_good ih.1 _, Heard.change_logged ih.2 _ _ fun _ _ l => ⟨l.1, by simp, by simp⟩⟩
  | @held h log x b _ ih =>
    refine ⟨Heard.held_good ih.1 .., ?_⟩
    unfold Heard.held
    split_ifs with q
    · obtain ⟨t, ht, hq, hl⟩ := q
      refine Heard.change_logged ih.2 _ _ fun s hs l => ?_
      cases Option.mem_unique hs ht
      exact ⟨l.1, fun _ => hq, fun _ _ => l.2.2 hq (by simp [hl])⟩
    · exact ih.2
  | finalized _ ih => exact ⟨Heard.finalized_good ih.1 _, fun a ha => ih.2 a (List.mem_filter.1 ha).1⟩

/-- Each entry of the log lies at or below the last view of its voter, and a voter has one entry for a view. -/
def Once (voters : List P) (told : List (ℕ × ℕ)) (log : List (P × Told)) : Prop :=
  (∀ y ∈ log, ∃ k, place voters y.1 = some k ∧ ∃ last ∈ look told k, y.2.view ≤ last) ∧
    ∀ p x y, (p, x) ∈ log → (p, y) ∈ log → x.view = y.view → x = y

theorem Heard.Reached.once {voters : List P} {h : Heard P} {log} (r : Heard.Reached voters h log) :
    Once voters h.told log := by
  induction r with
  | first => simp [Once]
  | @«have» h log c p x size _ hc ih =>
    rcases h.have_cases c p x size with e | ⟨-, w, -, e⟩ | ⟨k, s, hk, -, -, -, hl, -, ask, -, e, -⟩
    · rw [e, if_pos rfl]; exact ih
    · rw [e, if_pos rfl]; exact ih
    · rw [if_neg (by rw [e]; exact put_ne hl), e]
      rw [hc] at hk
      have below : ∀ y, (p, y) ∈ log → y.view < x.view := fun y hy => by
        obtain ⟨j, hj, last, e, le⟩ := ih.1 _ hy
        cases hk.symm.trans hj
        exact lt_of_le_of_lt le (hl last e)
      refine ⟨fun y hy => ?_, fun q a b ha hb v => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨k, hk, x.view, by simp [look_put], le_rfl⟩
        · obtain ⟨j, hj, last, el, le⟩ := ih.1 y hy
          by_cases q : j = k
          · exact ⟨j, hj, x.view, by simp [look_put, q], le.trans (hl last (q ▸ el)).le⟩
          · exact ⟨j, hj, last, by dsimp only; rw [Option.mem_def, look_put, if_neg q]; exact el, le⟩
      · rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
        · cases ha; cases hb; rfl
        · cases ha; exact absurd v (ne_of_gt (below b hb))
        · cases hb; exact absurd v (ne_of_lt (below a ha))
        · exact ih.2 q a b ha hb v
  | voted _ ih => exact ih
  | taken _ ih => exact ih
  | @held h log x b _ ih => unfold Heard.held; split_ifs <;> exact ih
  | finalized _ ih => exact ih

theorem lacked : Lacked := by
  intro P _ voters
  refine ⟨fun h log r => ⟨fun x hx => ?_, r.once.2, fun v X hX => ?_⟩, fun h c hc g e => ?_⟩
  · have l := r.logged.2 x hx
    exact ⟨l.1, fun q => l.2.2 (l.2.1 q) (by simp [q])⟩
  · have apart : (X : Set Told).PairwiseDisjoint fun x => voters.toFinset.filter fun p => (p, x) ∈ log := by
      intro a ha b hb ne
      refine Finset.disjoint_left.2 fun p pa pb => ne ?_
      exact r.once.2 p a b (Finset.mem_filter.1 pa).2 (Finset.mem_filter.1 pb).2 ((hX a ha).1.trans (hX b hb).1.symm)
    calc X.card * (faults voters.length + 1) = ∑ _x ∈ X, (faults voters.length + 1) := by simp
      _ ≤ ∑ x ∈ X, (voters.toFinset.filter fun p => (p, x) ∈ log).card := Finset.sum_le_sum fun x hx => (hX x hx).2
      _ = (X.biUnion fun x => voters.toFinset.filter fun p => (p, x) ∈ log).card := (Finset.card_biUnion apart).symm
      _ ≤ voters.toFinset.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset ..)
      _ ≤ voters.length := List.toFinset_card_le _
  · exact h.begin_ind c (fun t => ∃ log, Heard.Reached voters t log) ⟨[], .first (Heard.cleared_good g e) e⟩
      fun _ _ _ _ ⟨_, hr⟩ => ⟨_, .have hr hc⟩

end Refine.ChainDesk.Spec
