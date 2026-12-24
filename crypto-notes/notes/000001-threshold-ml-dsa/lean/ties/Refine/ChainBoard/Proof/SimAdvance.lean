import Refine.ChainBoard.Proof.SimApply

/-! # The end of a block -/

namespace Refine.ChainBoard.Proof
open Spec Finset Classical
open Consensus.Receipts (Stage Kind faults quorum Round)

variable {R : Rules} {name : Post → ℕ} {label : ℕ × Dig → ℕ} {h₀ k w : ℕ} {s : Session}
  {b : Consensus.Receipts.Board R.n}

theorem those_eq_empty {d : Round R.n} {S : Finset (Fin R.n)} (hr : s.rules = R)
    (hl : Lists R name label d S s.posts) {p : Place → Prop} {P : Fin R.n → Prop}
    (h : ∀ i a, s.posts (i.val + 1) = some a → Tells R name label d i a → (p a ↔ ¬ P i)) :
    s.those p = ∅ ↔ ∀ i ∈ S, P i := by
  rw [← members_eq_empty (those_subset hr p), members_those hr hl h, filter_eq_empty_iff]
  simp only [not_not]

/-- The places that stand are those of the model's standing senders. -/
theorem Rel.standing (hf : R.Fits) (hr : Rel R name label h₀ s b) (hs : rank s.stage ≤ 1) :
    Lists R name label b.now (b.now.standing R.t) s.standing.posts := by
  have hl := hr.lists
  rw [if_pos hs] at hl
  have e : members R (s.those fun a => s.Held a.heads ∧ #a.owed ≤ s.rules.f) = b.now.standing R.t :=
    members_those hr.rules hl fun i a _ t => by
      rw [Session.Held, Tells.heads t, Tells.owed t, hr.rules, hf.2.1]
  rw [← e]
  exact lists_among hl (e ▸ filter_subset _ _)

/-- What the block leaves in closed: nothing, or the counted posts of the round that the model closes. -/
def Closes (R : Rules) (name : Post → ℕ) (label : ℕ × Dig → ℕ) (k : ℕ) (b b' : Consensus.Receipts.Board R.n)
    (s' : Session) : Prop :=
  (s'.closed = none ∧ b'.closed = b.closed) ∨
    ∃ c, s'.closed = some c ∧ b'.closed = ⟨b.round, b.start, k, b.now⟩ :: b.closed ∧ b.round + 1 = s'.round ∧
      Lists R name label b.now (b.now.counted R.t) c

theorem close_rel {u : Session} (h1 : u.rules = R) (h2 : u.round = b.round)
    (h3 : members R u.participants = b.now.participants) (h4 : u.participants ⊆ Icc 1 R.n)
    (hl : Lists R name label b.now (b.now.standing R.t) u.posts) (hc : (u.close (h₀ + k)).round < 65535) :
    Rel R name label h₀ (u.close (h₀ + k)) (b.close R.t k) ∧
      Closes R name label k b (b.close R.t k) (u.close (h₀ + k)) := by
  have e : members R (u.those fun a => a.owed = ∅ ∨ u.Held a.bundles) = b.now.counted R.t :=
    members_those h1 hl fun i a _ t => by rw [Session.Held, Tells.owes t, Tells.bundles t, h1]
  have r : (u.close (h₀ + k)).round = b.round + 1 := (succ_eq hc).trans (congrArg (· + 1) h2)
  refine ⟨rel_fresh h1 r rfl rfl rfl ?_ rfl rfl ?_, .inr ⟨_, rfl, rfl, r.symm, ?_⟩⟩
  · show (if u.round = 1 then _ else _ : Parties) ⊆ Icc 1 R.n
    split
    · exact those_subset h1 _
    · exact h4
  · show ({ participants := if b.round = 1 then _ else _ } : Round R.n) =
      { participants := members R (if u.round = 1 then _ else _) }
    rw [h2]
    split
    · rw [e]
    · rw [h3]
  · rw [← e]
    exact lists_among hl (e ▸ filter_subset _ _)

theorem advance_rel (hf : R.Fits) (hr : Rel R name label h₀ s b) (hc : s.closed = none)
    (hl : (s.advance w (h₀ + k)).round < 65535) :
    Rel R name label h₀ (s.advance w (h₀ + k)) (b.advance R.t w k) ∧
      Closes R name label k b (b.advance R.t w k) (s.advance w (h₀ + k)) := by
  have late : s.since + w ≤ h₀ + k ↔ b.since + w ≤ k := by rw [hr.since]; omega
  have stay : Rel R name label h₀ s b ∧ Closes R name label k b b s := ⟨hr, .inl ⟨hc, rfl⟩⟩
  have hS : s.senders ⊆ Icc 1 R.n := those_subset hr.rules _
  have hL := hr.lists
  have hR := hr.readers
  have hb := hr.stage
  unfold Session.advance at hl ⊢
  unfold Consensus.Receipts.Board.advance
  cases hs : s.stage with
  | posts =>
    simp only [hs] at hL hR hb hl ⊢
    rw [if_pos (by decide)] at hL
    have e := members_senders hr.rules hL
    have ends : s.Ends (s.since + w ≤ h₀ + k) ↔
        quorum R.n ≤ #b.now.senders ∧ (b.since + w ≤ k ∨ b.now.participants ⊆ b.now.senders) := by
      simp only [Session.Ends, hs, Session.Held]
      rw [late, hr.rules, hf.2.2.1, ← card_members hS, ← members_inj hS hr.partsIn, hr.parts, e,
        Subset.antisymm_iff, and_iff_right hr.sendersIn]
    simp only [← hb, ends]
    split
    · refine ⟨⟨hr.rules, hr.round, rfl, rfl, hr.parts, hr.partsIn, hL, ?_, empty_subset _, hr.sendersIn, nofun,
        fun _ => hr.noShows (by rw [hs]; decide), fun _ => hr.noSecond (by rw [hs]; decide), hr.showsIn, hr.parted⟩,
        .inl ⟨hc, rfl⟩⟩
      exact members_empty.trans (readers_empty (hr.noFirst hs)).symm
    · exact stay
  | heads =>
    simp only [hs] at hL hR hb hl ⊢
    have hk : rank s.stage ≤ 1 := by rw [hs]; decide
    rw [if_pos (by decide)] at hL
    have e := members_senders hr.rules hL
    have ends : s.Ends (s.since + w ≤ h₀ + k) ↔ b.since + w ≤ k ∨ b.now.senders ⊆ b.now.readers ∨
        (¬ b.now.HasParts ∧ ∀ i ∈ b.now.senders, R.t ≤ #(b.now.named i)) := by
      simp only [Session.Ends, hs]
      rw [late, ← members_subset (T := s.readers) hS, hR, hr.partedCard hk, hr.rules, hf.2.1,
        those_eq_empty hr.rules hL (P := fun i => R.t ≤ #(b.now.named i))
          fun i a _ t => by rw [Session.Held, Tells.heads t, hr.rules], Round.HasParts, not_lt, e]
    have hst := hr.standing hf hk
    have ho : s.standing.owing = ∅ ↔ b.now.owing R.t = ∅ := by
      rw [Session.owing, ← members_eq_empty (those_subset (s := s.standing) hr.rules _),
        members_those (s := s.standing) hr.rules hst (P := fun i => b.now.owed i ≠ ∅)
          fun _ _ _ t => not_congr (Tells.owes t)]
      rfl
    simp only [← hb, ends, ho] at hl ⊢
    split
    · rename_i c
      rw [if_pos c] at hl
      split
      · rename_i c'
        rw [if_pos c'] at hl
        exact close_rel (u := s.standing) hr.rules hr.round hr.parts hr.partsIn hst hl
      · refine ⟨⟨hr.rules, hr.round, rfl, rfl, hr.parts, hr.partsIn, hst, members_empty, empty_subset _, hr.sendersIn,
          nofun, fun _ => hr.noShows hk, fun _ => hr.noSecond (by rw [hs]; decide), hr.showsIn, ?_⟩, .inl ⟨hc, rfl⟩⟩
        intro j a ha
        have : s.posts j = some a := by
          simp only [Session.enter, Session.standing, among] at ha
          split at ha
          · exact ha
          · cases ha
        exact hr.parted j a this
    · exact stay
  | shows =>
    simp only [hs] at hL hR hb hl ⊢
    have hk : ¬ rank s.stage ≤ 1 := by rw [hs]; decide
    rw [if_neg (by decide)] at hL
    have ends : s.Ends (s.since + w ≤ h₀ + k) ↔ b.since + w ≤ k ∨ b.now.owing R.t ⊆ b.now.shown := by
      simp only [Session.Ends, hs]
      rw [late, those_eq_empty hr.rules hL (P := fun i => b.now.owed i ≠ ∅ → i ∈ b.now.shown)
        fun i a _ t => by rw [← Tells.shown t, ne_eq, Tells.owes t]; simp]
      refine or_congr_right ⟨fun x i hi => x i (mem_filter.1 hi).1 (mem_filter.1 hi).2, fun x i hi ho => ?_⟩
      exact x (mem_filter.2 ⟨hi, ho⟩)
    have ho : s.shown = ∅ ↔ b.now.shown = ∅ := by
      rw [← hr.shown hk]
      exact (members_eq_empty (those_subset hr.rules _)).symm
    simp only [← hb, ends, ho] at hl ⊢
    split
    · rename_i c
      rw [if_pos c] at hl
      split
      · rename_i c'
        rw [if_pos c'] at hl
        exact close_rel hr.rules hr.round hr.parts hr.partsIn hL hl
      · refine ⟨⟨hr.rules, hr.round, rfl, rfl, hr.parts, hr.partsIn, hL, ?_, empty_subset _, hr.sendersIn, nofun,
          fun x => absurd x (by decide : ¬ rank .bundles ≤ 1), fun x => absurd x (by decide : ¬ rank .bundles ≤ 2),
          hr.showsIn, hr.parted⟩, .inl ⟨hc, rfl⟩⟩
        exact members_empty.trans (lateReaders_empty (hr.noSecond (by rw [hs]; decide))).symm
    · exact stay
  | bundles =>
    simp only [hs] at hL hR hb hl ⊢
    rw [if_neg (by decide)] at hL
    have e := members_senders hr.rules hL
    have ends : s.Ends (s.since + w ≤ h₀ + k) ↔ b.since + w ≤ k ∨ b.now.standing R.t ⊆ b.now.lateReaders ∨
        ∀ i ∈ b.now.shown, R.t ≤ #(b.now.namedBundle i) := by
      simp only [Session.Ends, hs]
      rw [late, ← members_subset (T := s.readers) hS, hR,
        those_eq_empty hr.rules hL (P := fun i => i ∈ b.now.shown → R.t ≤ #(b.now.namedBundle i))
          fun i a _ t => by rw [Session.Held, Tells.shown t, Tells.bundles t, hr.rules]; simp, e]
      exact or_congr_right (or_congr_right
        ⟨fun x i hi => x i (mem_filter.1 (hr.showsIn hi)).1 hi, fun x i _ hi => x i hi⟩)
    simp only [← hb, ends] at hl ⊢
    split
    · rename_i c
      rw [if_pos c] at hl
      exact close_rel hr.rules hr.round hr.parts hr.partsIn hL hl
    · exact stay

end Refine.ChainBoard.Proof
