import Pingo.Game.Inner.Attempts.PartFacts
import Pingo.Game.Inner.Attempts.Keep

/-! # Pingo: the game on attempts allows the release of a view that closes -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
variable {Γ : Family} {G : Setting Γ} {l : Ledger Γ} {s : St Γ} {u : Sim Γ} {c : G.T.Core} {a r : ℕ}
  {L : Layout Γ} {pid : Dig} {b : Serial} {vw : Dig} {x : Scene Γ}

/-- The view lies on block `b`, and all honest active signers have responded under it. -/
structure Ready (G : Setting Γ) (l : Ledger Γ) (vw : Dig) (x : Scene Γ) (pid : Dig) (b : Serial) (L : Layout Γ) : Prop where
  legal : l.Legal G.C
  scene : l.scene vw = some x
  place : l.place x.ct = some (pid, b, L)
  all : ∀ q, Γ.Active b q → L.S q ∉ G.C → l.Has (.respond vw q)
namespace Ready
variable (R : Ready G l vw x pid b L)
include R
theorem layout : l.layout pid = some L := place_layout R.place
theorem block : b < L.blocks := by
  obtain ⟨L', e, h⟩ := R.legal.backed (place_mem R.place)
  cases e.symm.trans R.place; exact h
theorem view : x.k < L.size ∧ ∀ p, (x.item p).p = Γ.seat (x.item p).p b p ∧
    ∃ c, (x.item p).name = ⟨pid, b, L.S (x.item p).p, x.ct, x.k, c⟩ := by
  obtain ⟨-, y, e, h⟩ := R.legal.backed (scene_mem R.scene)
  cases e.symm.trans R.place; exact h
theorem active (p) : Γ.Active b (x.item p).p := ⟨p, (R.view.2 p).1.symm⟩
theorem slot {q} (h : Γ.Active b q) : ∃ p, (x.item p).p = q := let ⟨p, e⟩ := h; ⟨p, (R.view.2 p).1.trans e⟩
theorem scored (p) (hp : L.S (x.item p).p ∉ G.C) : l.scored pid b x.k (x.item p).p = some ((x.item p).P.c, (x.item p).P.sent) := by
  obtain ⟨z, e, y, f, p', q, ⟨w, o, -, sc, pub⟩, -⟩ := R.legal.backed (R.all _ (R.active p) hp)
  cases e.symm.trans R.scene; cases f.symm.trans R.place
  obtain rfl : p' = p := (seat_inj G.facts.row).1 ((R.view.2 p').1.symm.trans (q.trans (R.view.2 p).1))
  have : (x.item p').P.sent = o := congrArg Relation.Public.sent pub
  rw [this]; exact sc
/-- A sum over the active places is a sum over the items. -/
theorem sum {M : Type} [AddCommMonoid M] (g : Place Γ → M) : ∑ q ∈ Γ.actives b, g q = ∑ p, g (x.item p).p := by
  obtain ⟨j⟩ := nonempty_place G.facts.row
  rw [sum_actives G.facts.row j]
  exact sum_congr rfl fun p _ => congrArg g (R.view.2 p).1.symm
theorem scored_at {c₀} (pk : ∀ p, (x.item p).P.c = c₀) {q} (h : Γ.Active b q) (hq : L.S q ∉ G.C) :
    ∃ o, l.scored pid b x.k q = some (c₀, o) := by
  obtain ⟨p, rfl⟩ := R.slot h
  exact ⟨_, pk p ▸ R.scored p hq⟩
theorem fit {c₀} (pk : ∀ p, (x.item p).P.c = c₀) : JointTest.Fit c₀ := by
  obtain ⟨q, h, hq⟩ := exists_honest_active G.facts.row G.facts.few L b
  obtain ⟨o, e⟩ := R.scored_at pk h hq
  exact (R.legal.backed ⟨_, scored_mem e⟩).2.2.1
/-- The public test of the game passes. -/
theorem passes {c₀} (pk : ∀ p, (x.item p).P.c = c₀) {T : Tapes Γ} {y : (Place Γ → Fixed) × (Party Γ → Γ.tw.W)}
    (h : ∀ p, let z := x.item p; L.S z.p ∈ G.C →
      y.1 z.p = some (z.κ, z.π.leaf) ∧ (⟨z.κ, z.π.leaf, z.π.later⟩ : Sent).Lengths Γ.row ∧ ¬ Γ.tw.void (y.2 (L.S z.p)) ∧
      z.P = publicOf z.P.c (y.2 (L.S z.p)) z.P.sent ∧ HoldsMod Γ.row z.P (z.values T L))
    {d : Score} (win : Γ.row.InWindow (Coin.total d univ fun p => (x.item p).P.sent)) {v : ℤ}
    (hv : (v : Score) = d - ∑ p ∈ Γ.actives b,
      if L.S p ∈ G.C then (Coin.mask p (bitsAt T L pid b x.k p) : Score) else -(l.scored pid b x.k p).elim 0 (·.2)) :
    G.T.passes (G.team L b) (entries T L pid b y.1) y.2 c₀ v (proofOf T L x) := by
  have seat p := (R.view.2 p).1
  have snd p (hp : L.S (x.item p).p ∈ G.C) := cheater_sound G.facts.row G.facts.twists (R.view.2 p).2.choose_spec (h p hp).2.1
    (h p hp).2.2.1 (h p hp).2.2.2.1 (h p hp).2.2.2.2 (pk p ▸ R.fit pk)
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨q, ac, rfl⟩ := mem_team.1 (mem_inter.1 hi).1
    obtain ⟨p, rfl⟩ := R.slot ac
    have hp := (mem_inter.1 hi).2
    rw [provable, if_neg (h p hp).2.2.1, proofOf_seat G.facts.row seat, entries_place, (h p hp).1, ← pk p]
    exact (snd p hp).2
  · convert win using 1
    show ((v + ∑ j ∈ L.team b ∩ G.C, proofOf T L x j : ℤ) : Score) = _
    rw [sum_team_inter, sum_filter, Int.cast_add, hv, R.sum, R.sum, Int.cast_sum, Coin.total, sub_add, ← sum_sub_distrib, sub_eq_add_neg,
      ← sum_neg_distrib]
    refine congrArg (d + ·) (sum_congr rfl fun p _ => ?_)
    by_cases hp : L.S (x.item p).p ∈ G.C
    · rw [if_pos hp, if_pos hp, proofOf_seat G.facts.row seat, (snd p hp).1]; ring
    · rw [if_neg hp, if_neg hp, R.scored p hp]; simp
end Ready

variable (K : Link G l s u c a r) (R : Ready G l vw x pid b L) (rel : l.Releasable G.C s.tapes s.pick pid b L x)
include K R
/-- The releases so far are fewer than the responses. -/
theorem Link.release_count (no : s.locks vw = none) : c.2.1 < G.N.s := by
  have one {vw x pid b L} (R : Ready G l vw x pid b L) : ∃ j, l.Has (.respond vw j) :=
    let ⟨q, h, hq⟩ := exists_honest_active G.facts.row G.facts.few L b; ⟨q, R.all q h hq⟩
  have key (V : Finset Dig) (hV : ∀ v, v ∈ V ↔ s.locks v ≠ none) : #V < answers l := by
    have := card_le_answers (l := l) (insert vw V) fun v m => (mem_insert.1 m).elim (fun e => e ▸ one R) fun m =>
      let ⟨_, _, e, f, all⟩ := K.locks v ((hV v).1 m); one ⟨K.legal, e, f, all⟩
    rwa [card_insert_of_notMem fun m => (hV _).1 m no] at this
  exact (K.count.trans_lt (key _ fun v => mem_filter_univ v)).trans_le (le_self_add.trans K.replies)
include rel
theorem Link.release_pick : ∃ c₀, s.pick pid b x.k = some c₀ ∧ (∀ p, (x.item p).P.c = c₀) ∧
    (c.slot (number u L pid b x.k) (G.team L b)).closed = some (some c₀, True) := by
  obtain ⟨⟨j, y, m⟩, pk, -⟩ := rel
  obtain ⟨p⟩ := nonempty_slot G.facts.row
  refine ⟨_, pk p, fun q => Option.some.inj ((pk q).symm.trans (pk p)), ?_⟩
  rw [(K.slots _ _ _ _ R.layout R.block R.view.1).closed, if_pos ⟨_, _, j, y, R.place, m⟩, pk p]
theorem Link.release_allowed (no : s.locks vw = none) :
    (c.slot (number u L pid b x.k) (G.team L b)).Allows (.release (proofOf s.tapes L x)) := by
  have M := K.slots _ _ _ _ R.layout R.block R.view.1
  obtain ⟨c₀, -, pk, cl⟩ := K.release_pick R rel
  obtain ⟨-, -, ⟨d, hd, win⟩, y, hy, h⟩ := rel
  obtain ⟨v, hv, e⟩ := M.shown fun q ac hq => let ⟨_, e⟩ := R.scored_at pk ac hq; by simp [e]
  rw [Option.mem_def.1 hd] at e
  refine ⟨fun done => ?_, entries s.tapes L pid b y.1, y.2, c₀, v, by rw [M.tossed, Option.mem_def.1 hy]; rfl, cl, fun i hi => ?_, hv, ?_⟩
  · obtain ⟨vw', x', e', f', n⟩ := M.released done
    obtain ⟨z, w, e'', f'', all⟩ := K.locks vw' n
    cases e''.symm.trans e'; cases f''.symm.trans f'
    obtain ⟨q, ac, hq⟩ := exists_honest_active G.facts.row G.facts.few L b
    exact n (K.legal.respond_block R.scene e' R.place f' (R.all q ac hq) (all q ac hq) ▸ no)
  · rw [M.team] at hi
    obtain ⟨q, ac, rfl⟩ := mem_team.1 (mem_sdiff.1 hi).1
    obtain ⟨o, e⟩ := R.scored_at pk ac (mem_sdiff.1 hi).2
    rw [M.scored, e]; rfl
  · rw [M.team]; exact R.passes pk h win e
/-- The released sum gives the sum of the honest values. -/
theorem Link.release_sum : let z := c.slot (number u L pid b x.k) (G.team L b)
    modq (∑ j ∈ G.T.crew z.team, z.nonce j + JointTest.shifted ((z.closed.bind (·.1)).getD 0) G.k.2).1 +
      scale ((s.pick pid b x.k).getD 0) (G.h.shares (G.h.seen G.d) (G.team L b)) = ∑ q ∈ Γ.actives b with L.S q ∉ G.C, s.value vw q := by
  intro z
  have M : Match G l s L pid b x.k z := K.slots _ _ _ _ R.layout R.block R.view.1
  obtain ⟨c₀, p₀, pk, cl⟩ := K.release_pick R rel
  have sh := G.fits.shares (G.team L b)
  have val : ∀ q ∈ (Γ.actives b).filter (L.S · ∉ G.C), s.value vw q =
      modq (z.nonce (L.S q)).1 + scale c₀ (G.d.2 (L.S q) (L.team b)).share := fun q m => by
    have ac := mem_actives.1 (mem_filter.1 m).1; have hq := (mem_filter.1 m).2
    obtain ⟨o, e⟩ := R.scored_at pk ac hq
    obtain ⟨t, e₁, e₂, -⟩ := M.late q (scored_backed (k := x.k) K.legal (by simp [e])).2.1
    rw [K.value _ _ _ _ _ _ (R.all q ac hq) R.scene R.place, e, e₂, St.nonce, if_neg (by norm_num), e₁]; rfl
  rw [sum_congr rfl val, sum_add_distrib, ← scale_sum, ← modq_sum, p₀, show z.closed = _ from cl, M.team]
  simp only [Setting.team, sum_team_sdiff] at sh
  rw [sh, scale_add, ← modq_scale, ← add_assoc, ← modq_add]
  show modq (∑ j ∈ L.team b \ G.C, z.nonce j + _).1 + _ = _
  rw [sum_team_sdiff, Prod.fst_add, Prod.fst_sum]
  rfl
end Pingo.Game.Attempts
