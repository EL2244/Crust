import LowerBounds.Signer.Proof.Steps
import LowerBounds.Signer.Proof.Safety
import LowerBounds.Signer.Statement.Lag
/-! # The start of the attack

When all parties enter view `v` in tick `t₀`, all that was sent before speaks of earlier views, and the parent stays
the highest notarized block of these views. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} {R : Simplex P} {D : Design P Pay} {A : Adversary P Pay} {ω : P → D.S}

theorem view_mono (p : P) {t t' : ℕ} (h : t ≤ t') : (nd R D A ω t p).view ≤ (nd R D A ω t' p).view := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [nd_succ]; exact ih.trans (step_view_le _ _ _ _ _ _)

theorem since_le (p : P) (t : ℕ) : (nd R D A ω (t + 1) p).since ≤ t := by
  induction t with
  | zero =>
    rw [nd_succ, sx, step_since]
    rcases enter_view (R := R) 0 _ with h | h
    · exact h.2.1.le
    · rw [h]; exact le_rfl
  | succ t ih =>
    rw [nd_succ, sx, step_since]
    rcases enter_view (R := R) (t + 1) _ with h | h
    · exact h.2.1.le
    · rw [h]; exact ih.trans (Nat.le_succ _)

/-- No vote is cast in a view that the party has left. -/
theorem cast_old {p : P} {t t' : ℕ} (h : t ≤ t') {s} (hs : s ∈ (nd R D A ω t' p).cast)
    (hv : s.view < (nd R D A ω t p).view) : s ∈ (nd R D A ω t p).cast := by
  induction h with
  | refl => exact hs
  | step h ih =>
    rw [nd_succ] at hs
    exact ih ((step_new _ _ _ _ _ _ hs).resolve_right (not_le.2 (hv.trans_le (view_mono p h))))

theorem seen_from {t : ℕ} {p : P} {e} (he : e ∈ (nd R D A ω t p).seen) :
    ∃ u a, A.net u a p < t ∧ e ∈ (pk R D A ω u a p).1.votes := by
  obtain ⟨v, hv, he⟩ := (seen_iff R D A ω _ _ _).1 he
  obtain ⟨u, a, _, hn, he⟩ := (mem_inVotes R D A ω).1 he
  exact ⟨u, a, by omega, he⟩

theorem props_from {t : ℕ} {p : P} {e} (he : e ∈ (nd R D A ω t p).props) :
    ∃ u, A.net u e.1 p < t ∧ e.2 ∈ (pk R D A ω u e.1 p).1.props := by
  obtain ⟨v, hv, he⟩ := (props_iff R D A ω _ _ _).1 he
  obtain ⟨u, _, hn, he⟩ := (mem_inProps R D A ω).1 he
  exact ⟨u, by omega, he⟩

theorem sx_propose {t : ℕ} {p : P} {c} : c ∈ (sx R D A ω t p).2.props ↔
    R.lead (nd R D A ω (t + 1) p).view = p ∧ (nd R D A ω (t + 1) p).since = t ∧
      c = .mk (nd R D A ω (t + 1) p).view (R.parent (nd R D A ω (t + 1) p))
        (D.pay p (st R D A ω t p).2 (nd R D A ω (t + 1) p).view (R.parent (nd R D A ω (t + 1) p))) := by
  rw [nd_succ]; exact step_propose _ _ _ _ _ _ _

theorem sx_votes {t : ℕ} {p : P} {e} (h : e ∈ (sx R D A ω t p).2.votes) :
    e ∈ (nd R D A ω (t + 1) p).seen ∨ e.1 = p ∧ e.2 ∈ (nd R D A ω (t + 1) p).cast := by
  rw [nd_succ]; exact step_votes _ _ _ _ _ _ h

/-- The views rise along the ancestors of a notarized block. -/
theorem below_view (hb : #A.bad ≤ R.f) {b : Block Pay} :
    ∀ c, Backed R D A ω (.notarize c) → b.Below c → b.view ≤ c.view := by
  intro c
  induction c with
  | genesis => intro _ h; obtain rfl : b = .genesis := h; exact le_rfl
  | mk w a x ih =>
    rintro h (rfl | h')
    · exact le_rfl
    · obtain ⟨q, _, t, hq⟩ := h.one hb
      obtain ⟨_, _, _, he, e⟩ := (kept t q).valid _ hq
      cases he
      rcases e.2.1 with rfl | hq
      · obtain rfl : b = .genesis := h'; exact Nat.zero_le _
      · exact (ih (backed hq) h').trans e.1.le

theorem below_extends (hb : #A.bad ≤ R.f) {b c : Block Pay} {t w : ℕ} {q : P}
    (h : R.Extends (nd R D A ω t q).seen w c) (h' : b.Below c) : b.view < w := by
  rcases h.2.1 with rfl | hq
  · obtain rfl : b = .genesis := h'; exact h.1
  · exact (below_view hb c (backed hq) h').trans_lt h.1

/-- Two adversaries that act alike before tick `t₀` give the same states at its end. -/
theorem same_past {A' : Adversary P Pay} {t₀ : ℕ}
    (h1 : ∀ s < t₀, ∀ a d, ∀ t ≤ t₀, A.net s a d = t ↔ A'.net s a d = t)
    (h2 : ∀ t ≤ t₀, ∀ p a, (p ∈ A.bad ∧ ¬ A.hear t p a) ↔ (p ∈ A'.bad ∧ ¬ A'.hear t p a))
    (h3 : ∀ t < t₀, ∀ p d n k, (if p ∈ A.bad then A.send D t p d n k else k) =
      if p ∈ A'.bad then A'.send D t p d n k else k) (t : ℕ) (ht : t ≤ t₀ + 1) :
    (∀ p, st R D A ω t p = st R D A' ω t p) ∧ ∀ s < t, s < t₀ → ∀ p d, pk R D A ω s p d = pk R D A' ω s p d := by
  induction t with
  | zero => exact ⟨fun p => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have key : ∀ p, out R D A ω t p = out R D A' ω t p := fun p => by
      have : inbox R D A ω t p = inbox R D A' ω t p := by
        funext u a
        simp only [inbox, arr, h2 t (by omega) p a]
        by_cases hu : u < t
        · simp only [h1 u (by omega) a p t (by omega), ih2 u hu (by omega)]
        · have := A.later u a p
          have := A'.later u a p
          rw [if_neg (show A.net u a p ≠ t by omega), if_neg (show A'.net u a p ≠ t by omega)]
      rw [out, out, this, ih1]
    refine ⟨fun p => by rw [st_succ, st_succ, key], fun s hs h0 p d => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact ih2 s hs h0 p d
    · rw [pk_eq, pk_eq, key, h3 s h0]

variable {E : Past P} {a : Block Pay}

variable (E R D A ω a) in
/-- The facts on the start of the attack: the adversary adds no proposal, and adds new votes only after tick `t₀` and
on views from `v` on. -/
structure Entry : Prop where
  props : ∀ t p d n, (A.extra t p d n).props = ∅
  votes : ∀ t p d n e, e ∈ (A.extra t p d n).votes → e ∈ n.seen ∨ E.t < t ∧ E.v ≤ e.2.view
  T : 0 < R.T
  enters : Enters E R D A ω a

theorem enters_congr {A' : Adversary P Pay} (h : ∀ p, st R D A ω (E.t + 1) p = st R D A' ω (E.t + 1) p)
    (h' : Enters E R D A' ω a) : Enters E R D A ω a := by
  have : state R D A ω E.t = state R D A' ω E.t := funext h
  unfold Enters at h' ⊢
  rw [this]; exact h'

theorem block_congr {A' : Adversary P Pay} (h : ∀ p, st R D A ω E.t p = st R D A' ω E.t p) :
    block E R D A ω a = block E R D A' ω a :=
  congrArg (fun s : Node P Pay × D.S => Block.mk E.v a (D.pay (R.lead E.v) s.2 E.v a)) (h _)

theorem block_view : (block E R D A ω a).view = E.v := rfl

namespace Entry
variable (h : Entry R D A ω E a)
include h

theorem view (p : P) : (nd R D A ω (E.t + 1) p).view = E.v := (h.enters.1 p).1
theorem since (p : P) : (nd R D A ω (E.t + 1) p).since = E.t := (h.enters.1 p).2.1
theorem ext (p : P) {t : ℕ} (ht : E.t < t) : R.Extends (nd R D A ω t p).seen E.v a :=
  Extends.mono (seen_mono R D A ω p ht) (h.enters.1 p).2.2
theorem lt : ∀ _ : P, a.view < E.v := fun p => (h.enters.1 p).2.2.1

theorem pk_props {t : ℕ} {p d : P} {c} : c ∈ (pk R D A ω t p d).1.props ↔
    (p ∈ A.bad → A.keep t p d) ∧ c ∈ (sx R D A ω t p).2.props := by
  rw [Proof.pk_props, h.props]; simp

theorem view_lt {s : ℕ} (hs : s < E.t) (p : P) : (nd R D A ω (s + 1) p).view < E.v := by
  refine (view_mono p (show s + 1 ≤ E.t from hs)).trans_lt ?_
  have h1 := h.view p
  have h2 := h.since p
  rw [nd_succ, sx, step_view] at h1
  rw [nd_succ, sx, step_since] at h2
  rcases enter_view (R := R) E.t (record (inProps R D A ω E.t p) (inVotes R D A ω E.t p) (nd R D A ω E.t p)) with e | e
  · rw [← h1, e.1]; exact Nat.lt_succ_self _
  · rw [e] at h2
    have h3 := since_le (R := R) (D := D) (A := A) (ω := ω) p (E.t - 1)
    rw [show E.t - 1 + 1 = E.t by omega] at h3
    have h4 : (nd R D A ω E.t p).since = E.t := h2
    omega

/-- The packets of the past speak of earlier views. -/
theorem old_pk (s : ℕ) (hs : s < E.t) : ∀ q d, (∀ c ∈ (pk R D A ω s q d).1.props, c.view < E.v) ∧
    ∀ e ∈ (pk R D A ω s q d).1.votes, e.2.view < E.v := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro q d
    have seen : ∀ e ∈ (nd R D A ω (s + 1) q).seen, e.2.view < E.v := fun e he => by
      obtain ⟨u, x, h1, h2⟩ := seen_from he
      have := A.later u x q
      exact (ih u (by omega) (by omega) x q).2 e h2
    refine ⟨fun c hc => ?_, fun e he => ?_⟩
    · rw [(sx_propose.1 (h.pk_props.1 hc).2).2.2]; exact h.view_lt hs q
    · rcases (pk_votes R D A ω s q d e).1 he with ⟨_, he⟩ | ⟨_, he, _⟩
      · exact (sx_votes he).elim (seen e) fun he => ((kept _ q).view _ he.2).trans_lt (h.view_lt hs q)
      · exact (h.votes _ _ _ _ _ he).elim (seen e) fun he => by omega

theorem old_seen {t : ℕ} (ht : t ≤ E.t + 1) {p : P} {e} (he : e ∈ (nd R D A ω t p).seen) : e.2.view < E.v := by
  obtain ⟨u, x, h1, h2⟩ := seen_from he
  have := A.later u x p
  exact (h.old_pk u (by omega) x p).2 e h2

theorem old_props {t : ℕ} (ht : t ≤ E.t + 1) {p : P} {e} (he : e ∈ (nd R D A ω t p).props) : e.2.view < E.v := by
  obtain ⟨u, h1, h2⟩ := props_from he
  have := A.later u e.1 p
  exact (h.old_pk u (by omega) _ p).1 _ h2

theorem old_cast {p : P} {s} (hs : s ∈ (nd R D A ω (E.t + 1) p).cast) : s.view < E.v := by
  have h1 := h.view p
  have h2 := h.since p
  have h3 : ∀ e ∈ (nd R D A ω (E.t + 1) p).props, e.2.view < E.v := fun e he => h.old_props le_rfl he
  rw [nd_succ, sx, step_view] at h1
  rw [nd_succ, sx, step_since] at h2
  rw [nd_succ, sx, step_props] at h3
  rw [nd_succ, sx, step_fst, notarize_none (.inr fun q c hc => by
    rw [(enter_keeps _ _).2.1] at hc; rw [h1]; exact (h3 _ hc).ne), timeout_none (by have := h.T; omega)] at hs
  rcases enter_view (R := R) E.t (record (inProps R D A ω E.t p) (inVotes R D A ω E.t p) (nd R D A ω E.t p)) with e | e
  · rw [← h1, e.1]
    exact Nat.lt_succ_of_le ((e.2.2 s hs).elim ((kept E.t p).view s) le_of_eq)
  · rw [e] at h2 hs
    rcases Nat.eq_zero_or_pos E.t with h0 | h0
    · rw [h0] at hs; exact hs.elim
    · have h3 := since_le (R := R) (D := D) (A := A) (ω := ω) p (E.t - 1)
      rw [show E.t - 1 + 1 = E.t by omega] at h3
      have h4 : (nd R D A ω E.t p).since = E.t := h2
      omega

/-- A vote of an earlier view was cast by the code of its voter by tick `t₀`. -/
theorem old_vote {t : ℕ} {p : P} {e} (he : e ∈ (nd R D A ω t p).seen) (hv : e.2.view < E.v) :
    e.2 ∈ (nd R D A ω (E.t + 1) e.1).cast := by
  have key : ∀ s q d, e ∈ (pk R D A ω s q d).1.votes → e.2 ∈ (nd R D A ω (E.t + 1) e.1).cast := fun s => by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro q d he
      have seen : e ∈ (nd R D A ω (s + 1) q).seen → e.2 ∈ (nd R D A ω (E.t + 1) e.1).cast := fun he => by
        obtain ⟨u, x, h1, h2⟩ := seen_from he
        have := A.later u x q
        exact ih u (by omega) x q h2
      rcases (pk_votes R D A ω s q d e).1 he with ⟨_, he⟩ | ⟨_, he, _⟩
      · refine (sx_votes he).elim seen fun he => ?_
        rw [he.1]
        rcases le_total (s + 1) (E.t + 1) with hs | hs
        · exact cast_mono R D A ω q hs he.2
        · exact cast_old hs he.2 (by rwa [h.view])
      · exact (h.votes _ _ _ _ _ he).elim seen fun he => by omega
  obtain ⟨u, x, _, h2⟩ := seen_from he
  exact key u x p h2

/-- The parent stays the highest notarized block of the earlier views. -/
theorem high [Fintype P] (hN : Fintype.card P = 3 * R.f + 1) {t : ℕ} {p : P} {c : Block Pay} (hv : c.view < E.v)
    (hc : c = .genesis ∨ R.Quorum (nd R D A ω t p).seen (.notarize c)) : c = a ∨ c.view < a.view := by
  have cast : ∀ {t} {c : Block Pay}, c.view < E.v → R.Quorum (nd R D A ω t p).seen (.notarize c) →
      R.Quorum {e | e.2 ∈ (nd R D A ω (E.t + 1) e.1).cast} (.notarize c) :=
    fun hv ⟨Q, cQ, hQ⟩ => ⟨Q, cQ, fun q hq => h.old_vote (hQ q hq) hv⟩
  have pos : ∀ {c : Block Pay}, R.Quorum {e | e.2 ∈ (nd R D A ω (E.t + 1) e.1).cast} (.notarize c) → 0 < c.view :=
    fun hq => by
      obtain ⟨q, hq⟩ := Quorum.exists hq
      obtain ⟨w, a, x, rfl, e⟩ := (kept _ q).valid _ hq
      exact Nat.zero_lt_of_lt e.1
  have ha := (h.ext p (Nat.lt_succ_self _)).2.1.imp_right (cast (h.lt p))
  rcases hc with rfl | hc
  · exact ha.imp Eq.symm pos
  · have hc := cast hv hc
    refine (h.enters.2 c hv hc).eq_or_lt.imp_left fun e => ?_
    rcases ha with rfl | ⟨Q, cQ, hQ⟩
    · exact absurd e (pos hc).ne'
    · obtain ⟨Q', cQ', hQ'⟩ := hc
      have h1 := card_union_add_card_inter Q Q'
      have h2 := card_le_univ (Q ∪ Q')
      obtain ⟨q, hq⟩ := card_pos.1 (show 0 < #(Q ∩ Q') by omega)
      exact (kept _ q).once _ _ (hQ' q (mem_inter.1 hq).2) (hQ q (mem_inter.1 hq).1) e

/-- The proposal of tick `t₀`. -/
theorem post_props [Fintype P] (hN : Fintype.card P = 3 * R.f + 1) {p : P} {c} :
    c ∈ (sx R D A ω E.t p).2.props ↔ p = R.lead E.v ∧ c = block E R D A ω a := by
  have par : R.parent (nd R D A ω (E.t + 1) p) = a :=
    parent_eq (by rw [h.view]; exact h.ext p (Nat.lt_succ_self _)) fun c hc => h.high hN (h.view p ▸ hc.1) hc.2.1
  rw [sx_propose, par, h.view, h.since]
  constructor
  · rintro ⟨rfl, _, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem post_votes {p : P} {e} (he : e ∈ (sx R D A ω E.t p).2.votes) : e.2.view < E.v :=
  (sx_votes he).elim (h.old_seen le_rfl) fun he => h.old_cast he.2

theorem mem_inVotes {t : ℕ} {p : P} {e : P × Vote Pay} (hv : E.v ≤ e.2.view) : e ∈ inVotes R D A ω t p ↔
    ∃ u q, E.t ≤ u ∧ (p ∈ A.bad → A.hear t p q) ∧ A.net u q p = t ∧ e ∈ (pk R D A ω u q p).1.votes := by
  rw [Proof.mem_inVotes]
  exact exists₂_congr fun u q => (and_iff_right_of_imp fun he =>
    not_lt.1 fun hu => absurd ((h.old_pk u hu q p).2 e he.2.2) (not_lt.2 hv)).symm

theorem mem_inProps {t : ℕ} {p : P} {e : P × Block Pay} (hv : E.v ≤ e.2.view) : e ∈ inProps R D A ω t p ↔
    ∃ u, E.t ≤ u ∧ (p ∈ A.bad → A.hear t p e.1) ∧ A.net u e.1 p = t ∧ (e.1 ∈ A.bad → A.keep u e.1 p) ∧
      e.2 ∈ (sx R D A ω u e.1).2.props := by
  rw [Proof.mem_inProps]
  simp only [← h.pk_props]
  exact exists_congr fun u => (and_iff_right_of_imp fun he =>
    not_lt.1 fun hu => absurd ((h.old_pk u hu _ p).1 _ he.2.2) (not_lt.2 hv)).symm

/-- At the end of tick `t₀` no party has received a block of view `v` or a descendant of one. -/
theorem not_knows (hb : #A.bad ≤ R.f) {t : ℕ} (ht : t ≤ E.t + 1) {p : P} {b : Block Pay} (hv : b.view = E.v) :
    ¬ Knows (nd R D A ω t p) b := by
  rintro ⟨q, c, hc, h1 | h1 | h1⟩
  · have h2 := h.old_props ht h1
    obtain ⟨u, _, h3⟩ := props_from h1
    rw [(sx_propose.1 (h.pk_props.1 h3).2).2.2] at h2
    have h4 : c = _ := (sx_propose.1 (h.pk_props.1 h3).2).2.2
    rw [h4] at hc
    rcases hc with rfl | hc
    · exact absurd hv h2.ne
    · rcases parent_cases (R := R) (nd R D A ω (u + 1) q) with e | e
      · rw [e] at hc
        obtain rfl : b = .genesis := hc
        have := h.lt p
        simp only [Block.view] at hv; omega
      · have := below_extends hb e hc
        simp only [Block.view] at h2; omega
  · have h2 := h.old_seen ht h1
    obtain ⟨w, c', x, rfl, e⟩ := (kept _ q).valid _ (h.old_vote h1 h2)
    rcases hc with rfl | hc
    · exact absurd hv h2.ne
    · have := below_extends hb e hc
      simp only [Vote.view, Block.view] at h2; omega
  · have h2 := h.old_seen ht h1
    have := below_view hb c (backed ((kept _ q).fin _ (h.old_vote h1 h2)).2.2) hc
    simp only [Vote.view] at h2; omega

end Entry

end LowerBounds.Signer.Lag.Proof
