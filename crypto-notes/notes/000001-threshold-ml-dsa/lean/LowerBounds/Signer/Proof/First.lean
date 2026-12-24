import LowerBounds.Signer.Proof.Early
/-! # Run 1, and the agreement of run 2 with it -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} {E : Past P} {R : Simplex P} {D : Design P Pay} {Δ : ℕ} {hΔ : 0 < Δ} {C X K : Finset P} {g : P}
  {ω : P → D.S} {a b : Block Pay}

theorem link_iff {a p : P} : Link C X a p ↔ (p ∈ C → a ∈ C) ∧ (a ∈ C → p ∈ C ∨ p ∈ X) := by
  unfold Link; split_ifs with h <;> simp [h]

/-- From tick `t₀` until finality, posts take one delay on the links of run 1, and nothing else arrives. -/
structure Flows (E : Past P) (R : Simplex P) (Δ : ℕ) (C X : Finset P) (A : Adversary P Pay) : Prop where
  pos : 0 < Δ
  T : 3 * Δ ≤ R.T
  quorum : 2 * R.f + 1 ≤ #(C ∪ X)
  disj : Disjoint C X
  out : ∀ p ∉ X, #C ≤ 2 * R.f ∧ #X ≤ 2 * R.f
  lead : ∀ p, Link C X (R.lead E.v) p ↔ p ∈ C ∨ p ∈ X
  link : ∀ u q p t, E.t ≤ u → E.t < t → t < E.t + 3 * Δ →
    ((p ∈ A.bad → A.hear t p q) ∧ A.net u q p = t ∧ (q ∈ A.bad → A.keep u q p) ↔ u + Δ = t ∧ Link C X q p)
  extra : ∀ u q p n, E.t ≤ u → A.net u q p < E.t + 3 * Δ → (A.extra u q p n).votes = ∅

theorem send_plain (A : Adversary P Pay) {t : ℕ} {p d : P} {n : Node P Pay} (k : Packet D)
    (h : A.extra t p d n = ⟨∅, ∅⟩) (h' : A.tell t p d ↔ A.keep t p d) :
    A.send D t p d n k = if A.keep t p d then k else .none D := by
  by_cases hk : A.keep t p d <;> simp [Adversary.send, h, h', hk, Packet.none]

theorem net₂ {T u t : ℕ} {q p : P} (hu : E.t ≤ u) (ht : t < E.t + T + 5 * Δ) :
    (second (Pay := Pay) E Δ hΔ T C X K g).net u q p = t ↔ u + Δ = t ∧
      ((u < E.t + 2 * Δ ∨ u < E.t + 3 * Δ ∧ p = g) ∧ Link C X q p ∨ E.t + T ≤ u ∧ (q ∉ X ∨ q ∈ K)) := by
  simp only [second, if_neg (not_lt.2 hu)]
  split_ifs with h
  · simp only [h, and_true]
  · simp only [h, and_false, iff_false]; omega

theorem net₂' {T u t : ℕ} {q p : P} (hu : u < E.t) (ht : t < E.t + T + 5 * Δ) :
    (second (Pay := Pay) E Δ hΔ T C X K g).net u q p = t ↔ E.net u q p = t ∧ (t ≤ E.t ∨ (p ∈ C → q ∈ C)) := by
  simp only [second, if_pos hu]
  split_ifs with h
  · exact (and_iff_left_of_imp fun e => e ▸ h).symm
  · exact ⟨fun e => by omega, fun e => absurd (e.1 ▸ e.2) h⟩

theorem pk₂ (hT : 3 * Δ ≤ R.T) {u : ℕ} (hu : u < E.t + 3 * Δ) (q p : P) :
    pk R D (second E Δ hΔ R.T C X K g) ω u q p = (out R D (second E Δ hΔ R.T C X K g) ω u q).2 p := by
  rw [pk_eq]
  split_ifs
  · rw [send_plain _ _ _ Iff.rfl, if_pos (show (second E Δ hΔ R.T C X K g).keep u q p from hu)]
    simp [second, show u ≠ E.t + R.T by omega, show u ≠ E.t + R.T + 2 * Δ by omega]
  · rfl

theorem pk₁ {u : ℕ} (hu : u ≠ E.t + 2 * Δ) (q p : P) : pk R D (first E Δ hΔ C X) ω u q p =
    if q ∈ C → u < E.t ∨ p ∈ C ∨ p ∈ X then (out R D (first E Δ hΔ C X) ω u q).2 p else .none D := by
  rw [pk_eq]
  by_cases h : q ∈ C
  · rw [if_pos (show q ∈ (first E Δ hΔ C X).bad from h), send_plain _ _ (by simp [first, hu]) Iff.rfl]
    by_cases hk : u < E.t ∨ p ∈ C ∨ p ∈ X
    · rw [if_pos (show (first E Δ hΔ C X).keep u q p from hk), if_pos fun _ => hk]
    · rw [if_neg (show ¬ (first E Δ hΔ C X).keep u q p from hk), if_neg fun h' => hk (h' h)]
  · rw [if_neg (show q ∉ (first E Δ hΔ C X).bad from h), if_pos fun h' => absurd h' h]

/-- Until three delays after `t₀` each party is in the same state in both runs. -/
theorem agree (hT : 3 * Δ ≤ R.T) (t : ℕ) (ht : t ≤ E.t + 3 * Δ) :
    (∀ p, st R D (second E Δ hΔ R.T C X K g) ω t p = st R D (first E Δ hΔ C X) ω t p) ∧
    ∀ s < t, ∀ p, out R D (second E Δ hΔ R.T C X K g) ω s p = out R D (first E Δ hΔ C X) ω s p := by
  induction t with
  | zero => exact ⟨fun p => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have key : ∀ p, out R D (second E Δ hΔ R.T C X K g) ω t p = out R D (first E Δ hΔ C X) ω t p := fun p => by
      have : inbox R D (second E Δ hΔ R.T C X K g) ω t p = inbox R D (first E Δ hΔ C X) ω t p := by
        funext u q
        rcases lt_or_ge u E.t with h0 | h0
        · simp only [inbox, arr, net₂' h0 (show t < E.t + R.T + 5 * Δ by omega)]
          rw [if_neg (by simp [second])]
          by_cases hu : E.net u q p = t
          · have := E.later u q p
            rw [pk₂ hT (by omega), pk₁ (by omega), ih2 u (by omega)]
            by_cases h3 : t ≤ E.t <;> by_cases h4 : p ∈ C <;> by_cases h5 : q ∈ C <;> simp [first, hu, h0, h3, h4, h5]
          · simp [first, hu, h0]
        · simp only [inbox, arr, net₂ h0 (show t < E.t + R.T + 5 * Δ by omega)]
          rw [if_neg (by simp [second])]
          have h0' : ¬ u < E.t := not_lt.2 h0
          by_cases hu : u + Δ = t
          · rw [pk₂ hT (by omega), pk₁ (by omega), ih2 u (by omega)]
            have h1 : u < E.t + 2 * Δ := by omega
            have h2 : ¬ E.t + R.T ≤ u := by omega
            have h6 : ¬ t ≤ E.t := by omega
            by_cases h3 : p ∈ C <;> by_cases h4 : q ∈ C <;> by_cases h5 : p ∈ X <;>
              simp [first, link_iff, hu, h0', h1, h2, h3, h4, h5, h6]
          · simp [first, hu, h0']
      rw [out, out, this, ih1]
    refine ⟨fun p => by rw [st_succ, st_succ, key], fun s hs p => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact ih2 s hs p
    · exact key p

theorem past₁ (t : ℕ) (ht : t ≤ E.t + 1) (p : P) : st R D (first E Δ hΔ C X) ω t p = st R D E.calm ω t p := by
  refine (same_past (fun s hs _ _ _ _ => by simp [first, Past.calm, Past.play, hs])
    (fun t ht _ _ => by simp [first, Past.calm, Past.play, ht]) (fun t ht p d n k => ?_) t ht).1 p
  rw [if_neg (show p ∉ E.calm.bad from notMem_empty p), send_plain _ _ (by simp [first, show t ≠ E.t + 2 * Δ by omega]) Iff.rfl,
    if_pos (show (first E Δ hΔ C X).keep t p d from .inl ht), ite_self]

theorem act_congr {p : P} {t : ℕ} {inb inb' : ℕ → P → Packet D} {more more' : Set (P × Vote Pay)} (s)
    (h1 : ∀ u a, (inb u a).1.props = (inb' u a).1.props) (h2 : ∀ u a, (inb u a).2 = (inb' u a).2)
    (h3 : {e | ∃ u a, e ∈ (inb u a).1.votes} ∪ more = {e | ∃ u a, e ∈ (inb' u a).1.votes} ∪ more') :
    act R D p t inb more s = act R D p t inb' more' s := by
  simp only [act, h1, h2, h3]

variable [Fintype P]

theorem run₁ {A : Adversary P Pay} (hN : Fintype.card P = 3 * R.f + 1) (h : Entry R D A ω E a) (F : Flows E R Δ C X A)
    (hb : block E R D A ω a = b) (t : ℕ) (h0 : E.t + 1 ≤ t) (ht : t ≤ E.t + 3 * Δ) :
    (∀ p, Shows E.v (nd R D A ω t p) (node₁ E R Δ C X b t p)) ∧ ∀ s < t, E.t ≤ s → ∀ p,
      (s = E.t + 2 * Δ → p ∈ X → R.lead (E.v + 1) ≠ p) → Posts E.v (sx R D A ω s p).2 (post₁ E R Δ C X b s p) := by
  have hΔ := F.pos
  induction t, h0 using Nat.le_induction with
  | base =>
    have h1 : ¬ E.t + Δ < E.t + 1 := by omega
    have h2 : ¬ E.t + 2 * Δ < E.t + 1 := by omega
    refine ⟨fun p => ⟨by simp only [h.view, node₁, h2, and_false, if_false],
      by simp only [h.since, node₁, h2, and_false, if_false],
      fun e he => iff_of_false (fun h' => absurd (h.old_props le_rfl h') (not_lt.2 he)) fun h' => h1 h'.1,
      fun e he => iff_of_false (fun h' => absurd (h.old_seen le_rfl h') (not_lt.2 he)) fun h' => h2 h'.1,
      fun s hs => iff_of_false (fun h' => absurd (h.old_cast h') (not_lt.2 hs))
        fun h' => h'.elim (fun h' => h1 h'.1) fun h' => h2 h'.1⟩, fun s h3 h4 p _ => ?_⟩
    obtain rfl : s = E.t := by omega
    exact ⟨fun c _ => by rw [h.post_props hN, hb]; exact (and_iff_right rfl).symm,
      fun e he => iff_of_false (fun h' => absurd (h.post_votes h') (not_lt.2 he))
        fun h' => h'.elim (fun h' => by have := h'.1; omega) fun h' => by have := h'.1; omega⟩
  | succ t h0 ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have key := fun p => step₁ (p := p) (t := t) (pay := D.pay p (st R D A ω t p).2) (props := inProps R D A ω t p)
      (votes := inVotes R D A ω t p) hΔ F.T F.quorum F.disj (F.out p) hb.symm h0 (by omega) (ih1 p)
      (fun ⟨q, c⟩ he => by
        rw [h.mem_inProps he]
        constructor
        · rintro ⟨u, hu, h1, h2, h3, h4⟩
          obtain ⟨h5, h6⟩ := (F.link u q p t hu h0 (by omega)).1 ⟨h1, h2, h3⟩
          obtain ⟨rfl, rfl, rfl⟩ := ((ih2 u (by omega) hu q (by omega)).props c he).1 h4
          exact ⟨h5.symm, (F.lead p).1 h6, rfl⟩
        · rintro ⟨h1, h2, h3⟩
          cases h3
          obtain ⟨h4, h5, h6⟩ := (F.link E.t _ p t le_rfl h0 (by omega)).2 ⟨h1.symm, (F.lead p).2 h2⟩
          exact ⟨E.t, le_rfl, h4, h5, h6, ((ih2 E.t h0 le_rfl _ (by omega)).props _ he).2 ⟨rfl, rfl, rfl⟩⟩)
      (fun ⟨q, s⟩ he => by
        rw [h.mem_inVotes he]
        simp only [pk_votes]
        constructor
        · rintro ⟨u, x, hu, h1, h2, ⟨h3, h4⟩ | ⟨_, h4, _⟩⟩
          · obtain ⟨h5, h6⟩ := (F.link u x p t hu h0 (by omega)).1 ⟨h1, h2, h3⟩
            rcases ((ih2 u (by omega) hu x (by omega)).votes _ he).1 h4 with ⟨rfl, h7, h8⟩ | ⟨rfl, _⟩
            · cases h8; exact ⟨by omega, rfl, h7, h6⟩
            · omega
          · rw [F.extra u x p _ hu (by omega)] at h4; exact h4.elim
        · rintro ⟨h1, rfl, h2, h3⟩
          obtain ⟨h4, h5, h6⟩ := (F.link (E.t + Δ) q p t (by omega) h0 (by omega)).2 ⟨by omega, h3⟩
          exact ⟨E.t + Δ, q, by omega, h4, h5, .inl ⟨h6,
            ((ih2 _ (by omega) (by omega) q (by omega)).votes _ he).2 (.inl ⟨rfl, h2, rfl⟩)⟩⟩)
      (by rw [← seen_succ]; exact h.ext p (by omega))
    refine ⟨fun p => by rw [nd_succ]; exact (key p).1, fun s hs h1 p => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact ih2 s hs h1 p
    · exact (key p).2

/-- The facts on counts, leaders and the past that run 1 uses. -/
structure Basic (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (C X : Finset P) (ω : P → D.S)
    (a : Block Pay) : Prop where
  N : Fintype.card P = 3 * R.f + 1
  T : 3 * Δ ≤ R.T
  f : 1 ≤ R.f
  cC : #C = R.f
  cX : #X = R.f + 1
  disj : Disjoint C X
  one : R.lead E.v ∈ C
  two : R.lead (E.v + 1) ∉ X
  enters : Enters E R D E.calm ω a

namespace Basic
variable (h : Basic E R D Δ C X ω a)
include h

theorem entry₁ : Entry R D (first E Δ hΔ C X) ω E a :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ ⟨h1, _, c, h2, h3, _⟩ => .inr ⟨by omega, by rw [h3]; exact h2.ge⟩,
    by have := h.T; omega, enters_congr (past₁ _ le_rfl) h.enters⟩

theorem entry₂ : Entry R D (second E Δ hΔ R.T C X K g) ω E a := by
  have := h.T
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ e he => .inr ?_, by omega,
    enters_congr (agree h.T _ (by omega)).1 h.entry₁.enters⟩
  rcases he.2 with ⟨h1, h2⟩ | ⟨h1, _, c, _, h2, h3 | h3⟩ <;> refine ⟨by omega, ?_⟩
  · rw [h2]; exact le_rfl
  · rw [h3]; exact (Nat.le_succ _).trans h2.ge
  · rw [h3]; exact (Nat.le_succ _).trans h2.ge

omit h [Fintype P] in
theorem block₁ : block E R D (first E Δ hΔ C X) ω a = block E R D E.calm ω a := block_congr (past₁ _ (Nat.le_succ _))

theorem block₂ : block E R D (second E Δ hΔ R.T C X K g) ω a = block E R D E.calm ω a :=
  (block_congr (agree h.T _ (by omega)).1).trans block₁

theorem flows {A : Adversary P Pay} (hΔ : 0 < Δ) (link : ∀ u q p t, E.t ≤ u → E.t < t → t < E.t + 3 * Δ →
      ((p ∈ A.bad → A.hear t p q) ∧ A.net u q p = t ∧ (q ∈ A.bad → A.keep u q p) ↔ u + Δ = t ∧ Link C X q p))
    (extra : ∀ u q p n, E.t ≤ u → A.net u q p < E.t + 3 * Δ → (A.extra u q p n).votes = ∅) : Flows E R Δ C X A :=
  ⟨hΔ, h.T, by rw [card_union_of_disjoint h.disj, h.cC, h.cX]; omega, h.disj,
    fun _ _ => by have := h.f; rw [h.cC, h.cX]; omega, fun p => by simp [Link, h.one], link, extra⟩

theorem run₁ (t : ℕ) (h0 : E.t + 1 ≤ t) (ht : t ≤ E.t + 3 * Δ) :
    (∀ p, Shows E.v (nd R D (first E Δ hΔ C X) ω t p) (node₁ E R Δ C X (block E R D E.calm ω a) t p)) ∧
    ∀ s < t, E.t ≤ s → ∀ p,
      Posts E.v (sx R D (first E Δ hΔ C X) ω s p).2 (post₁ E R Δ C X (block E R D E.calm ω a) s p) :=
  (Proof.run₁ h.N h.entry₁ (h.flows hΔ
    (fun u q p t h1 h2 _ => by
      simp only [first, link_iff, not_le.2 h2, not_lt.2 h1, false_or, if_false]; tauto)
    fun u q p n h1 h2 => by
      simp only [first, if_neg (not_lt.2 h1)] at h2
      simp [first, show u ≠ E.t + 2 * Δ by omega]) block₁ t h0 ht).imp_right
    fun h' s h1 h2 p => h' s h1 h2 p fun _ hp e => h.two (e ▸ hp)

theorem run₁' (t : ℕ) (h0 : E.t + 1 ≤ t) (ht : t ≤ E.t + 3 * Δ) :
    (∀ p, Shows E.v (nd R D (second E Δ hΔ R.T C X K g) ω t p) (node₁ E R Δ C X (block E R D E.calm ω a) t p)) ∧
    ∀ s < t, E.t ≤ s → ∀ p,
      Posts E.v (sx R D (second E Δ hΔ R.T C X K g) ω s p).2 (post₁ E R Δ C X (block E R D E.calm ω a) s p) :=
  ⟨fun p => by rw [nd, (agree h.T t ht).1]; exact (h.run₁ t h0 ht).1 p, fun s h1 h2 p => by
    rw [← out_post _ _ _ _ _ _ p, (agree h.T t ht).2 s h1, out_post]; exact (h.run₁ t h0 ht).2 s h1 h2 p⟩

end Basic

theorem seen₁ (h : Basic E R D Δ C X ω a) {t : ℕ} (ht : E.t + 3 * Δ ≤ t) {p : P} (hp : p ∈ X) :
    R.Quorum (nd R D (first E Δ hΔ C X) ω (t + 1) p).seen (.finalize (block E R D E.calm ω a)) := by
  have hpC : p ∉ C := fun hc => disjoint_left.1 h.disj hc hp
  refine ⟨C ∪ X, by rw [card_union_of_disjoint h.disj, h.cC, h.cX]; omega,
    fun q hq => (seen_iff _ _ _ _ _ _ _).2 ⟨E.t + 3 * Δ, by omega, (mem_inVotes _ _ _ _).2
      ⟨E.t + 2 * Δ, q, fun hc => absurd hc hpC, by simp only [first]; rw [if_neg (by omega)]; omega,
        (pk_votes _ _ _ _ _ _ _ _).2 ?_⟩⟩⟩
  rcases mem_union.1 hq with hq | hq
  · exact .inr ⟨hq, ⟨rfl, rfl, _, rfl, rfl, (((h.run₁ (E.t + 2 * Δ + 1) (by omega) (by omega)).1 q).cast
      (.notarize _) le_rfl).2 (.inl ⟨by omega, .inl hq, rfl⟩)⟩, .inl hq⟩
  · exact .inl ⟨fun _ => .inr (.inr hp), (((h.run₁ (E.t + 3 * Δ) (by omega) le_rfl).2 _ (by omega) (by omega) q).votes
      (q, .finalize _) le_rfl).2 (.inr ⟨rfl, hq, .inr rfl⟩)⟩

theorem final₁ (h : Basic E R D Δ C X ω a) (t : ℕ) :
    Final R D (first E Δ hΔ C X) ω t (block E R D E.calm ω a) ↔ E.t + 3 * Δ ≤ t := by
  rw [final_iff]
  constructor
  · rintro ⟨c, hc, p, _, hq⟩
    by_contra ht
    have hb : #(first (Pay := Pay) E Δ hΔ C X).bad ≤ R.f := h.cC.le
    obtain ⟨_, _, hq'⟩ := (backed hq).one hb
    have hv : E.v ≤ c.view := below_view hb c hq'.fin.1 hc
    obtain ⟨q, hq⟩ := Quorum.exists hq
    replace hq := seen_mono R D _ ω p (show t + 1 ≤ E.t + 3 * Δ by omega) hq
    cases ((((h.run₁ _ (by omega) le_rfl).1 p).seen (q, .finalize c) hv).1 hq).2.1
  · intro ht
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #X by rw [h.cX]; omega)
    exact ⟨_, below_refl _, p, fun hc => disjoint_left.1 h.disj hc hp, seen₁ h ht hp⟩

/-- Until four delays after `t₀` the copy of `g` in run 2 follows `g` in run 1. -/
theorem follows (h : Basic E R D Δ C X ω a) (hg : g ∉ C) (t : ℕ) (ht : t ≤ E.t + 4 * Δ) :
    cp R D (second E Δ hΔ R.T C X K g) ω t g = st R D (first E Δ hΔ C X) ω t g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hT := h.T
    rw [cp_succ, st_succ, out, ih (by omega)]
    have key : ∀ u q, inbox R D (first E Δ hΔ C X) ω t g u q =
        (⟨(arr R D (second E Δ hΔ R.T C X K g) ω t g u q).1.props,
          (arr R D (second E Δ hΔ R.T C X K g) ω t g u q).1.votes ∪
            {e | t = E.t + 3 * Δ ∧ u = E.t + 2 * Δ ∧ q ∈ C ∧ e = (q, .finalize (block E R D E.calm ω a))}⟩,
          (arr R D (second E Δ hΔ R.T C X K g) ω t g u q).2) := fun u q => by
      rcases lt_or_ge u E.t with h0 | h0
      · simp only [inbox, arr, net₂' h0 (show t < E.t + R.T + 5 * Δ by omega)]
        rw [if_neg (by simp [first, hg]), pk₂ hT (by omega), (agree hT _ le_rfl).2 u (by omega), pk₁ (by omega)]
        simp [first, h0, hg, show u ≠ E.t + 2 * Δ by omega]
      simp only [inbox, arr, net₂ h0 (show t < E.t + R.T + 5 * Δ by omega)]
      rw [if_neg (by simp [first, hg])]
      have h0' : ¬ u < E.t := not_lt.2 h0
      by_cases hu : u + Δ = t
      · have h1 : u < E.t + 3 * Δ := by omega
        have h2 : ¬ E.t + R.T ≤ u := by omega
        rw [if_pos (show (first E Δ hΔ C X).net u q g = t from (if_neg h0').trans hu), pk₂ hT h1,
          (agree hT _ le_rfl).2 u h1, pk_eq]
        by_cases hq : q ∈ C
        · rw [if_pos (show q ∈ (first E Δ hΔ C X).bad from hq), ← st_succ]
          change Adversary.send _ _ _ _ _ (nd R D (first E Δ hΔ C X) ω (u + 1) q) _ = _
          have hc := ((h.run₁ (hΔ := hΔ) (u + 1) (by omega) (by omega)).1 q).cast
          generalize nd R D (first E Δ hΔ C X) ω (u + 1) q = n at hc
          have ex : {e ∈ ((first E Δ hΔ C X).extra u q g n).votes |
              e.1 ∈ (first (Pay := Pay) E Δ hΔ C X).bad ∨ e ∈ n.seen} =
              {e | t = E.t + 3 * Δ ∧ u = E.t + 2 * Δ ∧ q ∈ C ∧ e = (q, .finalize (block E R D E.calm ω a))} := by
            ext ⟨x, s⟩
            constructor
            · rintro ⟨⟨h3, rfl, c, hv, rfl, h4⟩, _⟩
              rcases (hc (.notarize c) hv.ge).1 h4 with h4 | h4
              · cases h4.2.2; exact ⟨by omega, h3, hq, rfl⟩
              · cases h4.2.2
            · rintro ⟨_, h3, _, h4⟩
              cases h4
              exact ⟨⟨h3, rfl, _, rfl, rfl, (hc (.notarize _) le_rfl).2 (.inl ⟨by omega, .inl hq, rfl⟩)⟩, .inl hq⟩
          simp only [Adversary.send, ex]
          by_cases hX : g ∈ X <;> simp [first, link_iff, hu, h0', h1, h2, hq, hg, hX, Packet.none]
        · simp [first, link_iff, hu, h1, hq, hg]
      · have : ¬ (t = E.t + 3 * Δ ∧ u = E.t + 2 * Δ) := by omega
        simp [first, hu, h0', Packet.none, ← and_assoc, this]
    refine congrArg Prod.fst (act_congr _ (fun u q => by rw [key]) (fun u q => by rw [key]) ?_)
    ext ⟨q, s⟩
    simp only [key, Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false, exists_or]
    have hs := ((h.run₁ (hΔ := hΔ) (E.t + 3 * Δ) (by omega) le_rfl).1 g).seen
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨rfl, hq, x, c, hv, rfl, hc⟩
      cases ((hs (x, .notarize c) hv.ge).1 hc).2.1
      exact ⟨_, q, rfl, rfl, hq, rfl⟩
    · rintro ⟨u, x, rfl, rfl, hx, h3⟩
      cases h3
      obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #X by rw [h.cX]; omega)
      exact ⟨rfl, hx, y, _, rfl, rfl, (hs (y, .notarize _) le_rfl).2 ⟨by omega, rfl, .inr hy,
        link_iff.2 ⟨fun hc => absurd hc hg, fun hc => absurd hy (disjoint_left.1 h.disj hc)⟩⟩⟩

end LowerBounds.Signer.Lag.Proof
