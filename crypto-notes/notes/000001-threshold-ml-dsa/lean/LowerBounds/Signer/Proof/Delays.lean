import LowerBounds.Signer.Proof.Entry
/-! # Part (b): one delay for each opening -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} {R : Simplex P} {D : Design P Pay} {ω : P → D.S}

theorem st_snd (A : Adversary P Pay) (t : ℕ) (p : P) : (st R D A ω (t + 1) p).2 =
    (D.step p t (nd R D A ω (t + 1) p) (fun u a => (inbox R D A ω t p u a).2) (st R D A ω t p).2).1 := by
  rw [nd, st_succ]; rfl

theorem out_msg (A : Adversary P Pay) (t : ℕ) (p d : P) : ((out R D A ω t p).2 d).2 =
    (D.step p t (nd R D A ω (t + 1) p) (fun u a => (inbox R D A ω t p u a).2) (st R D A ω t p).2).2 d := by
  rw [nd, st_succ]; rfl

theorem inbox_msg {A : Adversary P Pay} {t : ℕ} {p : P} {u : ℕ} {a : P} {m}
    (h : (inbox R D A ω t p u a).2 = some m) : A.net u a p = t ∧ (pk R D A ω u a p).2 = some m := by
  unfold inbox arr at h
  split_ifs at h with h1 h2
  · cases h
  · exact ⟨h2, h⟩
  · cases h

variable {E : Past P} {Δ : ℕ} {hΔ : 0 < Δ} {tell : ℕ → P → P → Prop} {a : Block Pay} {l : P}

theorem instant_past (t : ℕ) (ht : t ≤ E.t + 1) :
    (∀ p, st R D (instant E Δ hΔ l tell) ω t p = st R D (E.play {l} tell) ω t p) ∧
    ∀ s < t, s < E.t → ∀ p d, pk R D (instant E Δ hΔ l tell) ω s p d = pk R D (E.play {l} tell) ω s p d :=
  same_past (fun s hs a d t _ => by simp [instant, Past.play, hs]) (fun t _ p a => by simp [instant, Past.play])
    (fun t ht p d n k => by simp [instant, Past.play, Adversary.send, ht, ht.le, not_le.2 ht]; congr) t ht

theorem instant_entry (hT : 0 < R.T) (h : Enters E R D (E.play {l} tell) ω a) :
    Entry R D (instant E Δ hΔ l tell) ω E a :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ he => .inl he.1, hT, enters_congr (instant_past _ le_rfl).1 h⟩

theorem instant_block : block E R D (instant E Δ hΔ l tell) ω a = block E R D (E.play {l} tell) ω a :=
  block_congr (instant_past _ (Nat.le_succ _)).1

theorem instant_net {u : ℕ} (hu : E.t ≤ u) (q p : P) :
    (instant (Pay := Pay) E Δ hΔ l tell).net u q p = if q = l ∨ p = l then u + 1 else u + Δ := if_neg (not_lt.2 hu)

/-- The block or one of its ancestors has a payload that carries a point of opening `k`. -/
def Tag {r : ℕ} {A : Adversary P Pay} {b : Block Pay} (O : Openings R D A ω b r) (k : ℕ) (c : Block Pay) : Prop :=
  ∃ w c' x, (Block.mk w c' x).Below c ∧ O.carries x k

theorem hops {r : ℕ} {A : Adversary P Pay} {b : Block Pay} (O : Openings R D A ω b r) (hf : 1 ≤ R.f)
    (hA : A = instant E Δ hΔ (R.lead E.v) tell) (h : Entry R D A ω E a) (hv : b.view = E.v) (t : ℕ) :
    (∀ p k, O.got (st R D A ω (t + 1) p).2 (k + 1) → E.t < t ∧ (p ≠ R.lead E.v → E.t + (k + 1) * Δ + 1 ≤ t)) ∧
    (∀ q d m k, (pk R D A ω t q d).2 = some m → O.point m (k + 1) → q ≠ R.lead E.v ∧ E.t + k * Δ + 1 ≤ t) ∧
    (∀ q d c k, c ∈ (pk R D A ω t q d).1.props → Tag O (k + 1) c → q ≠ R.lead E.v ∧ E.t + k * Δ + 1 ≤ t) ∧
    ∀ q d x c k, (x, .notarize c) ∈ (pk R D A ω t q d).1.votes ∨ (x, .finalize c) ∈ (pk R D A ω t q d).1.votes →
      Tag O (k + 1) c → E.t + (k + 1) * Δ + 1 ≤ t := by
  have bad : ∀ q, q ∈ A.bad ↔ q = R.lead E.v := fun q => by rw [hA]; exact mem_singleton
  have hb : #A.bad ≤ R.f := by rw [hA]; exact hf
  have net : ∀ u q p, E.t ≤ u → q ≠ R.lead E.v → p ≠ R.lead E.v → A.net u q p = u + Δ := fun u q p hu h1 h2 => by
    rw [hA, instant_net hu, if_neg (not_or.2 ⟨h1, h2⟩)]
  have keep : ∀ {u q d}, (q ∈ A.bad → A.keep u q d) → E.t < u → q ≠ R.lead E.v := fun {u q d} h1 h2 h3 => by
    have := h1 ((bad q).2 h3)
    rw [hA] at this
    exact absurd h2 (not_lt.2 this)
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have seen : ∀ p x c k, (x, .notarize c) ∈ (nd R D A ω (t + 1) p).seen ∨
        (x, .finalize c) ∈ (nd R D A ω (t + 1) p).seen → Tag O (k + 1) c → E.t + (k + 1) * Δ + 1 ≤ t := by
      rintro p x c k (h1 | h1) h2 <;> obtain ⟨u, q, h3, h4⟩ := seen_from h1 <;> have := A.later u q p
      · exact ((ih u (by omega)).2.2.2 q p x c k (.inl h4) h2).trans (by omega)
      · exact ((ih u (by omega)).2.2.2 q p x c k (.inr h4) h2).trans (by omega)
    have props : ∀ p x c k, (x, c) ∈ (nd R D A ω (t + 1) p).props → Tag O (k + 1) c →
        E.t < t ∧ (p ≠ R.lead E.v → E.t + (k + 1) * Δ + 1 ≤ t) := fun p x c k h1 h2 => by
      obtain ⟨u, h3, h4⟩ := props_from h1
      have := A.later u x p
      simp only at h3 h4
      obtain ⟨h5, h6⟩ := (ih u (by omega)).2.2.1 x p c k h4 h2
      refine ⟨by omega, fun hp => ?_⟩
      rw [net u x p (by omega) h5 hp] at h3
      rw [Nat.succ_mul]; omega
    have late : ∀ p, Knows (nd R D A ω (t + 1) p) b → E.t < t := fun p hk =>
      not_le.1 fun ht => h.not_knows hb (Nat.succ_le_succ ht) hv hk
    have before : ∀ p k, O.got (st R D A ω t p).2 (k + 1) →
        E.t < t ∧ (p ≠ R.lead E.v → E.t + (k + 1) * Δ + 1 ≤ t) := fun p k h1 => by
      cases t with
      | zero => exact absurd h1 (O.start _ _)
      | succ t =>
        have := (ih t (Nat.lt_succ_self _)).1 p k h1
        exact ⟨by omega, fun hp => (this.2 hp).trans (Nat.le_succ _)⟩
    have got : ∀ p k, O.got (st R D A ω (t + 1) p).2 (k + 1) →
        E.t < t ∧ (p ≠ R.lead E.v → E.t + (k + 1) * Δ + 1 ≤ t) := fun p k h1 => by
      rcases O.arrives t p _ h1 with h1 | ⟨u, q, m, _, h3, h4, h2⟩ | ⟨w, c, x, ⟨q, c', h2, h3 | h3⟩, h4⟩
      · exact before p k h1
      · have := A.later u q p
        rw [sent_eq _ _ _ _ u t (by omega)] at h4
        obtain ⟨h5, h6⟩ := (ih u (by omega)).2.1 q p m k h4 h2
        refine ⟨by omega, fun hp => ?_⟩
        rw [net u q p (by omega) h5 hp] at h3
        rw [Nat.succ_mul]; omega
      · exact props p q c' k h3 ⟨w, c, x, h2, h4⟩
      · have := seen p q c' k h3 ⟨w, c, x, h2, h4⟩
        exact ⟨by omega, fun _ => this⟩
    have makes : ∀ q k, (if k = 0 then Knows (nd R D A ω (t + 1) q) b else O.got (st R D A ω (t + 1) q).2 k) →
        E.t < t ∧ (q ≠ R.lead E.v → E.t + k * Δ + 1 ≤ t) := fun q k h1 => by
      cases k with
      | zero => have := late q h1; exact ⟨this, fun _ => by omega⟩
      | succ k => exact got q k h1
    refine ⟨got, fun q d m k h1 h2 => ?_, fun q d c k h1 ⟨w, c', x, h2, h3⟩ => ?_, fun q d x c k h1 h2 => ?_⟩
    · have h0 := makes q k (O.makes t q d k (.inl ⟨m, h1, h2⟩))
      rw [pk_msg] at h1
      split_ifs at h1 with h3
      have hq : q ≠ R.lead E.v := fun e => by
        have := h3 ((bad q).2 e)
        rw [hA] at this
        exact absurd this.1 (not_lt.2 h0.1.le)
      exact ⟨hq, h0.2 hq⟩
    · obtain ⟨h4, h5⟩ := h.pk_props.1 h1
      have h6 := (sx_propose.1 h5).2.2
      have par : ∀ {c₀ : Block Pay}, c₀ ≠ .genesis → c₀.Below (R.parent (nd R D A ω (t + 1) q)) →
          ∃ y, (y, Vote.notarize (R.parent (nd R D A ω (t + 1) q))) ∈ (nd R D A ω (t + 1) q).seen := fun h7 h8 => by
        rcases (parent_cases (R := R) (nd R D A ω (t + 1) q)).elim .inl fun e => e.2.1 with e | e
        · rw [e] at h8; exact absurd h8 h7
        · exact Quorum.exists e
      rw [h6] at h2
      rcases h2 with h2 | h2
      · have := makes q k (O.makes t q d k (.inr ⟨w, c', x, by rw [h2, ← h6]; exact h1, h3⟩))
        exact ⟨keep h4 this.1, this.2 (keep h4 this.1)⟩
      · obtain ⟨y, hy⟩ := par (by simp) h2
        have := seen q y _ k (.inl hy) ⟨w, c', x, h2, h3⟩
        rw [Nat.succ_mul] at this
        exact ⟨keep h4 (by omega), by omega⟩
    · rcases h1 with h1 | h1 <;> rcases (pk_votes R D A ω t q d _).1 h1 with ⟨h3, h4⟩ | ⟨_, h4, _⟩
      · rcases sx_votes h4 with h4 | h4
        · exact seen q x c k (.inl h4) h2
        · obtain ⟨y, hy⟩ := (kept _ q).prop c h4.2
          have := props q y c k hy h2
          exact this.2 (keep h3 this.1)
      · rw [hA] at h4; exact seen q x c k (.inl (hA ▸ h4.1)) h2
      · rcases sx_votes h4 with h4 | h4
        · exact seen q x c k (.inr h4) h2
        · obtain ⟨y, hy⟩ := Quorum.exists ((kept _ q).fin c h4.2).2.2
          exact seen q y c k (.inl hy) h2
      · rw [hA] at h4; exact seen q x c k (.inr (hA ▸ h4.1)) h2

theorem seen_instant [Fintype P] (hN : Fintype.card P = 3 * R.f + 1) (hf : 1 ≤ R.f) (h2 : 2 ≤ Δ) (hT : 3 ≤ R.T)
    {A : Adversary P Pay} (hA : A = instant E Δ hΔ (R.lead E.v) tell) (h : Entry R D A ω E a) (p : P) :
    R.Quorum (nd R D A ω (E.t + 6) p).seen (.finalize (block E R D A ω a)) := by
  set b := block E R D A ω a with hb
  set l := R.lead E.v with hl
  have bad : ∀ q, q ∈ A.bad ↔ q = l := fun q => by rw [hA]; exact mem_singleton
  have cb : #A.bad ≤ R.f := by rw [hA]; exact hf
  have net : ∀ u q p, E.t ≤ u → A.net u q p = if q = l ∨ p = l then u + 1 else u + Δ := fun u q p hu => by
    rw [hA, instant_net hu]
  have hear : ∀ t p q, p ∈ A.bad → A.hear t p q := fun _ _ _ _ => by rw [hA]; trivial
  have good : ∀ {u q d e}, q ≠ l → e ∈ (sx R D A ω u q).2.votes → e ∈ (pk R D A ω u q d).1.votes :=
    fun hq he => (pk_votes _ _ _ _ _ _ _ _).2 (.inl ⟨fun h => absurd ((bad _).1 h) hq, he⟩)
  have arrive : ∀ {u q d e}, e ∈ (pk R D A ω u q d).1.votes → e ∈ (nd R D A ω (A.net u q d + 1) d).seen :=
    fun {u q d e} he => by
      rw [seen_succ]; exact .inr ((mem_inVotes _ _ _ _).2 ⟨u, q, hear _ _ _, rfl, he⟩)
  have relay : ∀ {u e} d, E.t ≤ u → e ∈ (nd R D A ω (u + 1) l).seen → e ∈ (nd R D A ω (u + 2) d).seen :=
    fun {u e} d hu he => by
      have := arrive (u := u) (q := l) (d := d) ((pk_votes _ _ _ _ _ _ _ _).2
        (.inr ⟨(bad _).2 rfl, by rw [hA]; exact ⟨hA ▸ he, hu⟩, .inr he⟩))
      rwa [net u l d hu, if_pos (.inl rfl)] at this
  have tol : ∀ {u q e}, E.t ≤ u → q ≠ l → e ∈ (sx R D A ω u q).2.votes → e ∈ (nd R D A ω (u + 2) l).seen :=
    fun {u q e} hu hq he => by
      have := arrive (d := l) (good hq he)
      rwa [net u q l hu, if_pos (.inr rfl)] at this
  have pk0 : ∀ u ≤ E.t, ∀ q d, ∀ e ∈ (pk R D A ω u q d).1.votes, e.2.view < E.v := fun u hu q d e he => by
    rcases hu.eq_or_lt with rfl | hu
    · rcases (pk_votes _ _ _ _ _ _ _ _).1 he with ⟨_, he⟩ | ⟨_, he, _⟩
      · exact h.post_votes he
      · exact (h.votes _ _ _ _ _ he).elim (h.old_seen le_rfl) fun he => absurd he.1 (lt_irrefl _)
    · exact (h.old_pk u hu q d).2 e he
  have old2 : ∀ p, ∀ e ∈ (nd R D A ω (E.t + 2) p).seen, e.2.view < E.v := fun p e he => by
    obtain ⟨u, q, h3, h4⟩ := seen_from he
    have := A.later u q p
    exact pk0 u (by omega) q p e h4
  have old3 : ∀ p ≠ l, ∀ e ∈ (nd R D A ω (E.t + 3) p).seen, e.2.view < E.v := fun p hp e he => by
    obtain ⟨u, q, h3, h4⟩ := seen_from he
    have := A.later u q p
    rcases le_or_gt u E.t with hu | hu
    · exact pk0 u hu q p e h4
    · obtain rfl : u = E.t + 1 := by omega
      rw [net _ _ _ hu.le] at h3
      have hq : q = l := by
        by_contra hq
        rw [if_neg (not_or.2 ⟨hq, hp⟩)] at h3; omega
      rcases (pk_votes _ _ _ _ _ _ _ _).1 h4 with ⟨h5, _⟩ | ⟨_, h5, _⟩
      · have := h5 ((bad q).2 hq)
        rw [hA] at this
        exact absurd hu (not_lt.2 this)
      · rw [hA] at h5; exact old2 q e (hA ▸ h5.1)
  have stay : ∀ {t} {m : Node P Pay}, m.view = E.v → (∀ e ∈ m.seen, e.2.view < E.v) → R.enter t m = (m, ∅) :=
    fun hv hs => enter_none (fun c hc hq => let ⟨_, hq⟩ := Quorum.exists hq; absurd (hc.trans hv) (hs _ hq).ne)
      fun hq => let ⟨_, hq⟩ := Quorum.exists hq; absurd hv (hs _ hq).ne
  have n2 : ∀ p, (nd R D A ω (E.t + 2) p).view = E.v ∧ (nd R D A ω (E.t + 2) p).since = E.t ∧
      (nd R D A ω (E.t + 2) p).cast = insert (.notarize b) (nd R D A ω (E.t + 1) p).cast := fun p => by
    have s2 := old2 p
    have ex := h.ext p (show E.t < E.t + 2 by omega)
    have p2 : ∀ q c, (q, c) ∈ (nd R D A ω (E.t + 2) p).props → c.view = E.v → c = b := fun q c h3 h4 => by
      obtain ⟨u, h5, h6⟩ := props_from h3
      have := A.later u q p
      simp only at h5 h6
      rcases (show u ≤ E.t by omega).eq_or_lt with rfl | hu
      · exact ((h.post_props hN).1 (h.pk_props.1 h6).2).2
      · exact absurd h4 ((h.old_pk u hu q p).1 c h6).ne
    have p3 : (l, b) ∈ (nd R D A ω (E.t + 2) p).props := by
      rw [props_succ]
      refine .inr ((h.mem_inProps (by exact le_rfl)).2 ⟨E.t, le_rfl, hear _ _ _, ?_, fun _ => ?_, (h.post_props hN).2 ⟨rfl, rfl⟩⟩)
      · rw [net _ _ _ le_rfl, if_pos (.inl rfl)]
      · rw [hA]; exact le_rfl
    rw [seen_succ] at s2 ex
    rw [props_succ] at p2 p3
    set m := record (inProps R D A ω (E.t + 1) p) (inVotes R D A ω (E.t + 1) p) (nd R D A ω (E.t + 1) p) with hm
    have mv : m.view = E.v := h.view p
    have ms : m.since = E.t := h.since p
    have e := notarize_some (R := R) (n := m) a (D.pay l (st R D A ω E.t l).2 E.v a)
      (fun s hs => by rw [mv]; exact (h.old_cast hs).ne) (by rw [mv]; exact p3) (by rw [mv]; exact ex)
      (fun q c h3 h4 => by rw [mv] at h4 ⊢; exact p2 q c h3 h4)
    rw [nd_succ, sx, step_fst, ← hm, stay mv s2, e, timeout_none (by simp only [ms]; omega)]
    exact ⟨mv, ms, by rw [mv]; rfl⟩
  have n3 : ∀ p ≠ l, (nd R D A ω (E.t + 3) p).view = E.v ∧
      (nd R D A ω (E.t + 3) p).cast = insert (.notarize b) (nd R D A ω (E.t + 1) p).cast := fun p hp => by
    have s3 := old3 p hp
    obtain ⟨mv, ms, mc⟩ := n2 p
    rw [seen_succ] at s3
    set m := record (inProps R D A ω (E.t + 2) p) (inVotes R D A ω (E.t + 2) p) (nd R D A ω (E.t + 2) p) with hm
    rw [nd_succ, sx, step_fst, ← hm, stay (m := m) mv s3, notarize_none (n := m)
      (.inl ⟨.notarize b, by change _ ∈ (nd R D A ω (E.t + 2) p).cast; rw [mc]; exact .inl rfl, mv.symm⟩),
      timeout_none (n := m) (by change _ < (nd R D A ω (E.t + 2) p).since + _; omega)]
    exact ⟨mv, mc⟩
  have cQ : 2 * R.f + 1 ≤ #(univ.erase l) := by rw [card_erase_of_mem (mem_univ _), card_univ]; omega
  have q4 : ∀ p, R.Quorum (nd R D A ω (E.t + 4) p).seen (.notarize b) := fun p =>
    ⟨_, cQ, fun q hq => relay (u := E.t + 2) p (by omega) (tol (u := E.t + 1) (by omega) (ne_of_mem_erase hq)
      (step_posts _ _ _ _ _ _ (by change _ ∈ (sx R D A ω (E.t + 1) q).1.cast; rw [← nd_succ, (n2 q).2.2]; exact .inl rfl)
        fun hc => absurd rfl (h.old_cast hc).ne))⟩
  have h3 : ∀ p ≠ l, (p, .finalize b) ∈ (sx R D A ω (E.t + 3) p).2.votes := fun p hp => by
    obtain ⟨mv, mc⟩ := n3 p hp
    refine step_posts _ _ _ _ _ _ ?_ (by rw [mc]; exact fun hc => hc.elim nofun fun hc => absurd rfl (h.old_cast hc).ne)
    have uniq : ∀ c : Block Pay, c.view = E.v → R.Quorum (nd R D A ω (E.t + 4) p).seen (.notarize c) → c = b :=
      fun c hc hq => by
        obtain ⟨q, h4, h5⟩ := (backed hq).meet hN cb (backed (q4 p))
        obtain ⟨t, h4, h5⟩ := h4.both h5
        exact (kept t q).once _ _ h4 h5 hc
    have q := q4 p
    rw [seen_succ] at q uniq
    rw [step_fst]
    refine (timeout_keeps _ _).2.2.1 ((notarize_keeps _).2.2.1 ?_)
    rw [enter_block (n := record (inProps R D A ω (E.t + 3) p) (inVotes R D A ω (E.t + 3) p) (nd R D A ω (E.t + 3) p))
      b mv.symm q (fun c hc => uniq c (hc.trans mv)) (by
        change Vote.nullify (nd R D A ω (E.t + 3) p).view ∉ (nd R D A ω (E.t + 3) p).cast
        rw [mc, mv]; exact fun hc => hc.elim nofun fun hc => absurd rfl (h.old_cast hc).ne)]
    exact .inl rfl
  exact ⟨_, cQ, fun q hq => relay (u := E.t + 4) p (by omega)
    (tol (u := E.t + 3) (by omega) (ne_of_mem_erase hq) (h3 q (ne_of_mem_erase hq)))⟩

/-- The packets of the past arrive by some tick. -/
theorem past_bound [Fintype P] (E : Past P) : ∃ H, ∀ s < E.t, ∀ a d, E.net s a d ≤ H :=
  ⟨(range E.t ×ˢ (univ : Finset (P × P))).sup fun x => E.net x.1 x.2.1 x.2.2, fun s hs a d =>
    le_sup (f := fun x : ℕ × P × P => E.net x.1 x.2.1 x.2.2) (b := (s, a, d)) (by simpa using hs)⟩

theorem delays : Delays := by
  intro P Pay _ E R D Δ hΔ r ω tell a hN hf h2 hT hr l b A hE O
  have hA : A = instant E Δ hΔ (R.lead E.v) tell := rfl
  have h : Entry R D A ω E a := instant_entry (by omega) hE
  have hb : block E R D A ω a = b := instant_block
  have hv : b.view = E.v := rfl
  have bad : ∀ q, q ∈ A.bad ↔ q = R.lead E.v := fun q => mem_singleton
  have set : Settles R Δ A := by
    obtain ⟨H, hH⟩ := past_bound E
    refine ⟨hf, H, fun s q d => ?_⟩
    have := hH s
    simp only [A, instant]
    split_ifs with h1
    · have := this h1 q d; omega
    · omega
    · omega
  clear_value A b
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card (s := {R.lead E.v}) (t := univ)
    (by rw [card_univ, card_singleton]; omega)
  have fin := seen_instant hN hf h2 hT hA h p
  rw [hb] at fin
  refine ⟨set, ⟨b, below_refl b, p, fun e => hp (mem_singleton.2 ((bad p).1 e)), fin⟩, fun g hg t hs => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact ((hops O hf hA h hv t).1 g k (O.last _ _ hs)).2 fun e => hg ((bad g).2 e)

end LowerBounds.Signer.Lag.Proof
