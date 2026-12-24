import LowerBounds.Signer.Proof.Late
/-! # Timeouts

The bound of one delay needs its premise on the timeout: if the timer fires at once, each party votes to nullify its
view before it can vote to finalize. And the attacks may start after a view that timed out. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Witness
open Classical Finset Proof

variable {P Pay : Type}

theorem step_inv {R : Simplex P} (hT : R.T = 0) (t : ℕ) (n : Node P Pay) (props : Set (P × Block Pay))
    (votes : Set (P × Vote Pay)) (h1 : ∀ b, Vote.finalize b ∉ n.cast)
    (h2 : Vote.nullify n.view ∈ n.cast ∨ ¬ ∃ b, R.Quorum (n.seen ∪ votes) (.notarize b)) (h3 : n.since ≤ t) :
    let m := R.timeout t (R.notarize (R.enter t (record props votes n)).1)
    (∀ b, Vote.finalize b ∉ m.cast) ∧ Vote.nullify m.view ∈ m.cast ∧ m.since ≤ t := by
  intro m
  have he : (∀ b, Vote.finalize b ∉ (R.enter t (record props votes n)).1.cast) ∧
      (R.enter t (record props votes n)).1.since ≤ t := by
    rcases enter_cases (R := R) t (record props votes n) with ⟨b, _, q, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
    · refine ⟨fun b' hb' => ?_, le_rfl⟩
      rcases hb' with hb' | ⟨hb', hn⟩
      · exact h1 b' hb'
      · rcases h2 with h2 | h2
        · exact hn h2
        · exact h2 ⟨b, q⟩
    · exact ⟨h1, le_rfl⟩
    · exact ⟨h1, h3⟩
  have hn : (∀ b, Vote.finalize b ∉ (R.notarize (R.enter t (record props votes n)).1).cast) ∧
      (R.notarize (R.enter t (record props votes n)).1).since ≤ t := by
    rcases notarize_cases (R := R) (R.enter t (record props votes n)).1 with ⟨_, b, _, _, h⟩ | ⟨_, h⟩ <;> rw [h]
    · refine ⟨fun b' hb' => ?_, he.2⟩
      rcases hb' with hb' | hb'
      · cases hb'
      · exact he.1 b' hb'
    · exact he
  have ht : (R.notarize (R.enter t (record props votes n)).1).since + R.T ≤ t := by rw [hT]; exact hn.2
  simp only [m]
  unfold Simplex.timeout
  rw [if_pos ht]
  refine ⟨fun b hb => ?_, Set.mem_insert _ _, hn.2⟩
  rcases hb with hb | hb
  · cases hb
  · exact hn.1 b hb

theorem inv {R : Simplex P} (hT : R.T = 0) {D : Design P Pay} {A : Adversary P Pay} {ω : P → D.S} :
    ∀ t p, (∀ b, Vote.finalize b ∉ (nd R D A ω (t + 1) p).cast) ∧
      Vote.nullify (nd R D A ω (t + 1) p).view ∈ (nd R D A ω (t + 1) p).cast ∧ (nd R D A ω (t + 1) p).since ≤ t := by
  intro t
  induction t with
  | zero =>
    intro p
    rw [nd_succ, sx, step_fst]
    refine step_inv hT 0 _ _ _ (by simp [nd_zero, Node.start]) (.inr ?_) (by simp [nd_zero, Node.start])
    rintro ⟨b, Q, c, hQ⟩
    have hQ0 : Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases hQ q hq with h | h
      · simp [nd_zero, Node.start] at h
      · obtain ⟨u, a, _, hnet, _⟩ := (mem_inVotes R D A ω).1 h
        have := A.later u a p
        omega
    subst hQ0
    simp at c
  | succ t ih =>
    intro p
    rw [nd_succ R D A ω (t + 1), sx, step_fst]
    exact step_inv hT (t + 1) _ _ _ (ih p).1 (.inl (ih p).2.1) (by have := (ih p).2.2; omega)

theorem no_final {R : Simplex P} (hT : R.T = 0) {D : Design P Pay} {A : Adversary P Pay} {ω : P → D.S}
    (hb : #A.bad ≤ R.f) (t : ℕ) (b : Block Pay) : ¬ Final R D A ω t b := by
  rintro ⟨b', _, p, _, q⟩
  obtain ⟨x, _, t', h⟩ := (backed q).one hb
  cases t' with
  | zero => simp [nd_zero, Node.start] at h
  | succ s => exact (inv hT s x).1 b' h

/-- A signer that never holds a signature. -/
def silent (P : Type) : Design P Unit where
  S := Unit
  M := Unit
  pay _ _ _ _ := ()
  step _ _ _ _ s := (s, fun _ => none)
  holds _ _ := False

/-- All parties enter view 1 in tick 0 on genesis. -/
theorem enters_start {R : Simplex P} {D : Design P Pay} {A : Adversary P Pay} {ω : P → D.S} {E : Past P}
    (ht : E.t = 0) (hv : E.v = 1) : Enters E R D A ω .genesis := by
  refine ⟨fun p => ?_, fun c hc _ => by rw [hv] at hc; simp only [Block.view] at hc ⊢; omega⟩
  have hs : ∀ e, e ∉ (nd R D A ω 1 p).seen := fun e he => by
    obtain ⟨u, a, h, _⟩ := seen_from he
    have := A.later u a p
    omega
  rw [seen_succ] at hs
  have e : R.enter 0 (record (inProps R D A ω 0 p) (inVotes R D A ω 0 p) (nd R D A ω 0 p)) = (_, ∅) :=
    enter_none (fun _ _ h => let ⟨_, h⟩ := Quorum.exists h; hs _ h) fun h => let ⟨_, h⟩ := Quorum.exists h; hs _ h
  rw [ht, hv]
  refine ⟨?_, ?_, extends_one _⟩
  · change (nd R D A ω 1 p).view = 1
    rw [nd_succ, sx, step_view, e]; rfl
  · change (nd R D A ω 1 p).since = 0
    rw [nd_succ, sx, step_since, e]; rfl

/-- Control: if the timer fires at once nothing is final. So all parties enter view 1, and a signer that never signs is
safe under each adversary and has no lag, whichever blocks are due. -/
theorem silent_escapes (R : Simplex P) (hT : R.T = 0) (Δ : ℕ) (hΔ : 0 < Δ) (Due : Block Unit → Prop) :
    Enters (steady P Δ hΔ 0) R (silent P) (steady P Δ hΔ 0).calm (fun _ => ()) .genesis ∧
      (∀ A, FinalAlone R (silent P) A fun _ => ()) ∧ Quick R (silent P) Due Δ fun _ => () :=
  ⟨enters_start rfl rfl, fun _ _ _ _ _ h => h.elim, fun _ hA _ u b _ hf => absurd hf (no_final hT hA u b)⟩

/-- The past in which the packets of tick 0 are late and all others take one delay, up to the start of view 2. -/
def slowStart (P : Type) (Δ : ℕ) (hΔ : 0 < Δ) (T : ℕ) : Past P :=
  ⟨fun s _ _ => if s = 0 then T + 2 * Δ else s + Δ, fun _ _ _ => by split_ifs <;> omega, T + Δ, 2⟩

/-- The attack may start after a view that was nullified, while the proposal of that view is still under way. -/
theorem after_timeout [Fintype P] (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (ω : P → D.S)
    (hN : Fintype.card P = 3 * R.f + 1) (hT : 3 * Δ ≤ R.T) :
    Enters (slowStart P Δ hΔ R.T) R D (slowStart P Δ hΔ R.T).calm ω .genesis := by
  let E : Past P := { slowStart P Δ hΔ R.T with t := 0, v := 1 }
  let A : Adversary P Pay := E.calm
  let b' : Block Pay := .mk 2 .genesis (D.pay (R.lead 2) (st R D A ω (0 + R.T + Δ) (R.lead 2)).2 2 .genesis)
  have h : Entry R D A ω E .genesis :=
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ h => False.elim h, by omega, enters_start rfl rfl⟩
  have net : ∀ u q p, A.net u q p = if u = 0 then R.T + 2 * Δ else u + Δ := fun _ _ _ => rfl
  have votes : ∀ u q p e, e ∈ (pk R D A ω u q p).1.votes ↔ e ∈ (sx R D A ω u q).2.votes := fun u q p e => by
    simp [pk_votes, A, Past.calm, Past.play]
  have cW : 2 * R.f + 1 ≤ #(univ : Finset P) := by rw [card_univ]; omega
  have e0 : E.t = 0 := rfl
  have key : ∀ t, 1 ≤ t → t ≤ R.T + Δ + 1 →
      (∀ p, Shows 1 (nd R D A ω t p) (node₂ E R Δ ∅ ∅ univ (block E R D A ω .genesis) b' t p)) ∧
      ∀ s < t, 1 ≤ s → ∀ p, Posts 1 (sx R D A ω s p).2 (post₂ E R Δ univ b' s p) := fun t h1 ht => by
    induction t, h1 using Nat.le_induction with
    | base =>
      have h1 : ¬ E.t + R.T + Δ < 1 := by omega
      exact ⟨fun p => ⟨(h.view p).trans (if_neg h1).symm, (h.since p).trans (if_neg h1).symm,
        fun e he => iff_of_false (fun h' => absurd (h.old_props le_rfl h') (not_lt.2 he)) (by simp [node₂]; omega),
        fun e he => iff_of_false (fun h' => absurd (h.old_seen le_rfl h') (not_lt.2 he)) (by simp [node₂]; omega),
        fun s hs => iff_of_false (fun h' => absurd (h.old_cast h') (not_lt.2 hs)) (by simp [node₂]; omega)⟩,
        fun s h1 h2 => by omega⟩
    | succ t h1 ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have step := fun p => step₂ (E := E) (C := ∅) (X := ∅) (p := p) (t := t) (b' := b')
        (pay := D.pay p (st R D A ω t p).2) (props := inProps R D A ω t p) (votes := inVotes R D A ω t p) hΔ hT
        (by simp) (by simp) cW rfl rfl h1 (by omega) (notMem_empty p) (by rintro rfl rfl; rfl) (ih1 p)
        (fun e he => iff_of_false (fun h' => by
          obtain ⟨u, _, _, h3, _, h4⟩ := (h.mem_inProps he).1 h'
          rw [net] at h3
          split_ifs at h3
          · omega
          · have := (((ih2 u (by omega) (by omega) e.1).props _ he).1 h4).1; omega) fun h' => by omega)
        (fun ⟨q, s⟩ he => by
          simp only [mem_inVotes, votes, net]
          constructor
          · rintro ⟨u, x, _, h3, h4⟩
            split_ifs at h3
            · omega
            rcases ((ih2 u (by omega) (by omega) x).votes _ he).1 h4 with ⟨h5, h6⟩ | ⟨h5, _⟩ | ⟨h5, _⟩
            · cases h6; exact ⟨.inl (by omega), mem_univ _, rfl⟩
            all_goals omega
          · rintro ⟨h3, _, rfl⟩
            exact ⟨R.T, q, fun _ => trivial, by rw [if_neg (by omega)]; omega,
              ((ih2 _ (by omega) (by omega) q).votes _ he).2 (.inl ⟨(Nat.zero_add _).symm, rfl⟩)⟩)
        (extends_one _) (by rw [← seen_succ]; exact fun c => h.high hN)
      refine ⟨fun p => by rw [nd_succ]; exact (step p).1, fun s hs h2 p => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
      · exact ih2 s hs h2 p
      · exact (step p).2
  have now := (key (R.T + Δ + 1) (by omega) le_rfl).1
  have h1 : E.t + R.T + Δ < R.T + Δ + 1 := by omega
  refine ⟨fun p => ⟨(now p).view.trans (if_pos h1), (now p).since.trans ((if_pos h1).trans (by simp [e0, slowStart])),
    Nat.two_pos, .inl rfl, fun w h2 h3 => ?_⟩, fun c hc hq => not_lt.1 fun h2 => ?_⟩
  · obtain rfl : w = 1 := by simp only [Block.view, slowStart] at h2 h3; omega
    exact ⟨univ, cW, fun q _ => ((now p).seen (q, .nullify 1) le_rfl).2 (.inr ⟨h1, mem_univ _, rfl⟩)⟩
  · obtain ⟨q, hq⟩ := Quorum.exists hq
    rcases ((now q).cast (.notarize c) h2).1 hq with h3 | h3 | h3
    · exact notMem_empty _ h3.1
    · cases h3.2
    · have := h3.1; omega

end LowerBounds.Signer.Lag.Witness
