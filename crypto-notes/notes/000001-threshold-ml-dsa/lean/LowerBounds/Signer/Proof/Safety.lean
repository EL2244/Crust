import LowerBounds.Signer.Proof.Run
/-! # Safety of Simplex

A block is *locked* if it is notarized and its view cannot be nullified. Each notarized block of the same or a later
view descends from it. A block with `2f + 1` votes to finalize is locked. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} {R : Simplex P}

theorem below_refl (b : Block Pay) : b.Below b := by cases b <;> simp [Block.Below]

theorem below_trans {a b c : Block Pay} (h : a.Below b) (h' : b.Below c) : a.Below c := by
  induction c with
  | genesis => obtain rfl : b = .genesis := h'; exact h
  | mk v p x ih =>
    rcases h' with rfl | h'
    · exact h
    · exact .inr (ih h')

theorem below_total {a b c : Block Pay} (h : a.Below c) (h' : b.Below c) : a.Below b ∨ b.Below a := by
  induction c with
  | genesis => obtain rfl : b = .genesis := h'; exact .inl h
  | mk v p x ih =>
    rcases h with rfl | h
    · exact .inr h'
    · rcases h' with rfl | h'
      · exact .inl (.inr h)
      · exact ih h h'

/-- What holds of the votes that the code has cast. -/
structure Kept (R : Simplex P) (n : Node P Pay) : Prop where
  view : ∀ s ∈ n.cast, s.view ≤ n.view
  fin : ∀ b, .finalize b ∈ n.cast → b.view < n.view ∧ .nullify b.view ∉ n.cast ∧ R.Quorum n.seen (.notarize b)
  once : ∀ b b', .notarize b ∈ n.cast → .notarize b' ∈ n.cast → b.view = b'.view → b = b'
  valid : ∀ b, .notarize b ∈ n.cast → ∃ v a x, b = .mk v a x ∧ R.Extends n.seen v a
  prop : ∀ b, .notarize b ∈ n.cast → ∃ q, (q, b) ∈ n.props

theorem Kept.record {n : Node P Pay} (h : Kept R n) (props votes) : Kept R (record props votes n) :=
  ⟨h.view, fun b hb => ⟨(h.fin b hb).1, (h.fin b hb).2.1, Quorum.mono Set.subset_union_left (h.fin b hb).2.2⟩, h.once,
    fun b hb => let ⟨v, a, x, e, q⟩ := h.valid b hb; ⟨v, a, x, e, Extends.mono Set.subset_union_left q⟩,
    fun b hb => let ⟨q, e⟩ := h.prop b hb; ⟨q, .inl e⟩⟩

theorem Kept.enter {n : Node P Pay} (h : Kept R n) (t : ℕ) : Kept R (R.enter t n).1 := by
  rcases enter_cases (R := R) t n with ⟨b, hb, q, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
  · refine ⟨fun s hs => ?_, fun b' hb' => ?_, fun b₁ b₂ h₁ h₂ => ?_, fun b' hb' => ?_,
      fun b' hb' => h.prop b' (by simpa using hb')⟩
    · rcases hs with hs | ⟨rfl, _⟩
      · exact (h.view s hs).trans (Nat.le_succ _)
      · simp [Vote.view, hb]
    · rcases hb' with hb' | ⟨hb', hn⟩
      · exact ⟨(h.fin b' hb').1.trans (Nat.lt_succ_self _), by simpa using (h.fin b' hb').2.1, (h.fin b' hb').2.2⟩
      · obtain rfl : b' = b := by simpa using hb'
        exact ⟨by simp [hb], by simpa [hb] using hn, q⟩
    · exact h.once b₁ b₂ (by simpa using h₁) (by simpa using h₂)
    · exact h.valid b' (by simpa using hb')
  · exact ⟨fun s hs => (h.view s hs).trans (Nat.le_succ _),
      fun b hb => ⟨(h.fin b hb).1.trans (Nat.lt_succ_self _), (h.fin b hb).2⟩, h.once, h.valid, h.prop⟩
  · exact h

theorem Kept.notarize {n : Node P Pay} (h : Kept R n) : Kept R (R.notarize n) := by
  rcases notarize_cases (R := R) n with ⟨hf, b, hp, ⟨a, x, rfl, q⟩, e⟩ | ⟨_, e⟩ <;> rw [e]
  · refine ⟨fun s hs => ?_, fun b' hb' => ?_, fun b₁ b₂ h₁ h₂ hv => ?_, fun b' hb' => ?_, fun b' hb' => ?_⟩
    · rcases hs with rfl | hs
      · exact le_rfl
      · exact h.view s hs
    · have := h.fin b' (by simpa using hb')
      exact ⟨this.1, by simpa using this.2.1, this.2.2⟩
    · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · cases h₁; cases h₂; rfl
      · cases h₁; exact absurd hv.symm (hf _ h₂)
      · cases h₂; exact absurd hv (hf _ h₁)
      · exact h.once _ _ h₁ h₂ hv
    · rcases hb' with hb' | hb'
      · cases hb'; exact ⟨_, _, _, rfl, q⟩
      · exact h.valid _ hb'
    · rcases hb' with hb' | hb'
      · cases hb'; exact ⟨_, hp⟩
      · exact h.prop _ hb'
  · exact h

theorem Kept.timeout {n : Node P Pay} (h : Kept R n) (t : ℕ) : Kept R (R.timeout t n) := by
  unfold Simplex.timeout
  split_ifs
  · refine ⟨fun s hs => ?_, fun b' hb' => ?_, fun b₁ b₂ h₁ h₂ => ?_, fun b' hb' => ?_,
      fun b' hb' => h.prop b' (by simpa using hb')⟩
    · rcases hs with rfl | hs
      · exact le_rfl
      · exact h.view s hs
    · have := h.fin b' (by simpa using hb')
      exact ⟨this.1, by simpa using ⟨this.1.ne, this.2.1⟩, this.2.2⟩
    · exact h.once b₁ b₂ (by simpa using h₁) (by simpa using h₂)
    · exact h.valid b' (by simpa using hb')
  · exact h

variable {D : Design P Pay} {A : Adversary P Pay} {ω : P → D.S}

theorem kept (t : ℕ) (p : P) : Kept R (nd R D A ω t p) := by
  induction t with
  | zero => constructor <;> simp [nd_zero, Node.start]
  | succ t ih => rw [nd_succ, sx, step_fst]; exact (((ih.record _ _).enter t).notarize).timeout t

/-- An honest party's vote in a packet has been cast. -/
theorem pk_cast (t : ℕ) : ∀ a d e, e ∈ (pk R D A ω t a d).1.votes → e.1 ∉ A.bad → e.2 ∈ (nd R D A ω (t + 1) e.1).cast := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have seen : ∀ a e, e ∈ (nd R D A ω (t + 1) a).seen → e.1 ∉ A.bad → e.2 ∈ (nd R D A ω (t + 1) e.1).cast := by
      intro a e he hb
      obtain ⟨v, hv, he⟩ := (seen_iff R D A ω _ _ _).1 he
      obtain ⟨u, a', _, hn, he⟩ := (mem_inVotes R D A ω).1 he
      have := A.later u a' a
      exact cast_mono R D A ω _ (by omega) (ih u (by omega) _ _ _ he hb)
    intro a d e he hb
    rcases (pk_votes R D A ω t a d e).1 he with ⟨_, he⟩ | ⟨_, _, he | he⟩
    · rcases step_votes _ _ _ _ _ _ he with he | ⟨rfl, he⟩
      · exact seen a e (by rw [nd_succ]; exact he) hb
      · rw [nd_succ]; exact he
    · exact absurd he hb
    · exact seen a e he hb

/-- An honest party's vote that a party has received was cast before some packet to that party left. -/
theorem seen_cast {t : ℕ} {p : P} {e} (he : e ∈ (nd R D A ω t p).seen) (hb : e.1 ∉ A.bad) :
    ∃ u a, A.net u a p < t ∧ e.2 ∈ (nd R D A ω (u + 1) e.1).cast := by
  obtain ⟨v, hv, he⟩ := (seen_iff R D A ω _ _ _).1 he
  obtain ⟨u, a, _, hn, he⟩ := (mem_inVotes R D A ω).1 he
  exact ⟨u, a, by omega, pk_cast u _ _ _ he hb⟩

variable (R D A ω)
/-- The party casts the vote at some time. -/
def Casts (q : P) (s : Vote Pay) : Prop := ∃ t, s ∈ (nd R D A ω t q).cast
/-- The vote has `2f + 1` voters, of which the honest ones cast it. -/
def Backed (s : Vote Pay) : Prop := ∃ Q : Finset P, 2 * R.f + 1 ≤ #Q ∧ ∀ q ∈ Q, q ∉ A.bad → Casts R D A ω q s
/-- The block is notarized and its view cannot be nullified. -/
def Locked (b : Block Pay) : Prop := Backed R D A ω (.notarize b) ∧ ¬ Backed R D A ω (.nullify b.view)
variable {R D A ω}

theorem backed {t : ℕ} {p : P} {s} (h : R.Quorum (nd R D A ω t p).seen s) : Backed R D A ω s :=
  let ⟨Q, c, hQ⟩ := h
  ⟨Q, c, fun q hq hb => let ⟨u, _, _, h⟩ := seen_cast (hQ q hq) hb; ⟨u + 1, h⟩⟩

theorem Casts.both {q : P} {s s'} (h : Casts R D A ω q s) (h' : Casts R D A ω q s') :
    ∃ t, s ∈ (nd R D A ω t q).cast ∧ s' ∈ (nd R D A ω t q).cast :=
  let ⟨t, h⟩ := h; let ⟨t', h'⟩ := h'
  ⟨max t t', cast_mono R D A ω q (le_max_left _ _) h, cast_mono R D A ω q (le_max_right _ _) h'⟩

theorem Casts.fin {q : P} {b : Block Pay} (h : Casts R D A ω q (.finalize b)) :
    Backed R D A ω (.notarize b) ∧ ¬ Casts R D A ω q (.nullify b.view) :=
  ⟨let ⟨t, h⟩ := h; backed ((kept t q).fin b h).2.2,
    fun h' => let ⟨t, h, h'⟩ := h.both h'; ((kept t q).fin b h).2.1 h'⟩

theorem Backed.one (hb : #A.bad ≤ R.f) {s} (h : Backed R D A ω s) : ∃ q ∉ A.bad, Casts R D A ω q s := by
  obtain ⟨Q, c, hQ⟩ := h
  obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card (s := A.bad) (t := Q) (by omega)
  exact ⟨q, hn, hQ q hq hn⟩

variable [Fintype P]

theorem Backed.meet (hN : Fintype.card P = 3 * R.f + 1) (hb : #A.bad ≤ R.f) {s s'} (h : Backed R D A ω s)
    (h' : Backed R D A ω s') : ∃ q, Casts R D A ω q s ∧ Casts R D A ω q s' := by
  obtain ⟨Q, c, hQ⟩ := h
  obtain ⟨Q', c', hQ'⟩ := h'
  have h1 := card_union_add_card_inter Q Q'
  have h2 := card_le_univ (Q ∪ Q')
  obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card (s := A.bad) (t := Q ∩ Q') (by omega)
  exact ⟨q, hQ q (mem_inter.1 hq).1 hn, hQ' q (mem_inter.1 hq).2 hn⟩

theorem locked_below (hN : Fintype.card P = 3 * R.f + 1) (hb : #A.bad ≤ R.f) {b : Block Pay} (h : Locked R D A ω b) :
    ∀ b', Backed R D A ω (.notarize b') → b.view ≤ b'.view → b.Below b' := by
  have pos : 0 < b.view := by
    obtain ⟨q, _, t, hq⟩ := h.1.one hb
    obtain ⟨v, a, x, rfl, e⟩ := (kept t q).valid _ hq
    exact Nat.zero_lt_of_lt e.1
  intro b'
  induction b' with
  | genesis => intro _ hv; exact absurd pos (not_lt.2 hv)
  | mk v a x ih =>
    intro h' hv
    rcases hv.eq_or_lt with hv | hv
    · obtain ⟨q, h1, h2⟩ := h.1.meet hN hb h'
      obtain ⟨t, h1, h2⟩ := h1.both h2
      exact .inl ((kept t q).once _ _ h1 h2 hv)
    · obtain ⟨q, _, t, hq⟩ := h'.one hb
      obtain ⟨_, _, _, he, e⟩ := (kept t q).valid _ hq
      cases he
      have ha : b.view ≤ a.view := not_lt.1 fun hlt => h.2 (backed (e.2.2 _ hlt hv))
      rcases e.2.1 with rfl | hq
      · exact absurd pos (not_lt.2 ha)
      · exact .inr (ih (backed hq) ha)

theorem locked_of_final (hN : Fintype.card P = 3 * R.f + 1) (hb : #A.bad ≤ R.f) {b : Block Pay}
    (h : Backed R D A ω (.finalize b)) : Locked R D A ω b :=
  ⟨let ⟨_, _, hq⟩ := h.one hb; hq.fin.1, fun h' => let ⟨_, h1, h2⟩ := h.meet hN hb h'; h1.fin.2 h2⟩

theorem locked_total (hN : Fintype.card P = 3 * R.f + 1) (hb : #A.bad ≤ R.f) {a a' b b' : Block Pay}
    (h : Locked R D A ω a) (h' : Locked R D A ω a') (hb1 : b.Below a) (hb2 : b'.Below a') : b.Below b' ∨ b'.Below b := by
  rcases le_total a.view a'.view with hv | hv
  · exact below_total (below_trans hb1 (locked_below hN hb h _ h'.1 hv)) hb2
  · exact below_total hb1 (below_trans hb2 (locked_below hN hb h' _ h.1 hv))

omit [Fintype P] in
theorem safety : Safety := by
  intro P Pay _ R D A ω hN hb t t' b b' ⟨a, h1, p, _, q⟩ ⟨a', h2, p', _, q'⟩
  exact locked_total hN hb (locked_of_final hN hb (backed (t := t + 1) q))
    (locked_of_final hN hb (backed (t := t' + 1) q')) h1 h2

end LowerBounds.Signer.Lag.Proof
