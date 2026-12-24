import LowerBounds.Signer.Proof.Early
/-! # Simplex in run 2 from the third delay on

The states and posts of the honest parties outside `X`, in closed form on the views from `v` on. They time out, see
view `v` nullified, and notarize the block `b'` of view `v + 1`. The set `W` holds all parties but the honest ones of
`X`. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} (E : Past P) (R : Simplex P) (Δ : ℕ) (C X W : Finset P) (b b' : Block Pay)

/-- The Simplex state at the start of tick `t`, for `t₀ + 3Δ ≤ t ≤ t₀ + T + 3Δ`. -/
def node₂ (t : ℕ) (p : P) : Node P Pay where
  view := if E.t + R.T + Δ < t then E.v + 1 else E.v
  since := if E.t + R.T + Δ < t then E.t + R.T + Δ else E.t
  props := {e | (p ∈ C ∧ e = (R.lead E.v, b)) ∨ E.t + R.T + 2 * Δ < t ∧ e = (R.lead (E.v + 1), b')}
  seen := {e | (e.2 = .notarize b ∧ (e.1 ∈ C ∨ e.1 ∈ X) ∧ Link C X e.1 p) ∨
    E.t + R.T + Δ < t ∧ e.1 ∈ W ∧ e.2 = .nullify E.v}
  cast := {s | (p ∈ C ∧ s = .notarize b) ∨ E.t + R.T < t ∧ s = .nullify E.v ∨
    E.t + R.T + 2 * Δ < t ∧ s = .notarize b'}

/-- The post of tick `t`, for `t₀ + 3Δ ≤ t < t₀ + T + 3Δ`. -/
def post₂ (t : ℕ) (p : P) : Post P Pay where
  props := {c | t = E.t + R.T + Δ ∧ p = R.lead (E.v + 1) ∧ c = b'}
  votes := {e | t = E.t + R.T ∧ e = (p, .nullify E.v) ∨ t = E.t + R.T + Δ ∧ e.1 ∈ W ∧ e.2 = .nullify E.v ∨
    t = E.t + R.T + 2 * Δ ∧ e = (p, .notarize b')}

variable {E R Δ C X W b b'}

theorem node₂_start (hΔ : 0 < Δ) (hT : 3 * Δ ≤ R.T) {p : P} (hp : p ∉ X) :
    node₁ E R Δ C X b (E.t + 3 * Δ) p = node₂ E R Δ C X W b b' (E.t + 3 * Δ) p := by
  have h1 : ¬ E.t + R.T + Δ < E.t + 3 * Δ := by omega
  have h2 : ¬ E.t + R.T + 2 * Δ < E.t + 3 * Δ := by omega
  have h3 : ¬ E.t + R.T < E.t + 3 * Δ := by omega
  have h4 : E.t + Δ < E.t + 3 * Δ := by omega
  have h5 : E.t + 2 * Δ < E.t + 3 * Δ := by omega
  simp only [node₁, node₂, hp, h1, h2, h3, h4, h5, false_and, true_and, or_false, if_false, and_false]

set_option maxHeartbeats 800000 in
theorem step₂ (hΔ : 0 < Δ) (hT : 3 * Δ ≤ R.T) (hC : #C ≤ 2 * R.f) (hX : #X ≤ 2 * R.f) (hW : 2 * R.f + 1 ≤ #W)
    (hb : b.view = E.v) {a : Block Pay} {x : Pay} (hb' : b' = .mk (E.v + 1) a x) {t : ℕ} (ht : E.t < t)
    (ht' : t < E.t + R.T + 3 * Δ) {p : P} (hpX : p ∉ X) {pay : ℕ → Block Pay → Pay} {props votes} {n : Node P Pay}
    (hx : t = E.t + R.T + Δ → p = R.lead (E.v + 1) → pay (E.v + 1) a = x)
    (hn : Shows E.v n (node₂ E R Δ C X W b b' t p))
    (hp : ∀ e : P × Block Pay, E.v ≤ e.2.view → (e ∈ props ↔ t = E.t + R.T + 2 * Δ ∧ e = (R.lead (E.v + 1), b')))
    (hv : ∀ e : P × Vote Pay, E.v ≤ e.2.view →
      (e ∈ votes ↔ (t = E.t + R.T + Δ ∨ t = E.t + R.T + 2 * Δ) ∧ e.1 ∈ W ∧ e.2 = .nullify E.v))
    (ha : R.Extends (n.seen ∪ votes) E.v a) (hu : ∀ c : Block Pay, c.view < E.v →
      c = .genesis ∨ R.Quorum (n.seen ∪ votes) (.notarize c) → c = a ∨ c.view < a.view) :
    Shows E.v (R.step p t pay props votes n).1 (node₂ E R Δ C X W b b' (t + 1) p) ∧
      Posts E.v (R.step p t pay props votes n).2 (post₂ E R Δ W b' t p) := by
  have hbv : b'.view = E.v + 1 := by rw [hb']; rfl
  have mp : ∀ e : P × Block Pay, E.v ≤ e.2.view →
      (e ∈ (record props votes n).props ↔ e ∈ (node₂ E R Δ C X W b b' (t + 1) p).props) := fun e he => by
    simp only [record, Set.mem_union, hn.props e he, hp e he, node₂, Set.mem_ofPred_eq, or_assoc, ← or_and_right]
    exact or_congr_right (and_congr_left fun _ => by omega)
  have ms : ∀ e : P × Vote Pay, E.v ≤ e.2.view →
      (e ∈ (record props votes n).seen ↔ e ∈ (node₂ E R Δ C X W b b' (t + 1) p).seen) := fun e he => by
    simp only [record, Set.mem_union, hn.seen e he, hv e he, node₂, Set.mem_ofPred_eq, or_assoc, ← or_and_right]
    exact or_congr_right (and_congr_left fun _ => by omega)
  have mv : (record props votes n).view = (node₂ E R Δ C X W b b' t p).view := hn.view
  have mt : (record props votes n).since = (node₂ E R Δ C X W b b' t p).since := hn.since
  have mc : ∀ s : Vote Pay, E.v ≤ s.view →
      (s ∈ (record props votes n).cast ↔ s ∈ (node₂ E R Δ C X W b b' t p).cast) := hn.cast
  have nc : n.cast = (record props votes n).cast := rfl
  change R.Extends (record props votes n).seen E.v a at ha
  change ∀ c : Block Pay, c.view < E.v → c = .genesis ∨ R.Quorum (record props votes n).seen (.notarize c) → _ at hu
  have step := fun {m₁ m₂ m' rel k} => step_eq (R := R) (v := E.v) (p := p) (t := t) (pay := pay) (props := props)
    (votes := votes) (n := n) (m₁ := m₁) (m₂ := m₂) (m' := m') (rel := rel) (k := k)
  rw [nc] at step
  generalize record props votes n = m at *
  have hge : E.v ≤ m.view := by rw [mv]; simp only [node₂]; split_ifs <;> omega
  have nonot : ∀ c : Block Pay, E.v ≤ c.view → ¬ R.Quorum m.seen (.notarize c) := fun c hc =>
    not_notarized hC hX hpX fun q hq => by
      rcases (ms (q, .notarize c) hc).1 hq with hq | hq
      · exact hq.2
      · cases hq.2.2
  have nofin : ∀ c : Block Pay, E.v ≤ c.view → ¬ R.Quorum m.seen (.finalize c) := fun c hc h => by
    obtain ⟨q, hq⟩ := Quorum.exists h
    rcases (ms (q, .finalize c) hc).1 hq with hq | hq
    · cases hq.1
    · cases hq.2.2
  have null : E.t + R.T + Δ ≤ t → R.Extends m.seen (E.v + 1) a ∧ R.Quorum m.seen (.nullify E.v) := fun h =>
    have q : R.Quorum m.seen (.nullify E.v) :=
      ⟨W, hW, fun q hq => (ms (q, .nullify E.v) le_rfl).2 (.inr ⟨Nat.lt_succ_iff.2 h, hq, rfl⟩)⟩
    ⟨⟨ha.1.trans (Nat.lt_succ_self _), ha.2.1, fun w h1 h2 =>
      (Nat.lt_succ_iff_lt_or_eq.1 h2).elim (ha.2.2 w h1) fun e => e ▸ q⟩, q⟩
  have props : ∀ q c, E.v ≤ c.view → (q, c) ∈ m.props → p ∈ C ∧ c = b ∨ E.t + R.T + 2 * Δ ≤ t ∧ c = b' :=
    fun q c hc h => ((mp _ hc).1 h).imp (fun h => ⟨h.1, congrArg Prod.snd h.2⟩)
      fun h => ⟨Nat.lt_succ_iff.1 h.1, congrArg Prod.snd h.2⟩
  by_cases h2 : t = E.t + R.T + Δ
  · have hv : m.view = E.v := by simp [mv, node₂, h2]
    have h₁ := enter_null (R := R) (t := t) (n := m) (fun c hc => nonot c (hc.trans hv).ge) (hv ▸ (null h2.ge).2)
    refine step h₁ ((congrArg _ (notarize_none (.inr fun q c h hc => by
      have h3 : c.view = E.v + 1 := hv ▸ hc
      rcases props _ _ (by omega) h with ⟨_, rfl⟩ | ⟨h, _⟩ <;> omega))).trans (timeout_none (by simp; omega))) nofin
      ⟨by simp [hv, node₂, h2], by simp [node₂, h2], mp, ms, fun s hs => (mc s hs).trans ?_⟩
      ⟨fun c _ => ?_, fun ⟨q, s⟩ hs => ?_⟩
    · simp only [node₂, Set.mem_ofPred_eq]
      exact or_congr_right (or_congr (and_congr_left fun _ => by omega) (and_congr_left fun _ => by omega))
    · have par : R.parent { m with view := m.view + 1, since := t } = a :=
        parent_eq (by rw [hv]; exact (null h2.ge).1) fun c hc => by
          have h3 : c.view < E.v + 1 := hv ▸ hc.1
          rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h3 | h3
          · exact hu c h3 hc.2.1
          · rcases hc.2.1 with rfl | hq
            · exact absurd ha.1 (by rw [← h3]; exact Nat.not_lt_zero _)
            · exact absurd hq (nonot c h3.ge)
      simp only [Simplex.propose, post₂, Set.mem_ofPred_eq, par]
      rw [hv]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h2, h1.symm, by rw [h3, hx h2 h1.symm, hb']⟩
      · rintro ⟨_, h1, h3⟩; exact ⟨h1.symm, trivial, by rw [h3, hx h2 h1, hb']⟩
    · change ((q, s) ∈ m.seen ∧ s = .nullify m.view ∨ q = p ∧ s ∈ m.cast \ m.cast) ↔ _
      rw [hv, ms _ hs]
      simp only [node₂, post₂, h2, Set.mem_ofPred_eq]
      simp [hΔ.ne', show Δ ≠ 2 * Δ by omega]
      rintro rfl; simp
  have h₁ : R.enter t m = (m, ∅) := by
    refine enter_none (fun c hc => nonot c (hge.trans hc.ge)) fun h => ?_
    obtain ⟨q, hq⟩ := Quorum.exists h
    rcases (ms (q, .nullify m.view) hge).1 hq with hq | hq
    · cases hq.1
    · have h3 : E.t + R.T + Δ < t := by have := hq.1; omega
      have := hq.2.2
      simp [mv, node₂, h3] at this
  have same : E.t + R.T + Δ < t + 1 ↔ E.t + R.T + Δ < t := by omega
  have view : m.view = (node₂ E R Δ C X W b b' (t + 1) p).view := by simp only [mv, node₂, same]
  have since : m.since = (node₂ E R Δ C X W b b' (t + 1) p).since := by simp only [mt, node₂, same]
  have prop : ∀ c : Block Pay, E.v ≤ c.view → (c ∈ R.propose p t pay m ↔ c ∈ (post₂ E R Δ W b' t p).props) := by
    have hs : m.since ≠ t := by simp only [mt, node₂]; split_ifs <;> omega
    simp [Simplex.propose, post₂, h2, hs]
  by_cases h3 : t = E.t + R.T + 2 * Δ
  · have hv : m.view = E.v + 1 := by simp [mv, node₂, h3]; omega
    have hs : m.since = E.t + R.T + Δ := by simp [mt, node₂, h3]; omega
    have hc : ∀ s ∈ m.cast, s.view ≠ m.view := fun s hs e => by
      rcases (mc s (by omega)).1 hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · simp [hv, Vote.view, hb] at e
      · simp [hv, Vote.view] at e
      · omega
    have h₂ := notarize_some (R := R) (n := m) a x hc
      (by rw [hv, ← hb']; exact (mp _ (by simp [hbv])).2 (.inr ⟨by omega, rfl⟩))
      (by rw [hv]; exact (null (by omega)).1)
      (fun q c h hc => by
        rw [hv, ← hb']
        rcases props _ _ (by omega) h with ⟨_, rfl⟩ | ⟨_, h⟩
        · rw [hv, hb] at hc; omega
        · exact h)
    rw [show Block.mk m.view a x = b' by rw [hv, hb']] at h₂
    refine step h₁ ((congrArg _ h₂).trans (timeout_none (by simp [hs]; omega))) nofin
      ⟨view, since, mp, ms, fun s hs => ?_⟩ ⟨prop, fun ⟨q, s⟩ _ => ?_⟩
    · rw [Set.mem_insert_iff, mc s hs]
      simp [node₂, h3, hΔ, show E.t + R.T < E.t + R.T + 2 * Δ + 1 by omega]; tauto
    · change ((q, s) ∈ (∅ : Set _) ∨ q = p ∧ s ∈ insert (Vote.notarize b') m.cast \ m.cast) ↔ _
      rw [mem_new fun h => hc (.notarize b') h (hbv.trans hv.symm)]
      simp [post₂, h3, hΔ.ne', show 2 * Δ ≠ Δ by omega]
  have h₂ : R.notarize m = m := by
    refine notarize_none (or_iff_not_imp_right.2 fun h => ?_)
    push Not at h
    obtain ⟨q, c, h, hcv⟩ := h
    rcases props _ _ (hge.trans hcv.ge) h with ⟨h4, rfl⟩ | ⟨h4, rfl⟩
    · exact ⟨.notarize c, (mc (.notarize c) hb.ge).2 (.inl ⟨h4, rfl⟩), hcv⟩
    · exact ⟨.notarize c, (mc (.notarize c) (show E.v ≤ c.view from hge.trans hcv.ge)).2 (.inr (.inr ⟨by omega, rfl⟩)), hcv⟩
  by_cases h4 : t = E.t + R.T
  · have hv : m.view = E.v := by simp [mv, node₂, h4]
    have hs : m.since = E.t := by simp [mt, node₂, h4]
    refine step h₁ ((congrArg _ h₂).trans (timeout_some (by omega))) nofin
      ⟨view, since, mp, ms, fun s hs => ?_⟩ ⟨prop, fun ⟨q, s⟩ _ => ?_⟩
    · rw [hv, Set.mem_insert_iff, mc s hs]
      simp [node₂, h4, hΔ.ne', or_comm]
    · change ((q, s) ∈ (∅ : Set _) ∨ q = p ∧ s ∈ insert (Vote.nullify m.view) m.cast \ m.cast) ↔ _
      rw [hv, mem_new (by rw [mc (.nullify E.v) le_rfl]; simp [node₂, h4])]
      simp [post₂, h4, hΔ.ne']
  have h₃ : R.timeout t m = m := by
    by_cases h5 : m.since + R.T ≤ t
    · have h6 : ¬ E.t + R.T + Δ < t := fun h => by simp [mt, node₂, h] at h5; omega
      have hv : m.view = E.v := by simp [mv, node₂, h6]
      have : Vote.nullify m.view ∈ m.cast :=
        hv ▸ (mc (.nullify E.v) le_rfl).2 (.inr (.inl ⟨by simp [mt, node₂, h6] at h5; omega, rfl⟩))
      rw [timeout_some h5, Set.insert_eq_of_mem this]
    · exact timeout_none (not_le.1 h5)
  refine step h₁ ((congrArg _ h₂).trans h₃) nofin ⟨view, since, mp, ms, fun s hs => (mc s hs).trans ?_⟩
    ⟨prop, fun ⟨q, s⟩ _ => ?_⟩
  · simp only [node₂, Set.mem_ofPred_eq]
    exact or_congr_right (or_congr (and_congr_left fun _ => by omega) (and_congr_left fun _ => by omega))
  · change ((q, s) ∈ (∅ : Set _) ∨ q = p ∧ s ∈ m.cast \ m.cast) ↔ _
    simp [post₂, h2, h3, h4]

/-- In tick `t₀ + T + 3Δ` the party votes to finalize `b'`. -/
theorem step₃ (hΔ : 0 < Δ) (hW : 2 * R.f + 1 ≤ #W) (hb : b.view = E.v) (hb' : b'.view = E.v + 1) {p : P}
    {pay props votes} {n : Node P Pay} (hn : Shows E.v n (node₂ E R Δ C X W b b' (E.t + R.T + 3 * Δ) p))
    (h1 : ∀ q ∈ W, (q, .notarize b') ∈ votes) (h2 : ∀ q c, c.view = E.v + 1 → (q, .notarize c) ∈ votes → c = b') :
    (p, .finalize b') ∈ (R.step p (E.t + R.T + 3 * Δ) pay props votes n).2.votes := by
  refine step_posts _ _ _ _ _ _ ?_ (by rw [hn.cast _ (by simp [Vote.view, hb'])]; simp [node₂])
  have hv : (record props votes n).view = E.v + 1 := hn.view.trans (by simp [node₂]; omega)
  rw [step_fst]
  refine (timeout_keeps _ _).2.2.1 ((notarize_keeps _).2.2.1 ?_)
  rw [enter_block b' (hb'.trans hv.symm) ⟨W, hW, fun q hq => .inr (h1 q hq)⟩ (fun c hc h => ?_) (by
    rw [hv]; exact fun h => by simpa [node₂] using (hn.cast (.nullify (E.v + 1)) (Nat.le_succ _)).1 h)]
  · exact .inl rfl
  · rw [hv] at hc
    obtain ⟨q, hq | hq⟩ := Quorum.exists h
    · rcases (hn.seen _ (by simp [Vote.view, hc])).1 hq with hq | hq
      · cases hq.1; omega
      · cases hq.2.2
    · exact h2 _ _ hc hq

end LowerBounds.Signer.Lag.Proof
