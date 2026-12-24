import LowerBounds.Signer.Proof.Entry
/-! # Simplex in the first three delays

The states and posts of all parties in run 1 before finality, in closed form on the views from `v` on. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} (E : Past P) (R : Simplex P) (Δ : ℕ) (C X : Finset P) (b : Block Pay)

/-- The Simplex state at the start of tick `t`, for `t₀ < t ≤ t₀ + 3Δ`. -/
def node₁ (t : ℕ) (p : P) : Node P Pay where
  view := if p ∈ X ∧ E.t + 2 * Δ < t then E.v + 1 else E.v
  since := if p ∈ X ∧ E.t + 2 * Δ < t then E.t + 2 * Δ else E.t
  props := {e | E.t + Δ < t ∧ (p ∈ C ∨ p ∈ X) ∧ e = (R.lead E.v, b)}
  seen := {e | E.t + 2 * Δ < t ∧ e.2 = .notarize b ∧ (e.1 ∈ C ∨ e.1 ∈ X) ∧ Link C X e.1 p}
  cast := {s | E.t + Δ < t ∧ (p ∈ C ∨ p ∈ X) ∧ s = .notarize b ∨ E.t + 2 * Δ < t ∧ p ∈ X ∧ s = .finalize b}

/-- The post of tick `t`, for `t₀ ≤ t < t₀ + 3Δ`. -/
def post₁ (t : ℕ) (p : P) : Post P Pay where
  props := {b' | t = E.t ∧ p = R.lead E.v ∧ b' = b}
  votes := {e | t = E.t + Δ ∧ (p ∈ C ∨ p ∈ X) ∧ e = (p, .notarize b) ∨
    t = E.t + 2 * Δ ∧ p ∈ X ∧ (e.2 = .notarize b ∧ (e.1 ∈ C ∨ e.1 ∈ X) ∨ e = (p, .finalize b))}

variable {E R Δ C X b}

theorem link_X (hd : Disjoint C X) {p : P} (hp : p ∈ X) (q : P) : Link C X q p := by
  unfold Link; split_ifs
  · exact .inr hp
  · exact fun h => disjoint_left.1 hd h hp

/-- Outside `X` the block is not notarized. -/
theorem not_notarized (hC : #C ≤ 2 * R.f) (hX : #X ≤ 2 * R.f) {p : P} (hp : p ∉ X) {s : Set (P × Vote Pay)}
    {v : Vote Pay} (h : ∀ q, (q, v) ∈ s → (q ∈ C ∨ q ∈ X) ∧ Link C X q p) : ¬ R.Quorum s v := by
  by_cases hc : p ∈ C
  · refine not_quorum C hC fun q hq => ?_
    by_contra hn
    have := (h q hq).2
    simp [Link, hn, hc] at this
  · refine not_quorum X hX fun q hq => (h q hq).1.resolve_left fun hn => ?_
    have := (h q hq).2
    simp [Link, hn, hc, hp] at this

set_option maxHeartbeats 800000 in
theorem step₁ (hΔ : 0 < Δ) (hT : 3 * Δ ≤ R.T) (hq : 2 * R.f + 1 ≤ #(C ∪ X)) (hd : Disjoint C X) {p : P}
    (ho : p ∉ X → #C ≤ 2 * R.f ∧ #X ≤ 2 * R.f) {a : Block Pay} {x : Pay} (hb : b = .mk E.v a x) {t : ℕ} (h0 : E.t < t)
    (ht : t < E.t + 3 * Δ) {pay props votes} {n : Node P Pay} (hn : Shows E.v n (node₁ E R Δ C X b t p))
    (hp : ∀ e : P × Block Pay, E.v ≤ e.2.view → (e ∈ props ↔ t = E.t + Δ ∧ (p ∈ C ∨ p ∈ X) ∧ e = (R.lead E.v, b)))
    (hv : ∀ e : P × Vote Pay, E.v ≤ e.2.view →
      (e ∈ votes ↔ t = E.t + 2 * Δ ∧ e.2 = .notarize b ∧ (e.1 ∈ C ∨ e.1 ∈ X) ∧ Link C X e.1 p))
    (ha : R.Extends (n.seen ∪ votes) E.v a) :
    Shows E.v (R.step p t pay props votes n).1 (node₁ E R Δ C X b (t + 1) p) ∧
      ((t = E.t + 2 * Δ → p ∈ X → R.lead (E.v + 1) ≠ p) →
        Posts E.v (R.step p t pay props votes n).2 (post₁ E R Δ C X b t p)) := by
  have hbv : b.view = E.v := by rw [hb]; rfl
  have mp : ∀ e : P × Block Pay, E.v ≤ e.2.view →
      (e ∈ (record props votes n).props ↔ e ∈ (node₁ E R Δ C X b (t + 1) p).props) := fun e he => by
    simp only [record, Set.mem_union, hn.props e he, hp e he, node₁, Set.mem_ofPred_eq, ← or_and_right]
    exact and_congr_left fun _ => by omega
  have ms : ∀ e : P × Vote Pay, E.v ≤ e.2.view →
      (e ∈ (record props votes n).seen ↔ e ∈ (node₁ E R Δ C X b (t + 1) p).seen) := fun e he => by
    simp only [record, Set.mem_union, hn.seen e he, hv e he, node₁, Set.mem_ofPred_eq, ← or_and_right]
    exact and_congr_left fun _ => by omega
  have mv : (record props votes n).view = (node₁ E R Δ C X b t p).view := hn.view
  have mt : (record props votes n).since = (node₁ E R Δ C X b t p).since := hn.since
  have mc : ∀ s : Vote Pay, E.v ≤ s.view →
      (s ∈ (record props votes n).cast ↔ s ∈ (node₁ E R Δ C X b t p).cast) := hn.cast
  have nc : n.cast = (record props votes n).cast := rfl
  change R.Extends (record props votes n).seen E.v a at ha
  have step := fun {m₁ m₂ m' rel k} => step_eq (R := R) (v := E.v) (p := p) (t := t) (pay := pay) (props := props)
    (votes := votes) (n := n) (m₁ := m₁) (m₂ := m₂) (m' := m') (rel := rel) (k := k)
  rw [nc] at step
  generalize record props votes n = m at *
  have hge : E.v ≤ m.view := by rw [mv]; simp only [node₁]; split_ifs <;> omega
  have seen : ∀ {q s}, (q, s) ∈ m.seen → E.v ≤ s.view →
      E.t + 2 * Δ ≤ t ∧ s = .notarize b ∧ (q ∈ C ∨ q ∈ X) ∧ Link C X q p :=
    fun h hs => let h := (ms _ hs).1 h; ⟨Nat.lt_succ_iff.1 h.1, h.2⟩
  have props : ∀ q c, E.v ≤ c.view → (q, c) ∈ m.props → E.t + Δ ≤ t ∧ (p ∈ C ∨ p ∈ X) ∧ c = b :=
    fun q c hc h => let h := (mp _ hc).1 h; ⟨Nat.lt_succ_iff.1 h.1, h.2.1, congrArg Prod.snd h.2.2⟩
  have nofin : ∀ c : Block Pay, E.v ≤ c.view → ¬ R.Quorum m.seen (.finalize c) := fun c hc h => by
    obtain ⟨q, hq⟩ := Quorum.exists h; cases (seen hq hc).2.1
  by_cases h2 : t = E.t + 2 * Δ ∧ p ∈ X
  · obtain ⟨rfl, hpX⟩ := h2
    have hv : m.view = E.v := by simp [mv, node₁]
    have h₁ := enter_block (R := R) (t := E.t + 2 * Δ) (n := m) b (hbv.trans hv.symm)
      ⟨C ∪ X, hq, fun q hq => (ms (q, .notarize b) hbv.ge).2 ⟨Nat.lt_succ_self _, rfl, mem_union.1 hq, link_X hd hpX q⟩⟩
      (fun c hc h => by obtain ⟨q, hq⟩ := Quorum.exists h; cases (seen hq (hc.trans hv).ge).2.1; rfl)
      (by rw [mc (.nullify m.view) hv.ge]; simp [node₁])
    have h₂ := (congrArg (R.timeout (E.t + 2 * Δ)) (notarize_none (R := R)
      (n := { m with view := m.view + 1, since := E.t + 2 * Δ, cast := insert (.finalize b) m.cast })
      (.inr fun q c h hc => by
        have h3 : c.view = E.v + 1 := hv ▸ hc
        rw [(props _ _ (by omega) h).2.2, hbv] at h3; omega))).trans (timeout_none (by simp; omega))
    have hs : Shows E.v { m with view := m.view + 1, since := E.t + 2 * Δ, cast := insert (.finalize b) m.cast }
        (node₁ E R Δ C X b (E.t + 2 * Δ + 1) p) := by
      refine ⟨by simp [hv, node₁, hpX], by simp [node₁, hpX], mp, ms, fun s hs => ?_⟩
      rw [Set.mem_insert_iff, mc s hs]
      simp [node₁, hpX, or_comm, show Δ < 2 * Δ by omega, show E.t + Δ < E.t + 2 * Δ + 1 by omega]
    refine ⟨(step h₁ h₂ nofin hs ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩).1, fun hl => (step h₁ h₂ nofin hs
      ⟨fun c _ => ?_, fun ⟨q, s⟩ hs => ?_⟩).2⟩
    · simp [Simplex.propose, hv, post₁, hl rfl hpX, hΔ.ne']
    · have : Vote.finalize b ∉ m.cast := by rw [mc (.finalize b) hbv.ge]; simp [node₁]
      have h3 : (q, s) ∈ m.seen ↔ s = .notarize b ∧ (q ∈ C ∨ q ∈ X) := (ms _ hs).trans
        ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨Nat.lt_succ_self _, h.1, h.2, link_X hd hpX q⟩⟩
      change ((q, s) ∈ m.seen ∧ s = .notarize b ∨ q = p ∧ s ∈ insert (Vote.finalize b) m.cast \ m.cast) ↔ _
      rw [h3, mem_new this]
      simp [post₁, hpX, show 2 * Δ ≠ Δ by omega]
      tauto
  have h₁ : R.enter t m = (m, ∅) := by
    refine enter_none (fun c hc h => ?_) fun h => ?_
    · by_cases hpX : p ∈ X
      · obtain ⟨q, hq⟩ := Quorum.exists h
        have := seen hq (hge.trans hc.ge)
        cases this.2.1
        have h3 : E.t + 2 * Δ < t := by have := this.1; simp [hpX] at h2; omega
        simp [mv, node₁, hpX, h3, hbv] at hc
      · exact not_notarized (ho hpX).1 (ho hpX).2 hpX (v := .notarize c)
          (fun q hq => (seen hq (hge.trans hc.ge)).2.2) h
    · obtain ⟨q, hq⟩ := Quorum.exists h; cases (seen hq hge).2.1
  have same : (p ∈ X ∧ E.t + 2 * Δ < t + 1) ↔ (p ∈ X ∧ E.t + 2 * Δ < t) :=
    and_congr_right fun h => by simp [h] at h2; omega
  have view : m.view = (node₁ E R Δ C X b (t + 1) p).view := by simp only [mv, node₁, same]
  have since : m.since = (node₁ E R Δ C X b (t + 1) p).since := by simp only [mt, node₁, same]
  have prop : ∀ c : Block Pay, E.v ≤ c.view → (c ∈ R.propose p t pay m ↔ c ∈ (post₁ E R Δ C X b t p).props) := by
    have hs : m.since ≠ t := by simp only [mt, node₁]; split_ifs <;> omega
    simp [Simplex.propose, post₁, hs, h0.ne']
  have time : ∀ c, R.timeout t { m with cast := c } = { m with cast := c } := fun c =>
    timeout_none (by simp only [mt, node₁]; split_ifs <;> omega)
  refine And.imp_right (fun h _ => h) ?_
  by_cases h1 : t = E.t + Δ ∧ (p ∈ C ∨ p ∈ X)
  · obtain ⟨rfl, hpc⟩ := h1
    have hv : m.view = E.v := by simp [mv, node₁]; omega
    have none : ∀ s : Vote Pay, E.v ≤ s.view → s ∉ m.cast := fun s hs => by rw [mc s hs]; simp [node₁]; omega
    have h₂ := notarize_some (R := R) (n := m) a x (fun s hs e => none s (hv ▸ e.ge) hs)
      (by rw [hv, ← hb]; exact (mp _ hbv.ge).2 ⟨Nat.lt_succ_self _, hpc, rfl⟩) (by rw [hv]; exact ha)
      (fun q c h hc => by rw [hv, ← hb]; exact (props _ _ (hc.trans hv).ge h).2.2)
    rw [show Block.mk m.view a x = b by rw [hv, hb]] at h₂
    refine step h₁ ((congrArg _ h₂).trans (time _)) nofin ⟨view, since, mp, ms, fun s hs => ?_⟩
      ⟨prop, fun ⟨q, s⟩ hs => ?_⟩
    · simp [node₁, hpc, none s hs, show ¬ 2 * Δ ≤ Δ by omega]
    · change ((q, s) ∈ (∅ : Set _) ∨ q = p ∧ s ∈ insert (Vote.notarize b) m.cast \ m.cast) ↔ _
      rw [mem_new (none (.notarize b) hbv.ge)]
      simp [post₁, hpc, show Δ ≠ 2 * Δ by omega]
  · have h₂ : R.notarize m = m := by
      refine notarize_none (or_iff_not_imp_right.2 fun h => ?_)
      push Not at h
      obtain ⟨q, c, h, hcv⟩ := h
      obtain ⟨h3, h4, rfl⟩ := props _ _ (hge.trans hcv.ge) h
      exact ⟨.notarize c, (mc (.notarize c) hbv.ge).2 (.inl ⟨by simp [h4] at h1; omega, h4, rfl⟩), hcv⟩
    refine step h₁ ((congrArg _ h₂).trans (time m.cast)) nofin ⟨view, since, mp, ms, fun s hs => (mc s hs).trans ?_⟩
      ⟨prop, fun ⟨q, s⟩ _ => ?_⟩
    · simp only [node₁, Set.mem_ofPred_eq]
      refine or_congr (and_congr_left fun h => ?_) (and_congr_left fun h => ?_)
      · simp [h.1] at h1; omega
      · simp [h.1] at h2; omega
    · simp only [post₁, Set.empty_union, Set.mem_ofPred_eq, sdiff_self, Set.bot_eq_empty, Set.mem_empty_iff_false]
      tauto

end LowerBounds.Signer.Lag.Proof
