import Refine.Graupel.Proof.GameRel
/-! # Moves of the relation along one run -/
noncomputable section
namespace Refine.Graupel.GameStepWBase
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
open Refine.Graupel Refine.Graupel.Deployment

variable {D : Deployment}

theorem after_ok {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {y : α}
    (h : call = .ok (.Ok y)) : after call f e = f y := by
  have hx : ∃ y, call = .ok (.Ok y) := ⟨y, h⟩
  have e : y = hx.choose := by
    have h2 := hx.choose_spec
    have h3 : (Result.ok (core.result.Result.Ok y) : Result _) = .ok (.Ok hx.choose) := h.symm.trans h2
    rw [Result.ok.injEq] at h3
    cases h3; rfl
  simp only [after, dif_pos hx, ← e]
theorem after_err {α ε : Type} {call : Result (core.result.Result α ε)} {f : α → D.Outcome} {e : D.Outcome} {k : ε}
    (h : call = .ok (.Err k)) : after call f e = e := by
  have hx : ¬ ∃ y, call = .ok (.Ok y) := by rintro ⟨y, hy⟩; rw [h, Result.ok.injEq] at hy; cases hy
  simp only [after, dif_neg hx]

theorem vector_some (y : Bytes) (hy : y.length + 321 ≤ Usize.max) :
    ∃ v, vector y = some v ∧ v.val = unbytes y := ⟨_, dif_pos hy, alloc.vec.Vec.from_val _ _⟩

variable (O : Table')
/-- HeldRel reads the batch map only at the batch that the phase holds. -/
theorem heldRel_congr {p : Secrets} {hp : D.Dealt O p} {hi : p.id.val < D.N} {h : D.Held} {run : Run D.E} {ph : Phase}
    {b b' : Digest → Option (Batch D.E)} (e : ∀ rid, ph.holds = some rid → b rid = b' rid) :
    D.HeldRel O p hp hi h run ph b ↔ D.HeldRel O p hp hi h run ph b' := by
  cases h <;> cases ph <;> simp_all [HeldRel, Phase.holds]

theorem holds_of_session {ph : Phase} {rid : Digest} (h : ph.session = some rid) : ph.holds = some rid := by
  cases ph <;> simp_all [Phase.session, Phase.holds]

/-- Run r moves to a new held value and phase that holds the same batch, and the model's batch map does not change. -/
theorem rel_run {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hi : p.id.val < D.N) (h' : D.Held)
    (run' : Run D.E) (ph' : Phase) (hnew : D.HeldRel O p hr.dealt hi h' run' ph' s.batch)
    (hholds : ph'.holds = (ph r).holds) (hsession : ph'.session = (ph r).session) :
    D.PartyRel O p { m with run := update m.run r h' } (s.put r run') (update ph r ph') rd (update started r True) where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' hr' := by
    by_cases e : r' = r
    · subst e; simp at hr'
    · simp only [update_of_ne e] at hr' ⊢
      simpa [State.put, update_of_ne e] using hr.fresh r' hr'
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simpa [State.put] using hnew
    · simpa [State.put, update_of_ne e] using hr.runs r' hi'
  outside h := absurd hi (not_lt.2 h)
  seen := hr.seen
  ready := hr.ready
  task := hr.task
  held r' rid h := by
    by_cases e : r' = r
    · subst e; simp only [update_self] at h; exact hr.held r' rid (hholds ▸ h)
    · simp only [update_of_ne e] at h; exact hr.held r' rid h
  away rid h h' := by
    obtain ⟨r', hr'⟩ := hr.away rid h h'
    refine ⟨r', ?_⟩
    by_cases e : r' = r
    · subst e; simpa [hsession] using hr'
    · simpa [update_of_ne e] using hr'
  unique r₁ r₂ rid h₁ h₂ := by
    have k : ∀ r'', (update ph r ph' r'').holds = (ph r'').holds := fun r'' => by
      by_cases e : r'' = r
      · subst e; simpa using hholds
      · simp [update_of_ne e]
    exact hr.unique r₁ r₂ rid (k r₁ ▸ h₁) (k r₂ ▸ h₂)

/-- Run r ends, and the model drops the batch that it held. -/
theorem rel_drop {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (rid : Digest) (hh : (ph r).holds = some rid) :
    D.PartyRel O p { m with run := update m.run r .idle } ((s.put r .idle).store rid .dropped) (update ph r .idle) rd
      (update started r True) where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' hr' := by
    by_cases e : r' = r
    · subst e; simp at hr'
    · simp only [update_of_ne e] at hr' ⊢
      simpa [State.put, State.store, update_of_ne e] using hr.fresh r' hr'
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simp [HeldRel]
    · have k := hr.runs r' hi'
      simp only [update_of_ne e, State.put, State.store]
      refine (heldRel_congr O fun rid' h' => ?_).1 k
      have : rid' ≠ rid := fun e' => e (hr.unique r' r rid' h' (e' ▸ hh))
      simp [update_of_ne this]
  outside h := by
    obtain ⟨h1, h2⟩ := hr.outside h
    have := (h1 r).2; rw [this] at hh; simp [Phase.holds] at hh
  seen rid' := by
    by_cases e : rid' = rid
    · subst e; simp [State.store, hr.held r rid' hh]
    · simpa [State.store, State.put, update_of_ne e] using hr.seen rid'
  ready rid' b hb := by
    have e : rid' ≠ rid := fun e => by subst e; rw [hr.held r rid' hh] at hb; cases hb
    simpa [State.store, State.put, update_of_ne e] using hr.ready rid' b hb
  task := hr.task
  held r' rid' h := by
    by_cases e : r' = r
    · subst e; simp [Phase.holds] at h
    · simp only [update_of_ne e] at h; exact hr.held r' rid' h
  away rid' h h' := by
    by_cases e : rid' = rid
    · subst e; simp [State.store] at h'
    · simp only [State.store, State.put, update_of_ne e] at h'
      obtain ⟨r', hr'⟩ := hr.away rid' h h'
      refine ⟨r', ?_⟩
      by_cases e' : r' = r
      · subst e'; rw [holds_of_session hr'] at hh; simp at hh; exact absurd hh e
      · simpa [update_of_ne e'] using hr'
  unique r₁ r₂ rid' h₁ h₂ := by
    by_cases e₁ : r₁ = r
    · subst e₁; simp [Phase.holds] at h₁
    by_cases e₂ : r₂ = r
    · subst e₂; simp [Phase.holds] at h₂
    simp only [update_of_ne e₁, update_of_ne e₂] at h₁ h₂
    exact hr.unique r₁ r₂ rid' h₁ h₂

/-- A refused command changes nothing but the runs that count as started. -/
theorem rel_same {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) :
    D.PartyRel O p m s ph rd (update started r True) :=
  { hr with
    fresh := fun r' hr' => hr.fresh r' fun k => by
      by_cases e : r' = r
      · subst e; simp at hr'
      · simp only [update_of_ne e] at hr'; exact hr' k }

/-- Run r ends and gives its batch back. -/
theorem rel_back {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hi : p.id.val < D.N) (rid : Digest)
    (hh : (ph r).holds = some rid) (b : party.Batch D.Eng D.Blk D.Att) (hb : dig b.id = rid) (t : Task) (view : Digest)
    (bodies : Bodies) (kept : ByAttempt (Kept D.E)) (hs : s.batch rid = some (.ready t view bodies kept))
    (hR : (D.setting O p hr.dealt hi).Ready b (s.batch rid)) :
    D.PartyRel O p { m with run := update m.run r .idle, batch := update m.batch rid (some (some b)) } (s.put r .idle)
      (update ph r .idle) (update rd rid (some t)) (update started r True) where
  secrets := hr.secrets
  dealt := hr.dealt
  share := hr.share
  table := hr.table
  handle := hr.handle
  fresh r' hr' := by
    by_cases e : r' = r
    · subst e; simp at hr'
    · simp only [update_of_ne e] at hr' ⊢
      simpa [State.put, update_of_ne e] using hr.fresh r' hr'
  runs r' hi' := by
    by_cases e : r' = r
    · subst e; simp [HeldRel]
    · simpa [State.put, update_of_ne e] using hr.runs r' hi'
  outside h := absurd hi (not_lt.2 h)
  seen rid' := by
    by_cases e : rid' = rid
    · subst e; simp [State.put, hs]
    · simpa [State.put, update_of_ne e] using hr.seen rid'
  ready rid' b' hb' := by
    by_cases e : rid' = rid
    · subst e
      simp only [update_self, Option.some.injEq] at hb'
      subst hb'
      exact ⟨hi, t, view, bodies, kept, update_self .., hb, hs, hR⟩
    · simp only [update_of_ne e] at hb' ⊢
      exact hr.ready rid' b' hb'
  task rid' t' h := by
    by_cases e : rid' = rid
    · subst e; exact ⟨b, update_self ..⟩
    · simp only [update_of_ne e] at h ⊢; exact hr.task rid' t' h
  held r' rid' h := by
    by_cases e : r' = r
    · subst e; simp [Phase.holds] at h
    · simp only [update_of_ne e] at h
      have : rid' ≠ rid := fun e' => e (hr.unique r' r rid' h (e' ▸ hh))
      simp only [update_of_ne this]; exact hr.held r' rid' h
  away rid' h h' := by
    by_cases e : rid' = rid
    · subst e; simp at h
    · simp only [update_of_ne e] at h
      obtain ⟨r', hr'⟩ := hr.away rid' h h'
      refine ⟨r', ?_⟩
      by_cases e' : r' = r
      · subst e'; rw [holds_of_session hr'] at hh; simp at hh; exact absurd hh e
      · simpa [update_of_ne e'] using hr'
  unique r₁ r₂ rid' h₁ h₂ := by
    by_cases e₁ : r₁ = r
    · subst e₁; simp [Phase.holds] at h₁
    by_cases e₂ : r₂ = r
    · subst e₂; simp [Phase.holds] at h₂
    simp only [update_of_ne e₁, update_of_ne e₂] at h₁ h₂
    exact hr.unique r₁ r₂ rid' h₁ h₂

/-- Run r takes a batch that no run held. -/
theorem rel_take {p : Secrets} {m : D.Machine} {s : State D.E} {ph : ℕ → Phase} {rd : Digest → Option Task}
    {started : ℕ → Prop} (hr : D.PartyRel O p m s ph rd started) (r : ℕ) (hi : p.id.val < D.N) (rid : Digest)
    (hidle : ph r = .idle) (b : party.Batch D.Eng D.Blk D.Att) (hb : m.batch rid = some (some b))
    (st : party.WOpened D.Eng D.Blk D.Att) (run' : Run D.E) (batch' : Batch D.E) (t : Task) (I : Finset Attempt)
    (hnew : D.HeldRel O p hr.dealt hi (.requested st) run' (.requested t rid I) (update s.batch rid (some batch'))) :
    D.PartyRel O p { m with run := update m.run r (.requested st), batch := update m.batch rid (some none) }
      ((s.put r run').store rid batch') (update ph r (.requested t rid I)) (update rd rid none) (update started r True) := by
  have free : ∀ r' rid', (ph r').holds = some rid' → rid' ≠ rid := fun r' rid' h e => by
    subst e; rw [hr.held r' rid' h] at hb; cases hb
  refine ⟨hr.secrets, hr.dealt, hr.share, hr.table, hr.handle, fun r' hr' => ?_, fun r' hi' => ?_,
    fun h => absurd hi (not_lt.2 h), fun rid' => ?_, fun rid' b' hb' => ?_, fun rid' t' h => ?_, fun r' rid' h => ?_,
    fun rid' h h' => ?_, fun r₁ r₂ rid' h₁ h₂ => ?_⟩
  · by_cases e : r' = r
    · subst e; simp at hr'
    · simp only [update_of_ne e] at hr' ⊢
      simpa [State.put, State.store, update_of_ne e] using hr.fresh r' hr'
  · by_cases e : r' = r
    · subst e; simpa [State.put, State.store] using hnew
    · simp only [update_of_ne e, State.put, State.store]
      exact (heldRel_congr O fun rid' h' => by simp [update_of_ne (free r' rid' h')]).1 (hr.runs r' hi')
  · by_cases e : rid' = rid
    · subst e; simp [State.store]
    · simpa [State.store, State.put, update_of_ne e] using hr.seen rid'
  · by_cases e : rid' = rid
    · subst e; simp at hb'
    · simp only [update_of_ne e] at hb'
      simpa [State.store, State.put, update_of_ne e] using hr.ready rid' b' hb'
  · by_cases e : rid' = rid
    · subst e; simp at h
    · simp only [update_of_ne e] at h ⊢; exact hr.task rid' t' h
  · by_cases e : r' = r
    · subst e; simp [Phase.holds] at h; subst h; simp
    · simp only [update_of_ne e] at h
      simp only [update_of_ne (free r' rid' h)]; exact hr.held r' rid' h
  · by_cases e : rid' = rid
    · subst e; exact ⟨r, by simp [Phase.session]⟩
    · simp only [update_of_ne e] at h
      simp only [State.store, State.put, update_of_ne e] at h'
      obtain ⟨r', hr'⟩ := hr.away rid' h h'
      refine ⟨r', ?_⟩
      by_cases e' : r' = r
      · subst e'; simp [hidle, Phase.session] at hr'
      · simpa [update_of_ne e'] using hr'
  · by_cases e₁ : r₁ = r <;> by_cases e₂ : r₂ = r
    · rw [e₁, e₂]
    · subst e₁; simp only [update_self, update_of_ne e₂, Phase.holds, Option.some.injEq] at h₁ h₂
      exact absurd h₁.symm (free r₂ rid' h₂)
    · subst e₂; simp only [update_self, update_of_ne e₁, Phase.holds, Option.some.injEq] at h₁ h₂
      exact absurd h₂.symm (free r₁ rid' h₁)
    · simp only [update_of_ne e₁, update_of_ne e₂] at h₁ h₂
      exact hr.unique r₁ r₂ rid' h₁ h₂
end Refine.Graupel.GameStepWBase
