import Refine.Nunatak.Proof.Game.Call
/-! # What the lockstep of a call shares: states equal up to the log, and the rules of Both -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {s₁ s₂ s₃ : MState} {p : Party} {n : Note} {M : Names}

/-! ## States equal up to the log -/

theorem LogEq.refl (s : MState) : LogEq s s := ⟨rfl, rfl, rfl⟩
theorem LogEq.symm (h : LogEq s₁ s₂) : LogEq s₂ s₁ := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem LogEq.trans (h : LogEq s₁ s₂) (h' : LogEq s₂ s₃) : LogEq s₁ s₃ :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem LogEq.eq (h : LogEq s₁ s₂) : s₁ = { s₂ with log := s₁.log } := by
  obtain ⟨a, b, c⟩ := h; cases s₁; cases s₂; simp_all
theorem LogEq.put (h : LogEq s₁ s₂) (j : ℕ) (r : Protocol.AttemptRec etaMac) (k : Protocol.NonceRec) (m₁ m₂ : Log) :
    LogEq (s₁.put j r k m₁) (s₂.put j r k m₂) := by
  obtain ⟨a, b, c⟩ := h; exact ⟨a, by simp [State.put, b], by simp [State.put, c]⟩
theorem LogEq.put' (s : MState) (j : ℕ) (r : Protocol.AttemptRec etaMac) (k : Protocol.NonceRec) (m₁ m₂ : Log) :
    LogEq (s.put j r k m₁) (s.put j r k m₂) := (LogEq.refl s).put j r k m₁ m₂
theorem LogEq.endSession (h : LogEq s₁ s₂) (p : Party) : LogEq (s₁.endSession p) (s₂.endSession p) := by
  obtain ⟨a, b, c⟩ := h; exact ⟨a, by simp [State.endSession, b], c⟩
theorem LogEq.find (h : LogEq s₁ s₂) (j : ℕ) : s₁.find j = s₂.find j := by simp [State.find, h.2.1, h.2.2]
theorem LogEq.abort (h : LogEq s₁ s₂) (c c' : Corruption) (ρ : Roles) (i : Signer) (hc : ¬ c.At ρ (roleOf i))
    (hc' : ¬ c'.At ρ (roleOf i)) : LogEq (s₁.abort c ρ i) (s₂.abort c' ρ i) := by
  rw [State.abort, State.abort, if_neg hc, if_neg hc']; exact h.endSession _
/-- The relations of the notes read no log. -/
theorem _root_.Refine.Nunatak.Sound.logEq (h : Sound p n M s₁) (e : LogEq s₁ s₂) : Sound p n M s₂ := by
  rw [e.symm.eq]; exact ⟨h.names, h.apart, h.counts, h.nonces, h.attempts, h.session, h.live⟩
theorem _root_.Refine.Nunatak.Ends.logEq (h : Ends p n M s₁) (e : LogEq s₁ s₂) : Ends p n M s₂ := by
  rw [e.symm.eq]; exact ⟨h.names, h.apart, h.counts, h.nonces, h.attempts⟩
theorem _root_.Refine.Nunatak.Fine.logEq {α : Type} {o : Outcome α} {s : MState} (h : Fine p o) (e : LogEq o.2 s) : Fine p ((o.1, s) : Outcome α) := by
  unfold Fine at *
  split at h <;> rename_i x <;> simp only [x]
  exacts [h.logEq e, ⟨h.1.logEq e, h.2⟩]
theorem Frame.logEq {st : MState} (h : Frame p st s₁) (e : LogEq s₁ s₂) : Frame p st s₂ := by
  rw [e.symm.eq]; exact ⟨h.batches, h.lengths, h.nonces, h.attempts⟩
theorem Moves.logEq {st : MState} (h : Moves st s₁) (e : LogEq s₁ s₂) : Moves st s₂ := fun j r k f => by
  rw [← e.find]; exact h j r k f
theorem Entry.logEq {E} (h : Entry M s₁ E) (e : LogEq s₁ s₂) : Entry M s₂ E := by
  obtain ⟨a, b, r, k, d, x, f, y⟩ := h; exact ⟨a, b, r, k, d, x, e.find _ ▸ f, y⟩

/-! ## The rules of Both -/

variable {c : Corruption} {K : Keys} {α β : Type} {P P' : Notes → MState → Prop} {Q Q' : Except Abort α → Notes → MState → Prop}
theorem Both.mono {x : Run α} (h : Both c K x P Q) (a : ∀ N s, P' N s → P N s) (b : ∀ e N s, Q e N s → Q' e N s) :
    Both c K x P' Q' := fun N s₁ s₂ l i e N' s₁' E => by
  obtain ⟨h₁, h₂⟩ := h N s₁ s₂ l (a _ _ i) e N' s₁' E
  exact ⟨fun u => (h₁ u).imp fun s₂' x => ⟨x.1, x.2.1, b _ _ _ x.2.2⟩, h₂⟩
/-- A program whose runs on both hosts are given: the same results and notes, and the states up to the log. -/
theorem Both.of_eq {x : Run α} (h : ∀ N s₁ s₂, LogEq s₁ s₂ → P N s₂ → ∃ o₁ o₂, sem (alone K) x N s₁ = Pure.pure o₁ ∧
    sem (model c K) x N s₂ = Pure.pure o₂ ∧ o₁.1 = o₂.1 ∧ LogEq o₁.2 o₂.2 ∧ (o₁.1.2.forged = false → Q o₂.1.1 o₂.1.2 o₂.2)) :
    Both c K x P Q := fun N s₁ s₂ l i e N' s₁' E => by
  obtain ⟨o₁, ⟨⟨o, N₂⟩, s₂'⟩, E₁, F, a, b, q⟩ := h N s₁ s₂ l i
  rw [E₁] at E
  obtain rfl := (pure_inj).1 E
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj a
  refine ⟨fun u => ⟨s₂', F, b, q u⟩, fun u => ?_⟩
  rw [F]; exact u
theorem Both.pure (a : α) (h : ∀ N s, P N s → Q (.ok a) N s) : Both c K (Pure.pure a) P Q :=
  Both.of_eq fun N s₁ s₂ l i => ⟨_, _, rfl, rfl, rfl, l, fun _ => h N s₂ i⟩
theorem Both.throw (a : Abort) (h : ∀ N s, P N s → Q (.error a) N s) : Both c K (throw a : Run α) P Q :=
  Both.of_eq fun N s₁ s₂ l i => ⟨_, _, rfl, rfl, rfl, l, fun _ => h N s₂ i⟩
theorem Both.ite (d : Prop) [Decidable d] {x y : Run α} (hx : d → Both c K x P Q) (hy : ¬ d → Both c K y P Q) :
    Both c K (if d then x else y) P Q := by split <;> rename_i e; exacts [hx e, hy e]
/-- A step that changes only the notes. -/
theorem Both.notes {x : Run α} (f : Notes → Except Abort α × Notes) (hx : ∀ h N s, sem h x N s = Pure.pure (f N, s))
    (q : ∀ N s, P N s → Q (f N).1 (f N).2 s) : Both c K x P Q :=
  Both.of_eq fun N s₁ s₂ l i => ⟨_, _, hx _ _ _, hx _ _ _, rfl, l, fun _ => q N s₂ i⟩
/-- A program read off the notes. -/
theorem Both.read {f : Notes → Run α} (h : ∀ N₀, Both c K (f N₀) (fun N s => N = N₀ ∧ P N s) Q) :
    Both c K (MonadState.get >>= f) P Q := fun N s₁ s₂ l i e N' s₁' E => by
  rw [sem_bind_ok _ _ _ (sem_get _ _ _)] at E ⊢
  exact h N N s₁ s₂ l ⟨rfl, i⟩ e N' s₁' E
theorem Both.readMe {p : Party} {f : Note → Run α} (h : ∀ n₀, Both c K (f n₀) (fun N s => N.party p = n₀ ∧ P N s) Q) :
    Both c K (Wire.me p >>= f) P Q := fun N s₁ s₂ l i e N' s₁' E => by
  rw [sem_bind_ok _ _ _ (sem_me _ _ _ p)] at E ⊢
  exact h (N.party p) N s₁ s₂ l ⟨rfl, i⟩ e N' s₁' E
theorem Both.tryCatch {x : Run α} {f : Abort → Run α} {R : Except Abort α → Notes → MState → Prop} (h : Both c K x P Q)
    (hf : ∀ a, Both c K (f a) (Q (.error a)) R) (ok : ∀ a N s, Q (.ok a) N s → R (.ok a) N s)
    (k : ∀ a, Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) (f a)) :
    Both c K (tryCatch x f) P R := by
  intro N s₁ s₂ l i e N' s₁' E
  rw [sem_tryCatch] at E
  obtain ⟨⟨⟨r, N₁⟩, t₁⟩, E₁, E₂⟩ := bind_eq_pure E
  obtain ⟨h₁, h₂⟩ := h N s₁ s₂ l i _ _ _ E₁
  have caught (u : N₁.forged = true) : Leaves (fun r => r.1.2.forged = true) (sem (model c K) (MonadExcept.tryCatch x f) N s₂) := by
    rw [sem_tryCatch]
    exact leaves_bind (h₂ u) fun r x => by
      obtain ⟨⟨o, N₂⟩, t₂⟩ := r
      cases o with
      | ok b => exact x
      | error a => exact caught_of_keeps (k a) _ x _
  cases r with
  | ok a =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj ((pure_inj).1 E₂)
    refine ⟨fun u => (h₁ u).imp fun t₂ x => ⟨by rw [sem_tryCatch, x.1]; rfl, x.2.1, ok _ _ _ x.2.2⟩, caught⟩
  | error a =>
    cases u : N₁.forged
    · obtain ⟨t₂, F, l', q⟩ := h₁ u
      obtain ⟨g₁, g₂⟩ := hf a N₁ t₁ t₂ l' q e N' s₁' E₂
      refine ⟨fun v => (g₁ v).imp fun s₂' x => ⟨by rw [sem_tryCatch, F]; exact x.1, x.2⟩, fun v => ?_⟩
      rw [sem_tryCatch, F]; exact g₂ v
    · exact ⟨fun v => absurd (unforged (k a) E₂ v) (by simp [u]), fun _ => caught u⟩
/-- A call that ends by forgetting. -/
theorem Both.thenForget {p : Party} {x : Run α} (h : Both c K x P Q) :
    Both c K (thenForget p x) P fun e N s => ∃ N₁, N = N₁.upd p Note.forget ∧ Q e N₁ s := by
  intro N s₁ s₂ l i e N' s₁' E
  obtain ⟨N₁, E₁, rfl⟩ := sem_thenForget_cases _ _ _ p E
  obtain ⟨h₁, h₂⟩ := h N s₁ s₂ l i _ _ _ E₁
  refine ⟨fun u => (h₁ u).imp fun s₂' y => ⟨sem_thenForget _ _ _ p y.1, y.2.1, N₁, rfl, y.2.2⟩, fun u => ?_⟩
  rw [sem_thenForget']
  exact leaves_bind (h₂ u) fun _ y => y
/-- An invariant of the notes that every run keeps. -/
theorem Both.keeping {x : Run α} (h : Both c K x P Q) {I : Notes → Prop} (k : Keeps false (fun N _ => I N) (fun N _ => I N) x) :
    Both c K x (fun N s => P N s ∧ I N) fun e N s => Q e N s ∧ I N := fun N s₁ s₂ l i e N' s₁' E =>
  (h N s₁ s₂ l i.1 e N' s₁' E).imp_left fun a u => (a u).imp fun _ y => ⟨y.1, y.2.1, y.2.2, keeps_of k i.2 E⟩
/-- From notes that already show a forgery. -/
theorem Both.forged {x : Run α} (k : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) x) :
    Both c K x (fun N s => P N s ∧ N.forged = true) Q := fun N s₁ s₂ l i e N' s₁' E =>
  ⟨fun u => absurd (unforged k E u) (by simp [i.2]), fun _ => caught_of_keeps k _ i.2 _⟩
/-- A case split on the notes. -/
theorem Both.split {x : Run α} (d : Notes → Prop) (h₁ : Both c K x (fun N s => P N s ∧ d N) Q)
    (h₂ : Both c K x (fun N s => P N s ∧ ¬ d N) Q) : Both c K x P Q := fun N s₁ s₂ l i =>
  if e : d N then h₁ N s₁ s₂ l ⟨i, e⟩ else h₂ N s₁ s₂ l ⟨i, e⟩
/-- A program whose run from notes that pass a test is its run from the flagged notes g N. -/
theorem Both.flagged {x : Run α} (k : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) x)
    (pass : Notes → Prop) (g : Notes → Notes) (e : ∀ h N s, pass N → sem h x N s = sem h x (g N) s)
    (main : Both c K x (fun N s => P N s ∧ (pass N → (g N).forged = false)) Q) : Both c K x P Q := by
  intro N s₁ s₂ l i o N' s₁' E
  by_cases d : pass N ∧ (g N).forged = true
  · rw [e _ _ _ d.1] at E ⊢
    exact ⟨fun u => absurd (unforged k E u) (by simp [d.2]), fun _ => caught_of_keeps k _ d.2 _⟩
  · exact main N s₁ s₂ l ⟨i, fun y => by simpa [y] using d⟩ o N' s₁' E
/-- A receive that passes may be run from the notes that it flags. -/
theorem sem_receive_flag (h : Host) (N : Notes) (st : MState) (mac : Mac) (c : Corruption) (p : Party) (t : ℕ) (s : String)
    (len : ℕ) (log x : Bytes) (f : Unit → Run α) (a : x.length = len) (b : (N.linkAt mac p t).Sealed s log x) :
    sem h (receive mac c p t s len log x >>= f) N st =
      sem h (receive mac c p t s len log x >>= f) (N.flag c p t s (log ++ x.take (len - 32))) st := by
  have i : (N.flag c p t s (log ++ x.take (len - 32))).flag c p t s (log ++ x.take (len - 32)) =
      N.flag c p t s (log ++ x.take (len - 32)) := by
    by_cases y : (N.party p).Pair c t ∧ (((N.party p).id t).1, s, log ++ x.take (len - 32)) ∉ N.sealed
    · have e : N.flag c p t s (log ++ x.take (len - 32)) = { N with forged := true } := if_pos y
      rw [e]; exact if_pos y
    · have e : N.flag c p t s (log ++ x.take (len - 32)) = N := if_neg y
      rw [e, e]
  rw [sem_bind, sem_bind, Refine.Nunatak.sem_receive', Refine.Nunatak.sem_receive', flag_linkAt, if_neg (not_not.2 a),
    if_neg (not_not.2 b), if_neg (not_not.2 a), if_neg (not_not.2 b), i]
/-- A fact that the precondition gives. -/
theorem Both.assume {x : Run α} (φ : Prop) (h : ∀ N s, P N s → φ) (k : φ → Both c K x P Q) : Both c K x P Q :=
  fun N s₁ s₂ l i => k (h N s₂ i) N s₁ s₂ l i
/-- The start of a call, with its premises taken out. -/
theorem Both.start {p : Party} {S N₀ st₀} {x : Run α} (h : Sound p (N₀.party p) N₀.names st₀ → Links c K S N₀ st₀ →
    Both c K x (fun N s => N = N₀ ∧ s = st₀) Q) : Both c K x (Start S N₀ st₀ (c := c) (K := K) (p := p)) Q := by
  rintro N s₁ s₂ l ⟨rfl, rfl, a, b⟩
  exact h a b N s₁ s₂ l ⟨rfl, rfl⟩
theorem Both.mapM {γ : Type} {f : γ → Run β} (l : List γ) (I : List γ → List β → Notes → MState → Prop)
    (E : Except Abort (List β) → Notes → MState → Prop) (step : ∀ a rest done,
      Both c K (f a) (I (a :: rest) done) fun e N s => match e with | .ok b => I rest (done ++ [b]) N s | .error x => E (.error x) N s)
    (fin : ∀ done N s, I [] done N s → E (.ok done) N s)
    (k : ∀ a, Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) (f a)) :
    ∀ done, Both c K (do let m ← l.mapM f; Pure.pure (done ++ m)) (I l done) E := by
  induction l with
  | nil =>
    intro done
    simp only [List.mapM_nil, pure_bind, List.append_nil]
    exact Both.pure (c := c) (K := K) done fun N s i => fin done N s i
  | cons a l ih =>
    intro done
    rw [List.mapM_cons]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine (step a l done).bind (fun b => ?_) (fun e N s x => x) fun b => ?_
    · have := ih (done ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      exact this
    · exact fun N n i => (Keeps.mapM (cnt := false) l fun a => k a).bind (fun _ => Keeps.pure _) N n i

end Refine.Nunatak.Code
