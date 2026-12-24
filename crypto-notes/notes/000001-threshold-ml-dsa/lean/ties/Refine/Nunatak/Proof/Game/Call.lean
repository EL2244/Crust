import Refine.Nunatak.Proof.Game.Good
import Refine.Nunatak.Proof.ItemsFirst
import Refine.Nunatak.Proof.ItemsSecond
/-! # A call against the model's parties gives what it gives against alone, until a MAC is forged -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-- The states differ in the log alone. -/
def LogEq (s s' : MState) : Prop := s.batches = s'.batches ∧ s.nonces = s'.nonces ∧ s.attempts = s'.attempts
def Honest (c : Corruption) (p : Party) : Prop := ¬ (c.active = true ∧ c.party = p)
def Flying (n : Note) (t : ℕ) : Prop := ∃ u ∈ n.steps, u.attempt = some t
/-- Attempt t was unused in n₀ and is used in n. -/
def Taken (n₀ n : Note) (t : ℕ) : Prop := t < n₀.attempts.length ∧ n₀.attempts[t]!.used = false ∧ n.attempts[t]!.used = true
/-- The note moves on: attempts get used and nonces spent. -/
structure Grows (n₀ n : Note) : Prop where
  batches : n.batches = n₀.batches
  attempts : n.attempts.map ({ · with used := false }) = n₀.attempts.map ({ · with used := false })
  used : ∀ t : ℕ, n₀.attempts[t]!.used = true → n.attempts[t]!.used = true
  spent : ∀ t, n₀.spent t = true → n.spent t = true
  ids : n.nonces.map (·.id) = n₀.nonces.map (·.id)
variable (c : Corruption) (K : Keys) (p : Party) (A : Prop) (msg : Bytes) (S : ℕ → Signer → Prop) (N₀ : Notes) (st₀ : MState)
/-- The attempts that count as spent after the call: those before it, and, in a call for which A holds, those of p that were in
flight or were taken and whose nonce is spent. -/
def Marked (N : Notes) (j : ℕ) (i : Signer) : Prop := S j i ∨ A ∧ (∃ r ∈ st₀.find j, r.2.roles (roleOf i) = p) ∧
  ∃ t < (N₀.party p).attempts.length, N₀.names.attempt ((N₀.party p).id t) = j ∧
    (Flying (N₀.party p) t ∨ Taken (N₀.party p) (N.party p) t) ∧ (N.party p).spent t = true
/-- What a call of p on msg has done since the notes N₀ and the state st₀. -/
structure Since (N : Notes) (st : MState) : Prop where
  others : ∀ p' ≠ p, N.party p' = N₀.party p' ∧ N.approvals p' = N₀.approvals p'
  names : N.names = N₀.names ∧ N.link = N₀.link
  grows : Grows (N₀.party p) (N.party p)
  frame : Frame p st₀ st
  took : ∀ j : ℕ, ∀ r ∈ st.attempts[j]?, ∀ i m, r.batch.roles (roleOf i) = p → r.message i = some m →
    (∃ r₀ ∈ st₀.attempts[j]?, r₀.message i = some m) ∨ A ∧ m = msg ∧
      ∃ t, N₀.names.attempt ((N₀.party p).id t) = j ∧ Taken (N₀.party p) (N.party p) t
  flying : ∀ t, Flying (N.party p) t → Flying (N₀.party p) t ∨ A ∧ Taken (N₀.party p) (N.party p) t
  /-- The marks of p on records that it does not hold stay. -/
  unheld : (∀ a : ℕ, ∀ k ∈ st₀.nonces[a]?, (∀ m ∈ (N₀.party p).nonces, N₀.names.nonce m.id ≠ a) → st.nonces[a]? = some k) ∧
    ∀ j : ℕ, ∀ r ∈ st₀.attempts[j]?, (∀ t < (N₀.party p).attempts.length, N₀.names.attempt ((N₀.party p).id t) ≠ j) →
      st.attempts[j]? = some r
  links : Links c K (Marked p A S N₀ st₀ N) N st

/-- From notes and states that meet P, a run against alone that notes no forgery is a run against the model's parties, which
ends in Q. -/
def Both {α : Type} (prog : Run α) (P : Notes → MState → Prop) (Q : Except Abort α → Notes → MState → Prop) : Prop :=
  ∀ N s₁ s₂, LogEq s₁ s₂ → P N s₂ → ∀ e N' s₁', sem (alone K) prog N s₁ = pure ((e, N'), s₁') →
    (N'.forged = false → ∃ s₂', sem (model c K) prog N s₂ = pure ((e, N'), s₂') ∧ LogEq s₁' s₂' ∧ Q e N' s₂') ∧
    (N'.forged = true → Leaves (fun r => r.1.2.forged = true) (sem (model c K) prog N s₂))
variable {c K}
theorem unforged {α : Type} {prog : Run α} (k : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) prog)
    {h N st e N' st'} (E : sem h prog N st = pure ((e, N'), st')) (f : N'.forged = false) : N.forged = false := by
  by_contra x
  have := leaves_serve (k N 0 (by simpa using x)).leaves h st
  unfold sem at E
  rw [E] at this
  exact absurd this (by simp [Leaves, pure, f])
theorem forged_plain' (w) : Plain w fun N _ => N.forged = true := ⟨fun _ _ _ x => x.forged, fun _ _ _ _ => id⟩
theorem forged_plain : Plain (0, 0) fun N _ => N.forged = true := forged_plain' _
theorem forged_pays : Pays false fun N _ => N.forged = true := fun _ _ _ _ _ x => ⟨Nat.zero_le _, x⟩
theorem forged_forgets : Forgets fun N _ => N.forged = true := fun _ _ _ x => x
theorem Links.forgot {N₁ N' st} (h : Links c K S N₁ st) (f : Forgot p N₁ N') : Links c K S N' st := by
  rcases f with rfl | rfl
  · exact h
  refine ⟨h.ids, h.sealed, fun q z hz => ?_, h.log⟩
  by_cases e : q = p
  · subst e
    rw [upd_party, forget_session] at hz
    rw [upd_party, forget_of_session hz]; exact h.shaped q z hz
  · rw [upd_party_ne _ _ _ e] at hz ⊢; exact h.shaped q z hz
/-- A run from noted forgery stays noted. -/
theorem caught_of_keeps {α : Type} {prog : Run α} (k : Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) prog)
    (h : Host) {N : Notes} (f : N.forged = true) (st : MState) : Leaves (fun r => r.1.2.forged = true) (sem h prog N st) :=
  leaves_serve (k N 0 f).leaves h st
theorem Both.bind {α β : Type} {x : Run α} {f : α → Run β} {P Q R} (h : Both c K x P Q)
    (hf : ∀ a, Both c K (f a) (Q (.ok a)) R) (err : ∀ e N s, Q (.error e) N s → R (.error e) N s)
    (k : ∀ a, Keeps false (fun N _ => N.forged = true) (fun N _ => N.forged = true) (f a)) : Both c K (x >>= f) P R := by
  intro N s₁ s₂ l i e N' s₁' E
  rcases sem_bind_cases _ _ _ E with ⟨a, N₁, t₁, E₁, E₂⟩ | ⟨a, rfl, E₁⟩
  · obtain ⟨h₁, h₂⟩ := h N s₁ s₂ l i _ _ _ E₁
    cases u : N₁.forged
    · obtain ⟨t₂, F₁, l₁, q⟩ := h₁ u
      obtain ⟨g₁, g₂⟩ := hf a N₁ t₁ t₂ l₁ q _ _ _ E₂
      exact ⟨fun v => (g₁ v).imp fun s₂' x => ⟨(sem_bind_ok _ _ _ F₁).trans x.1, x.2⟩,
        fun v => (sem_bind_ok _ _ _ F₁) ▸ g₂ v⟩
    · refine ⟨fun v => absurd (unforged (k a) E₂ v) (by simp [u]), fun _ => ?_⟩
      rw [sem_bind]
      exact leaves_bind (h₂ u) fun r x => by
        obtain ⟨⟨o, N₂⟩, t₂⟩ := r
        cases o with
        | ok b => exact caught_of_keeps (k b) _ x _
        | error e => exact x
  · obtain ⟨h₁, h₂⟩ := h N s₁ s₂ l i _ _ _ E₁
    refine ⟨fun u => (h₁ u).imp fun t₂ x => ⟨sem_bind_error _ _ _ x.1, x.2.1, err _ _ _ x.2.2⟩, fun u => ?_⟩
    rw [sem_bind]
    exact leaves_bind (h₂ u) fun r x => by
      obtain ⟨⟨o, N₂⟩, t₂⟩ := r
      cases o with
      | ok b => exact caught_of_keeps (k b) _ x _
      | error e => exact x

/-- The start of a call. -/
theorem Since.start {N st} (h : Links c K S N st) : Since c K p A msg S N st N st :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, fun _ => id, fun _ => id, rfl⟩, .refl p st, fun _ r e _ _ _ x => .inl ⟨r, e, x⟩,
    fun _ => .inl, ⟨fun _ _ e _ => e, fun _ _ e _ => e⟩, h.ids, h.sealed, h.shaped,
    h.log.moves (.refl st) (fun _ _ => .inl) (more := []) rfl fun _ x => by cases x⟩

variable {p}
/-- The start of a call of an honest party, whose notes are sound. -/
abbrev Start (N : Notes) (st : MState) : Prop := N = N₀ ∧ st = st₀ ∧ Sound p (N.party p) N.names st ∧ Links c K S N st

end Refine.Nunatak.Code
