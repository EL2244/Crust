import Refine.Nunatak.Proof.Model
/-! # The small programs of Statement.Wire as functions on notes -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

namespace Wire
def NonceNote.dropped (m : NonceNote) : NonceNote := { m with spent := true, busy := false }
def Note.mark (n : Note) (t : ℕ) (f : NonceNote → NonceNote) : Note :=
  { n with nonces := n.nonces.modify n.attempts[t]!.nonce f }
def Note.drop (n : Note) (t : ℕ) : Note := n.mark t NonceNote.dropped
def Note.free (n : Note) (t : ℕ) : Note := n.mark t ({ · with busy := false })
def Note.use (n : Note) (t : ℕ) : Note :=
  Note.mark { n with attempts := n.attempts.modify t ({ · with used := true }) } t ({ · with busy := true })
def Note.inSession (n : Note) (f : Session → Session) : Note := { n with session := n.session.map f }
def Note.onSteps (n : Note) (g : List Stage → List Stage) : Note := n.inSession fun z => { z with steps := g z.steps }
def Note.dropStage (n : Note) (u : Stage) : Note := u.attempt.elim n n.drop
def Note.steps (n : Note) : List Stage := n.session.elim [] (·.steps)
/-- The note after the session ends. -/
def Note.finish (n : Note) : Note := { n.steps.foldl Note.dropStage n with session := none }
def Notes.upd (N : Notes) (p : Party) (f : Note → Note) : Notes := { N with party := update N.party p (f (N.party p)) }
def Notes.seal (N : Notes) (sid : Bytes) (purpose : String) (data : Bytes) : Notes :=
  { N with sealed := (sid, purpose, data) :: N.sealed }
/-- Both signers of attempt t are honest. -/
def Note.Pair (n : Note) (c : Corruption) (t : ℕ) : Prop := ∃ r ∈ n.roles t, c.active = true → r.dealer.val = c.party
def Notes.flag (N : Notes) (c : Corruption) (p : Party) (t : ℕ) (purpose : String) (data : Bytes) : Notes :=
  if (N.party p).Pair c t ∧ (((N.party p).id t).1, purpose, data) ∉ N.sealed then { N with forged := true } else N
def Notes.linkAt (N : Notes) (mac : Mac) (p : Party) (t : ℕ) : Link := ⟨mac, N.link ((N.party p).id t).1⟩

variable (N : Notes) (p : Party) (f g : Note → Note)
@[simp] theorem upd_party : (N.upd p f).party p = f (N.party p) := by simp [Notes.upd]
theorem upd_party_ne {p' : Party} (h : p' ≠ p) : (N.upd p f).party p' = N.party p' := by simp [Notes.upd, h]
@[simp] theorem upd_upd : (N.upd p f).upd p g = N.upd p (g ∘ f) := by simp [Notes.upd]
@[simp] theorem upd_names : (N.upd p f).names = N.names := rfl
@[simp] theorem upd_link : (N.upd p f).link = N.link := rfl
@[simp] theorem upd_sealed : (N.upd p f).sealed = N.sealed := rfl
@[simp] theorem upd_forged : (N.upd p f).forged = N.forged := rfl
@[simp] theorem upd_approvals : (N.upd p f).approvals = N.approvals := rfl
@[simp] theorem upd_kept : (N.upd p f).kept = N.kept := rfl
theorem upd_id : N.upd p id = N := by simp [Notes.upd]
section
variable (sid : Bytes) (s : String) (d : Bytes) (c : Corruption) (t : ℕ)
@[simp] theorem seal_party : (N.seal sid s d).party = N.party := rfl
@[simp] theorem seal_names : (N.seal sid s d).names = N.names := rfl
@[simp] theorem seal_link : (N.seal sid s d).link = N.link := rfl
@[simp] theorem seal_approvals : (N.seal sid s d).approvals = N.approvals := rfl
@[simp] theorem seal_forged : (N.seal sid s d).forged = N.forged := rfl
@[simp] theorem seal_kept : (N.seal sid s d).kept = N.kept := rfl
@[simp] theorem seal_sealed : (N.seal sid s d).sealed = (sid, s, d) :: N.sealed := rfl
@[simp] theorem flag_party : (N.flag c p t s d).party = N.party := by unfold Notes.flag; split <;> rfl
@[simp] theorem flag_names : (N.flag c p t s d).names = N.names := by unfold Notes.flag; split <;> rfl
@[simp] theorem flag_link : (N.flag c p t s d).link = N.link := by unfold Notes.flag; split <;> rfl
@[simp] theorem flag_approvals : (N.flag c p t s d).approvals = N.approvals := by unfold Notes.flag; split <;> rfl
@[simp] theorem flag_kept : (N.flag c p t s d).kept = N.kept := by unfold Notes.flag; split <;> rfl
@[simp] theorem flag_sealed : (N.flag c p t s d).sealed = N.sealed := by unfold Notes.flag; split <;> rfl
theorem flag_forged (h : (N.flag c p t s d).forged = false) :
    N.forged = false ∧ ((N.party p).Pair c t → (((N.party p).id t).1, s, d) ∈ N.sealed) := by
  unfold Notes.flag at h
  split at h
  · cases h
  · rename_i e; exact ⟨h, fun x => by_contra fun y => e ⟨x, y⟩⟩
end

section
variable (n : Note) (t u : ℕ) (k : NonceNote → NonceNote) (z : Session → Session) (l : List Stage → List Stage)
@[simp] theorem mark_batches : (n.mark t k).batches = n.batches := rfl
@[simp] theorem mark_attempts : (n.mark t k).attempts = n.attempts := rfl
@[simp] theorem mark_session : (n.mark t k).session = n.session := rfl
@[simp] theorem mark_working : (n.mark t k).working = n.working := rfl
@[simp] theorem inSession_working : (n.inSession z).working = n.working := rfl
@[simp] theorem use_working : (n.use t).working = n.working := rfl
@[simp] theorem mark_made : (n.mark t k).made = n.made := rfl
@[simp] theorem mark_id : (n.mark t k).id u = n.id u := rfl
@[simp] theorem mark_roles : (n.mark t k).roles u = n.roles u := rfl
@[simp] theorem inSession_batches : (n.inSession z).batches = n.batches := rfl
@[simp] theorem inSession_attempts : (n.inSession z).attempts = n.attempts := rfl
@[simp] theorem inSession_nonces : (n.inSession z).nonces = n.nonces := rfl
@[simp] theorem inSession_made : (n.inSession z).made = n.made := rfl
@[simp] theorem inSession_id : (n.inSession z).id u = n.id u := rfl
@[simp] theorem inSession_roles : (n.inSession z).roles u = n.roles u := rfl
theorem use_get : (n.use t).attempts[u]! = if u = t ∧ t < n.attempts.length then { n.attempts[u]! with used := true }
    else n.attempts[u]! := by
  simp only [Note.use, mark_attempts, List.getElem!_eq_getElem?_getD, List.getElem?_modify]
  by_cases e : u = t
  · subst e; by_cases h : u < n.attempts.length <;> simp [h]
  · simp [e, Ne.symm e]
@[simp] theorem use_id : (n.use t).id u = n.id u := by
  simp only [Note.id, use_get]; split <;> rfl
@[simp] theorem use_roles : (n.use t).roles u = n.roles u := by
  simp only [Note.roles, use_get]; split <;> rfl
@[simp] theorem use_nonce : (n.use t).attempts[u]!.nonce = n.attempts[u]!.nonce := by
  simp only [use_get]; split <;> rfl
@[simp] theorem use_batches : (n.use t).batches = n.batches := rfl
@[simp] theorem use_session : (n.use t).session = n.session := rfl
@[simp] theorem use_made : (n.use t).made = n.made := rfl
@[simp] theorem use_length : (n.use t).attempts.length = n.attempts.length := by simp [Note.use]
end
end Wire

variable {α : Type} (h : Host) (N : Notes) (st : MState) (mac : Mac) (c : Corruption) (p : Party) (t : ℕ)
theorem sem_change' (f : Note → Note) : sem h (change p f) N st = pure ((.ok (), N.upd p f), st) := rfl
@[simp] theorem sem_inSession (f : Session → Session) :
    sem h (inSession p f) N st = pure ((.ok (), N.upd p (·.inSession f)), st) := rfl
@[simp] theorem sem_mark (f : NonceNote → NonceNote) : sem h (mark p t f) N st = pure ((.ok (), N.upd p (·.mark t f)), st) := rfl
@[simp] theorem sem_dropNonce : sem h (dropNonce p t) N st = pure ((.ok (), N.upd p (·.drop t)), st) := rfl
@[simp] theorem sem_fail (e : Abort) : sem h (fail p t e : Run α) N st = pure ((.error e, N.upd p (·.drop t)), st) := rfl
@[simp] theorem sem_dropStage (u : Stage) : sem h (dropStage p u) N st = pure ((.ok (), N.upd p (·.dropStage u)), st) := by
  cases u <;> first | rfl | (simp only [Note.dropStage, Stage.attempt, Option.elim]; rw [show (fun x : Note => x) = id from rfl, upd_id]; rfl)
@[simp] theorem sem_use : sem h (use p t) N st = pure ((.ok (), N.upd p (·.use t)), st) := by
  unfold use
  rw [sem_bind_ok _ _ _ (sem_change' ..), sem_mark, upd_upd]; rfl
@[simp] theorem sem_tagOf (s : String) (d : Bytes) : sem h (tagOf mac p t s d) N st =
    pure ((.ok ((N.linkAt mac p t).tag s d), N.seal ((N.party p).id t).1 s d), st) := rfl
@[simp] theorem sem_send (s : String) (log body : Bytes) : sem h (send mac p t s log body) N st =
    pure ((.ok ((N.linkAt mac p t).seal s log body), N.seal ((N.party p).id t).1 s (log ++ body)), st) := rfl
theorem sem_test (key sid : Bytes) (s : String) (d y : Bytes) : sem h (monadLift (Base.test mac key sid s d y : Below Bool)) N st =
    pure ((.ok (decide (y = Link.tag ⟨mac, key⟩ s d)), N), st) := rfl
theorem sem_check (stop : Abort → Run Unit) (s : String) (len : ℕ) (log x : Bytes) :
    sem h (check mac c p stop t s len log x) N st = if x.length ≠ len then sem h (stop .Malformed) N st
      else if x.drop (len - 32) ≠ (N.linkAt mac p t).tag s (log ++ x.take (len - 32)) then sem h (stop .Mac) N st
      else pure ((.ok (), N.flag c p t s (log ++ x.take (len - 32))), st) := by
  unfold check
  simp only [sem_bind, sem_me, sem_get, pure_bind, sem_ite, sem_test, decide_eq_false_iff_not]
  unfold Notes.flag Note.Pair Notes.linkAt
  simp only [ne_eq]
  split_ifs <;> rfl
theorem sem_receive (s : String) (len : ℕ) (log x : Bytes) : sem h (receive mac c p t s len log x) N st =
    pure (if x.length ≠ len then (.error .Malformed, N.upd p (·.drop t))
      else if x.drop (len - 32) ≠ (N.linkAt mac p t).tag s (log ++ x.take (len - 32)) then (.error .Mac, N.upd p (·.drop t))
      else (.ok (), N.flag c p t s (log ++ x.take (len - 32))), st) := by
  rw [receive, sem_check, sem_fail, sem_fail]
  split_ifs <;> rfl
theorem sem_takeStep (pos : ℕ) : sem h (takeStep p pos) N st = pure (match (N.party p).steps[pos]? with
    | none => (.error .Order, N)
    | some u => (.ok u, N.upd p (·.onSteps (·.set pos .done))), st) := by
  unfold takeStep
  simp only [sem_bind, sem_me, pure_bind, Note.steps]
  split <;> rename_i e <;> simp only [e] <;> rfl
theorem sem_forM_drop (l : List Stage) :
    sem h (l.forM (dropStage p)) N st = pure ((.ok (), N.upd p fun n => l.foldl Note.dropStage n), st) := by
  induction l generalizing N with
  | nil => rw [show (fun n => List.foldl Note.dropStage n []) = id from rfl, upd_id]; rfl
  | cons u l ih =>
    show sem h (dropStage p u >>= fun _ => l.forM (dropStage p)) N st = _
    rw [sem_bind_ok _ _ _ (sem_dropStage ..), ih, upd_upd]; rfl
theorem sem_endSession (ha : h (.inr (.abandon p)) st = pure ((), st.endSession p)) :
    sem h (endSession p) N st = pure ((.ok (), N.upd p Note.finish), st.endSession p) := by
  unfold endSession
  rw [sem_bind_ok _ _ _ (sem_me ..), sem_bind_ok _ _ _ (sem_forM_drop ..), sem_bind_ok _ _ _ (sem_change' ..), sem_ask, ha,
    upd_upd]
  simp only [pure_bind, Notes.upd]; rfl
theorem sem_orEnd (x : Run α) : sem h (orEnd p x) N st = sem h x N st >>= fun r =>
    match r.1.1 with
    | .ok a => pure ((.ok a, r.1.2), r.2)
    | .error e => sem h (endSession p >>= fun _ => throw e) r.1.2 r.2 := sem_tryCatch ..
theorem sem_thenForget' (x : Run α) : sem h (thenForget p x) N st =
    sem h x N st >>= fun r => pure ((r.1.1, r.1.2.upd p Note.forget), r.2) := by
  unfold thenForget
  rw [sem_bind, sem_tryCatch, bind_assoc]
  congr 1; funext r; rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> rfl
theorem sem_thenForget {x : Run α} {e N' st'} (E : sem h x N st = pure ((e, N'), st')) :
    sem h (thenForget p x) N st = pure ((e, N'.upd p Note.forget), st') := by rw [sem_thenForget', E]; rfl
/-- A run that ends by forgetting, taken apart. -/
theorem sem_thenForget_cases {x : Run α} {e N' st'} (E : sem h (thenForget p x) N st = pure ((e, N'), st')) :
    ∃ N₁, sem h x N st = pure ((e, N₁), st') ∧ N' = N₁.upd p Note.forget := by
  rw [sem_thenForget'] at E
  obtain ⟨⟨⟨e₁, N₁⟩, s₁⟩, a, b⟩ := bind_eq_pure E
  cases b
  exact ⟨N₁, a, rfl⟩
/-- The note once the batch in work ends. -/
def Wire.Note.endBatch (n : Note) : Note := { (n.working.bind (·.drops)).elim _root_.id dropPlan n with working := none }
theorem sem_abandon (ha : h (.inr (.abandon p)) st = pure ((), st.endSession p)) :
    sem h (abandon p) N st = pure ((.ok (), N.upd p fun n => n.finish.endBatch.forget), st.endSession p) := by
  unfold abandon
  rw [sem_bind_ok _ _ _ (sem_endSession _ _ _ _ ha), sem_change', upd_upd]; rfl

end Refine.Nunatak
