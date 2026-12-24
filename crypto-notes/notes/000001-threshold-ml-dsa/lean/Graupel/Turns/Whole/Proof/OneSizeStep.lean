import Graupel.Turns.Whole.Proof.TopPlan
import Graupel.Turns.Whole.Proof.Hosting
/-! # Graupel with tokens: a view fixes the task of its batch, unless the hash collides -/
noncomputable section
namespace Graupel.Turns.Whole.Rooted
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) {α β : Type}

/-- The digest that an input of the hash continues. -/
def parent : Hashed E → Option Digest
  | .inl (.batch d ..) | .inl (.blocks d _) | .inl (.bodies d _) | .inl (.openers d _) | .inl (.values d _)
  | .inr (.request d ..) => some d
  | _ => none
/-- The digest ends a chain of listed inputs that starts at the task t. -/
inductive From (l : Seen E) (t : Task) : Digest → Prop
  | task (h) : .inl (.task h t) ∈ l → From l t (F.hash (.inl (.task h t)))
  | next (x d) : x ∈ l → parent x = some d → From l t d → From l t (F.hash x)
variable {F} {l l' : Seen E} {t t' : Task} {d : Digest}
theorem From.mono (h : From F l t d) (sub : l ⊆ l') : From F l' t d := by
  induction h with
  | task h m => exact .task h (sub m)
  | next x d m e _ ih => exact .next x d (sub m) e ih
theorem From.cons (h : From F l t d) {x} (e : parent x = some d) : From F (x :: l) t (F.hash x) :=
  .next x d List.mem_cons_self e (h.mono (List.subset_cons_self ..))
theorem From.cases (h : From F l t d) : (∃ k, .inl (.task k t) ∈ l ∧ d = F.hash (.inl (.task k t))) ∨
    ∃ x d', x ∈ l ∧ parent x = some d' ∧ From F l t d' ∧ d = F.hash x := by
  cases h with
  | task k m => exact .inl ⟨k, m, rfl⟩
  | next x d m e h => exact .inr ⟨x, d, m, e, h, rfl⟩
theorem From.unique (apart : Apart F l) (h : From F l t d) (h' : From F l t' d) : t = t' := by
  induction h with
  | task k m =>
    rcases h'.cases with ⟨k', m', e⟩ | ⟨x, d', m', p, -, e⟩
    · cases apart _ m _ m' e; rfl
    · cases apart _ m _ m' e; cases p
  | next x d m p _ ih =>
    rcases h'.cases with ⟨k', m', e⟩ | ⟨x', d', m', p', u, e⟩
    · cases apart _ m _ m' e; cases p
    · cases apart _ m _ m' e; cases p.symm.trans p'; exact ih u

variable (F) in
/-- A token names the size, and a pad on z the guard, of the crew of a task from which its view comes. -/
def Sized (l : Seen E) : PrfInput ⊕ Keyed → Prop
  | .inr (.token _ _ T x) => ∃ t, From F l t x.view ∧ T = #t.signers
  | .inr (.pad _ _ g x) => ∃ t, From F l t x.view ∧ g = guard Z.exact #t.signers
  | _ => True
variable {Z} in
theorem Sized.mono {x} (h : Sized F Z l x) (sub : l ⊆ l') : Sized F Z l' x := by
  rcases x with _ | _ | _ | _
  exacts [trivial, h.imp fun _ u => ⟨u.1.mono sub, u.2⟩, h.imp fun _ u => ⟨u.1.mono sub, u.2⟩, trivial]
variable (F)
def Fits (l : Seen E) : Call E ⊕ Extra → Prop | .inr (.prf _ x) => Sized F Z l (.inr x) | _ => True
/-- An answer of the hash is its value. -/
def Right : (x : Call E ⊕ Extra) → Two Call.Ans Extra.Ans x → Prop
  | .inl (.hash y), r => r = F.hash (.inl y) | .inr (.hash y), r => r = F.hash (.inr y) | _, _ => True
def note (x : Call E ⊕ Extra) (l : Seen E) : Seen E :=
  match x with | .inl (.hash y) => .inl y :: l | .inr (.hash y) => .inr y :: l | _ => l
/-- From the list l on, each call of the code fits the list so far, and the result meets P on each longer list. -/
def Tracks (P : α → Seen E → Prop) : Code E α → Seen E → Prop
  | .ret a, l => ∀ l', l ⊆ l' → P a l'
  | .draw _ k, l => ∀ b, Tracks P (k b) l
  | .ask x k, l => Fits F Z l x ∧ ∀ r, Right F x r → Tracks P (k r) (note x l)
variable {F Z} {P : α → Seen E → Prop} {P' : β → Seen E → Prop} {p : Code E α} {f : α → Code E β}
theorem Fits.mono {x} (h : Fits F Z l x) (sub : l ⊆ l') : Fits F Z l' x := by
  rcases x with _ | _ | _ | _ | _
  exacts [trivial, trivial, trivial, Sized.mono h sub, trivial]
theorem sub_note (x : Call E ⊕ Extra) (l) : l ⊆ note x l := by
  rcases x with (_ | _ | _) | (_ | _ | _ | _) <;> first | exact List.Subset.refl _ | exact List.subset_cons_self ..
theorem note_mono (x : Call E ⊕ Extra) (sub : l ⊆ l') : note x l ⊆ note x l' := by
  rcases x with (_ | _ | _) | (_ | _ | _ | _) <;> first | exact sub | exact List.cons_subset_cons _ sub
theorem Tracks.mono (h : Tracks F Z P p l) (sub : l ⊆ l') : Tracks F Z P p l' := by
  induction p generalizing l l' with
  | ret a => exact fun _ u => h _ (List.Subset.trans sub u)
  | draw q k ih => exact fun b => ih b (h b) sub
  | ask x k ih => exact ⟨h.1.mono sub, fun r u => ih r (h.2 r u) (note_mono x sub)⟩
/-- Code whose calls fit the list can be passed over. -/
theorem skip (o : Only (Fits F Z l) p) (h : ∀ a, Tracks F Z P' (f a) l) : Tracks F Z P' (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b (o b) h
  | ask x k ih =>
    exact ⟨o.1, fun r _ => ih r ((o.2 r).mono fun _ u => u.mono (sub_note ..)) fun a => (h a).mono (sub_note ..)⟩
theorem low (q : Graupel.Code E α) : Only (Fits F Z l) (old q) := (only_true q).via fun _ _ => only_call trivial
theorem hashing {x} {f : Digest → Code E β} (h : Tracks F Z P' (f (F.hash (.inl x))) (.inl x :: l)) :
    Tracks F Z P' (old (hash x) >>= f) l := ⟨trivial, fun _ e => e ▸ h⟩
theorem naming {x} {f : Digest → Code E β} (h : Tracks F Z P' (f (F.hash (.inr x))) (.inr x :: l)) :
    Tracks F Z P' (new (.hash x) >>= f) l := ⟨trivial, fun _ e => e ▸ h⟩

variable (F)
def InRun (l : Seen E) : Run E → Prop
  | .coinCommitted t _ d .. | .coinOpened t _ d .. | .opened t _ d .. | .told t _ d _ | .locked t _ d _ => From F l t d
  | _ => True
def InBatch (l : Seen E) (rid : Digest) : Option (Batch E) → Prop
  | some (.committed t _) => From F l t rid | some (.ready t d ..) => From F l t d | _ => True
/-- The digests that a party holds come from the tasks beside them. -/
def Held (l : Seen E) (s : State E) : Prop := (∀ r, InRun F l (s.run r)) ∧ ∀ rid, InBatch F l rid (s.batch rid)
variable {F} {s : State E}
theorem Held.mono (m : Held F l s) (sub : l ⊆ l') : Held F l' s := by
  refine ⟨fun r => ?_, fun rid => ?_⟩
  · have := m.1 r
    generalize s.run r = x at this ⊢
    cases x <;> first | trivial | exact From.mono this sub
  · have := m.2 rid
    generalize s.batch rid = x at this ⊢
    rcases x with _ | _ | _ | _ <;> first | trivial | exact From.mono this sub
theorem Held.put (m : Held F l s) {r X} (u : InRun F l X) : Held F l (s.put r X) :=
  ⟨(forall_update_iff s.run fun _ => InRun F l).2 ⟨u, fun r _ => m.1 r⟩, m.2⟩
theorem Held.store (m : Held F l s) {rid X} (u : InBatch F l rid (some X)) : Held F l (s.store rid X) :=
  ⟨m.1, (forall_update_iff s.batch (InBatch F l)).2 ⟨u, fun r _ => m.2 r⟩⟩
theorem Held.batch (m : Held F l s) {rid X} (e : s.batch rid = X) : InBatch F l rid X := e ▸ m.2 rid
theorem fits_lock (q : Secrets) (h : From F l t d) (rid a k) : Only (Fits F Z l) (shareLock (E := E) q t.signers rid d a k) := by
  unfold shareLock
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact low _ | exact only_new ⟨t, h, rfl⟩) fun _ => ?_
theorem fits_response (q : Secrets) (h : From F l t d) (s1 a k) :
    Only (Fits F Z l) (shareResponse (E := E) Z q t.signers s1 d a k) := by
  have pad (c) : Only (Fits F Z l) (padResponse (E := E) q t.signers (guard Z.exact #t.signers) ⟨d, a, c⟩) :=
    only_padResponse fun _ _ => ⟨t, h, rfl⟩
  unfold shareResponse
  exact Only.ite ((only_new trivial).bind fun _ => (pad _).map) ((low _).bind fun _ => (low _).bind fun _ => (pad _).map)
theorem Held.step (m : Held F l s) (r x) : Tracks F Z (fun y l' => Held F l' y.2) (step Z s r x) l := by
  have done {l₁ o s'} (h : Held F l₁ s') : Tracks F Z (fun (y : Output × State E) l' => Held F l' y.2) (pure (o, s')) l₁ :=
    fun _ u => h.mono u
  have cond {c : Prop} {_ : Decidable c} {a b : Code E (Output × State E)} {P l₁} (h : Tracks F Z P a l₁)
      (h' : Tracks F Z P b l₁) : Tracks F Z P (ite c a b) l₁ := by split_ifs; exacts [h, h']
  have grow {y} : Held F (y :: l) s := m.mono (List.subset_cons_self ..)
  have stop {o} := done (o := o) (m.put (r := r) (X := .idle) trivial)
  have abort {o rid} := done (o := o) ((m.put (r := r) (X := .idle) trivial).store (rid := rid) (X := .dropped) trivial)
  have run := m.1 r
  unfold Whole.step
  dsimp only
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  all_goals try rw [‹s.run r = _›] at run
  · exact cond (skip (low _) fun _ => hashing (skip (low _) fun _ => skip (low _) fun _ =>
      done (grow.put (.task _ List.mem_cons_self)))) (done m)
  · exact cond (done (m.put run)) stop
  · refine cond stop (skip (low _) ?_)
    rintro (_ | _)
    · exact stop
    · have grow₂ {y z} : Held F (z :: y :: l) s := grow.mono (List.subset_cons_self ..)
      exact skip (low _) fun _ => skip (low _) fun _ => hashing (skip (low _) fun _ => hashing (cond (skip (low _) fun _ =>
        done ((grow₂.put (by exact trivial)).store ((From.cons run rfl).cons rfl))) (done (grow₂.put (by exact trivial)))))
  · split
    · next e =>
      have b := m.batch e
      exact cond (hashing (done ((grow.put (by exact trivial)).store (From.cons b rfl)))) abort
    · exact done m
  · exact cond (skip (low _) fun _ => skip (only_among fun _ _ => only_new trivial) fun _ => done m) (done m)
  · split
    · next e =>
      have b := m.batch e
      refine cond (skip (low _) fun _ => naming (skip ?_ fun _ => skip (only_among fun _ _ => only_call trivial) fun _ =>
        skip (only_each fun a => ?_) fun _ =>
        done ((grow.put (by exact From.cons b rfl)).store (by exact From.mono b (List.subset_cons_self ..))))) (done m)
      · exact (only_among fun _ _ => only_call trivial).bind fun _ => (only_among fun _ _ => only_new trivial).map
      · exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
    · exact done m
  · exact cond (done m) (cond abort (skip (low _) fun _ => cond abort
      (hashing (skip (low _) fun _ => done (grow.put (From.cons run rfl))))))
  · exact cond (done m) (cond abort (hashing (skip (only_each fun _ => only_elim fun _ => fits_lock _ (From.cons run rfl) ..)
      fun _ => done (grow.put (From.cons run rfl)))))
  · refine cond (done m) ?_
    split
    · exact done m
    · exact cond (cond (skip (fits_response _ run ..) fun _ => done (m.put run)) (done (m.put run))) abort
  · exact done m
end Graupel.Turns.Whole.Rooted
