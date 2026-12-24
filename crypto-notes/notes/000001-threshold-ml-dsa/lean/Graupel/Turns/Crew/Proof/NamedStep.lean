import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: a step reads openers for one new batch alone -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (via_twice leaves_via leaves_then)
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Paths with the list of their calls -/
/-- On each path, the result and the list of calls meet P. -/
def Logs (P : α → List Q → Prop) : Prog Q R α → List Q → Prop
  | .ret a, l => P a l
  | .draw _ k, l => ∀ b, Logs P (k b) l
  | .ask x k, l => ∀ r, Logs P (k r) (x :: l)
theorem Logs.bind {P : α → List Q → Prop} {P' : β → List Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {l} (h : Logs P p l)
    (h' : ∀ a l', P a l' → Logs P' (f a) l') : Logs P' (p >>= f) l := by
  induction p generalizing l with
  | ret a => exact h' a l h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Logs.mono {P P' : α → List Q → Prop} {p : Prog Q R α} {l} (h : Logs P p l) (e : ∀ a l', P a l' → P' a l') : Logs P' p l := by
  induction p generalizing l with
  | ret a => exact e a l h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem Logs.map {P : α → List Q → Prop} {P' : β → List Q → Prop} {p : Prog Q R α} {f : α → β} {l} (h : Logs P p l)
    (h' : ∀ a l', P a l' → P' (f a) l') : Logs P' (f <$> p) l := h.bind h'
theorem Logs.leaves {P : α → List Q → Prop} {L : α → Prop} {p : Prog Q R α} {l} (h : Logs P p l) (h' : Leaves L p) :
    Logs (fun a l' => P a l' ∧ L a) p l := by
  induction p generalizing l with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem Only.logs {P : Q → Prop} {p : Prog Q R α} (h : Only P p) (l) : Logs (fun _ l' => ∀ c ∈ l', c ∈ l ∨ P c) p l := by
  induction p generalizing l with
  | ret a => exact fun _ => .inl
  | draw q k ih => exact fun b => ih b (h b) l
  | ask x k ih =>
    exact fun r => (ih r (h.2 r) _).mono fun _ _ u c m => (u c m).elim
      (fun v => (List.mem_cons.1 v).elim (fun e => .inr (e ▸ h.1)) .inl) .inr
theorem logs_serve {σ : Type} {I : σ → List Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (step : ∀ x s l, I s l → Logs (fun y l' => I y.2 l') (h x s) l) (p : Prog Q R α) :
    ∀ s l, I s l → Logs (fun y l' => I y.2 l') (p.serve h s) l := by
  induction p with
  | ret a => exact fun _ _ u => u
  | draw q k ih => exact fun s l u b => ih b s l u
  | ask x k ih => exact fun s l u => Logs.bind (p := h x s) (step x s l u) fun y l' v => ih y.1 y.2 l' v
/-- The program makes calls that meet P until the rest of it meets K. -/
inductive Until (P : Q → Prop) (K : Prog Q R α → Prop) : Prog Q R α → Prop
  | here {p} : K p → Until P K p
  | draw {β : Type} {q : PMF β} {k} : (∀ b, Until P K (k b)) → Until P K (.draw q k)
  | ask {x k} : P x → (∀ r, Until P K (k r)) → Until P K (.ask x k)
theorem Only.until {P : Q → Prop} {K : Prog Q R β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p)
    (h' : ∀ a, Until P K (f a)) : Until P K (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact .draw fun b => ih b (h b)
  | ask x k ih => exact .ask h.1 fun r => ih r (h.2 r)

/-! ## Graupel's steps -/
variable {E : Evaluator}
def NoOpener : Call E → Prop | .prf _ (.coins _ _ .wOpener _) => False | _ => True
def Mine (i : Party) (string : Seed) (rid : Digest) (x : Call E) : Prop :=
  NoOpener x ∨ ∃ a, x = .prf i (.coins i string .wOpener ⟨rid, a, 0⟩)
/-- The rest of a step reads no opener, or it reads those of one new batch and stores the batch. -/
def Rest (s : State E) (p : Graupel.Code E (Graupel.Output × State E)) : Prop := Only NoOpener p ∨ ∃ string rid,
  s.batch rid = none ∧ Only (Mine s.secrets.id string rid) p ∧ Leaves (·.2.batch rid ≠ none) p
section
variable (q : Secrets) (D : Finset Party)
theorem noOpener_pad (m x) : Only NoOpener (pad (E := E) q D m x) := only_pad fun _ _ => trivial
theorem noOpener_gated (view o) : Only NoOpener (gated (E := E) q D view o) := by
  unfold gated; dsimp only
  refine Only.bind (only_forEach fun _ _ _ => only_call trivial) fun _ => ?_
  refine Only.bind (only_forEach fun _ _ _ => only_call trivial) fun _ => ?_
  exact Only.map (only_forEach fun _ _ _ => Only.map (only_call trivial))
theorem noOpener_shareValue (view a k) : Only NoOpener (shareValue (E := E) q D view a k) :=
  Only.bind (only_call trivial) fun _ => Only.bind (only_call trivial) fun _ => (noOpener_pad ..).map
theorem noOpener_shareResponse (rid view a k) : Only NoOpener (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact only_call trivial | exact noOpener_pad .. | exact only_each fun _ => only_call trivial) fun _ => ?_
theorem mine_commitW (s rid a b) : Only (Mine q.id s rid) (commitW (E := E) q D s rid a b) :=
  Only.bind (only_call (.inl trivial)) fun _ => Only.bind (only_call (.inl trivial)) fun _ =>
    Only.bind ((noOpener_pad ..).mono fun _ => .inl) fun _ => Only.bind (only_call (.inr ⟨a, rfl⟩)) fun _ =>
    Only.bind (only_call (.inl trivial)) fun _ => trivial
end
theorem until_step (s : State E) (r x) : Until NoOpener (Rest s) (Graupel.step s r x) := by
  have hash (y) : Only NoOpener (Graupel.hash (E := E) y) := only_call trivial
  have stop (y) : Until NoOpener (Rest s) (pure y) := .here (.inl trivial)
  unfold Graupel.step
  dsimp only
  split
  case h_3 t string tid own L o _ =>
    split_ifs
    swap; · exact stop _
    refine Only.until (only_openAll (fun _ _ => only_call trivial) ..) ?_
    rintro (_ | pieces)
    · exact stop _
    refine Only.until (only_call trivial) fun coin => Only.until (only_each fun _ => Only.bind (only_call trivial) fun _ =>
      only_call trivial) fun α => Only.until (hash _) fun _ => Only.until (only_mapM (fun _ => hash _) _) fun _ =>
      Only.until (hash _) fun rid => ?_
    split_ifs with ok
    · refine .here (.inr ⟨string, rid, ok.2, Only.bind (only_forEach fun _ _ _ => mine_commitW ..) fun _ => trivial, ?_⟩)
      exact leaves_bind (leaves_true _) fun _ _ => by simp [Leaves, State.store, pure]
    · exact stop _
  all_goals refine .here (.inl ?_)
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_forEach fun _ _ _ => ?_
    | with_reducible refine only_openAll (fun _ _ => ?_) ..
    | with_reducible exact hash _
    | with_reducible exact noOpener_gated ..
    | with_reducible exact noOpener_shareValue ..
    | with_reducible exact noOpener_shareResponse ..
    | with_reducible exact only_pick (fun _ => trivial) ..
    | exact only_digest (fun _ => only_call trivial) ..
    | split
    | exact trivial
    | exact only_call trivial
    | exact fun _ => trivial
/-- No stored batch is removed. -/
def Stays (s s' : State E) : Prop := ∀ rid, s.batch rid ≠ none → s'.batch rid ≠ none
theorem stays_self (s : State E) : Stays s s := fun _ => id
theorem stays_put (s : State E) (r y) : Stays s (s.put r y) := fun _ => id
theorem stays_store (s : State E) (r y rid b) : Stays s ((s.put r y).store rid b) := fun d u => by
  by_cases e : d = rid
  · subst e; simp [State.store]
  · simpa [State.store, State.put, update_of_ne e] using u
theorem stays_step (s : State E) (r x) : Leaves (fun y => Stays s y.2) (Graupel.step s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Graupel.Code E (Graupel.Output × State E)}
      (h : Leaves (fun y => Stays s y.2) a) (h' : Leaves (fun y => Stays s y.2) b) : Leaves (fun y => Stays s y.2) (ite c a b) := by
    split_ifs <;> assumption
  unfold Graupel.step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | exact stays_self _
    | exact stays_put s r _
    | exact stays_store s r _ _ _
    | split
end Graupel.Turns.Crew
