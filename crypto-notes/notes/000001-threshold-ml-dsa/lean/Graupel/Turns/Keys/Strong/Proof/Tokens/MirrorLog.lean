import Graupel.Turns.Keys.Strong.Statement.Tokens
import Graupel.Turns.Whole.Proof.MirLeft
/-! # After key generation, the strong forms with tokens: the log gives each member's request and bodies -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Booked
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.LastMessage (Stays)
export Graupel.Turns.Keys.Strong.Tokens (openedAt bodiesOf)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β : Type}

/-! ## One step of a party -/
def Starts : Input → Prop | .start _ | .opening .. | .approval .. => True | _ => False
def Quiet : Run E → Prop | .bound _ | .opened .. | .told .. => False | _ => True
def Plain : Output → Prop | .commitments .. | .done => False | _ => True
def Within (k : ByAttempt α) (k' : ByAttempt β) : Prop := ∀ a, (k a).isSome → (k' a).isSome
def Has (t : Task) (k : ByAttempt α) : Prop := ∀ a, (k a).isSome → t.Has a
variable (F) in
/-- What a step of run r on the input x does to the runs and batches that hold bodies. -/
structure Made (s : State E) (r : ℕ) (x : Input) (y : Output × State E) (l : Seen E) : Prop where
  idle : s.run r = .idle → y = (.refused, s) ∨ Starts x
  commit : ∀ rid z, y.1 = .commitments rid z → s.batch rid = none ∧ y.2.batch rid ≠ none
  done : y.1 = .done → s.run r ≠ .idle ∧ y.2.run r = .idle
  bound : ∀ rid, y.2.run r = .bound rid → s.run r = .bound rid ∨ ∃ z, y.1 = .commitments rid z
  batch : ∀ rid, s.batch rid ≠ none → y.2.batch rid ≠ none
  ready : ∀ rid t v b kept, y.2.batch rid = some (.ready t v b kept) →
    (∃ kept', s.batch rid = some (.ready t v b kept') ∧ Within kept kept') ∨ y.1 = .done ∧ s.run r = .bound rid ∧ x = .bodies b ∧
      Has t kept ∧ v = F.hash (.inl (.bodies rid b)) ∧ .inl (.bodies rid b) ∈ l
  opened : ∀ t rid v m b kept, y.2.run r = .opened t rid v m b kept → s.run r = y.2.run r ∨ ∃ v₀ kept' I S,
    s.batch rid = some (.ready t v₀ b kept') ∧ Within kept kept' ∧ v = F.hash (.inr (.request v₀ I S m)) ∧ .inr (.request v₀ I S m) ∈ l
  told : ∀ t rid v live, y.2.run r = .told t rid v live → s.run r = y.2.run r ∨ ∃ v₁ m b kept o,
    s.run r = .opened t rid v₁ m b kept ∧ Within live kept ∧ v = F.hash (.inl (.openers v₁ o)) ∧ .inl (.openers v₁ o) ∈ l
section
variable {s : State E} {r : ℕ} {x : Input} {l : Seen E} {o : Output} {u : Run E}
theorem store_ne {rid rid' b} (h : s.batch rid' ≠ none) : (s.store rid b).batch rid' ≠ none := by
  by_cases e : rid' = rid
  · subst e; exact (update_self ..).trans_ne nofun
  · exact (update_of_ne e ..).trans_ne h
theorem store_ready {rid rid' w t v b kept} (h : (s.store rid w).batch rid' = some (.ready t v b kept)) :
    s.batch rid' = some (.ready t v b kept) ∨ rid' = rid ∧ w = .ready t v b kept := by
  by_cases e : rid' = rid
  · subst e; simp only [State.store, update_self] at h; exact .inr ⟨rfl, Option.some.inj h⟩
  · simp only [State.store, update_of_ne e] at h; exact .inl h
theorem Made.keep (b : Plain o) (c : o = .refused ∨ Starts x) : Made F s r x (o, s) l :=
  ⟨fun _ => c.imp_left fun e => by rw [e], fun _ _ e => by cases e; exact b.elim, fun e => by cases e; exact b.elim, fun _ => .inl,
    fun _ => id, fun _ _ _ _ _ e => .inl ⟨_, e, fun _ => id⟩, fun _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl⟩
theorem Made.put (a : Quiet u) (b : Plain o) (c : s.run r = .idle → Starts x) : Made F s r x (o, s.put r u) l := by
  have no {v : Run E} (e : (s.put r u).run r = v) : Quiet v := (put_run.symm.trans e) ▸ a
  exact ⟨fun e => .inr (c e), fun _ _ e => by cases e; exact b.elim, fun e => by cases e; exact b.elim, fun _ e => (no e).elim,
    fun _ => id, fun _ _ _ _ _ e => .inl ⟨_, e, fun _ => id⟩, fun _ _ _ _ _ _ e => (no e).elim, fun _ _ _ _ e => (no e).elim⟩
theorem Made.drop {rid} (c : s.run r ≠ .idle) : Made F s r x (.dropped, (s.put r .idle).store rid .dropped) l :=
  { Made.put (F := F) (s := s) (r := r) (x := x) (l := l) (u := .idle) (o := .dropped) trivial trivial (fun e => (c e).elim) with
    idle := fun e => (c e).elim
    commit := nofun
    batch := fun _ => store_ne (s := s.put r .idle)
    ready := fun _ _ _ _ _ e => .inl ⟨_, (store_ready (s := s.put r .idle) e).resolve_right (fun z => nomatch z.2), fun _ => id⟩ }
end
theorem step_made (H : Bytes → Out) (s : State E) (r : ℕ) (x : Input) (l : Seen E) :
    Stays (answers F H) lists (Made F s r x) (step Z s r x) l := by
  have keep {l} : Made F s r x (.refused, s) l := .keep trivial (.inl rfl)
  have moved {l u o v} (e : s.run r = v) (n : v ≠ .idle) (a : Quiet u) (b : Plain o) : Made F s r x (o, s.put r u) l :=
    .put a b fun z => (n (e.symm.trans z)).elim
  unfold step
  dsimp only
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  · exact stays_ite (fun _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      Made.put trivial trivial fun _ => trivial) fun _ => keep
  · next e => exact stays_ite (fun _ => moved e nofun trivial trivial) fun _ => moved e nofun trivial trivial
  · next e =>
    have stop {l} := moved (l := l) (u := .idle) (o := .dropped) e nofun trivial trivial
    refine stays_ite (fun _ => stop) fun _ => stays_then ?_
    rintro (_ | _) _ _
    · exact stop
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => stays_ite (fun u => stays_then fun _ _ _ => ⟨fun z => (nomatch e.symm.trans z), fun _ _ z => ?_, nofun,
        fun _ z => .inr ?_, fun _ => store_ne (s := s.put r _), fun _ _ _ _ _ z => .inl ⟨_, (store_ready (s := s.put r _) z).resolve_right
        (fun q => nomatch q.2), fun _ => id⟩, fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z),
        fun _ _ _ _ z => (nomatch put_run.symm.trans z)⟩) fun _ => stop
    · cases z; exact ⟨u.2, (update_self ..).trans_ne nofun⟩
    · cases put_run.symm.trans z; exact ⟨_, rfl⟩
  · next e =>
    split
    swap; · exact keep
    next t kept _ =>
    refine stays_ite (fun u => stays_hash ⟨fun z => (nomatch e.symm.trans z), nofun, fun _ => ⟨e.trans_ne nofun, put_run⟩,
      fun _ z => (nomatch put_run.symm.trans z), fun _ => store_ne (s := s.put r _), fun _ _ _ _ _ z => ?_,
      fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), fun _ _ _ _ z => (nomatch put_run.symm.trans z)⟩)
      fun _ => Made.drop (e.trans_ne nofun)
    obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
    · exact .inl ⟨_, q, fun _ => id⟩
    cases q
    refine .inr ⟨rfl, e, rfl, fun a v => ?_, rfl, List.mem_cons_self⟩
    have k := (u a).2.2
    cases q : kept a <;> simp only [q] at k v
    exacts [(nomatch v), (((u a).1 _).1 (Option.isSome_iff_exists.2 ⟨_, k⟩)).2]
  · exact stays_ite (fun _ => stays_then fun _ _ _ => stays_over fun _ _ _ => Made.keep trivial (.inr trivial)) fun _ => keep
  · next S rid I msg e =>
    split
    swap; · exact keep
    next t view b kept e' =>
    refine stays_ite (fun u => stays_digest (stays_named (stays_then fun _ _ s₁ => stays_then fun _ _ s₂ => stays_then fun _ _ s₃ =>
      ⟨fun _ => .inr trivial, nofun, nofun, fun _ z => (nomatch put_run.symm.trans z), fun _ => store_ne (s := s.put r _),
        fun _ _ _ _ _ z => .inl ?_, fun _ _ _ _ _ _ z => .inr ?_, fun _ _ _ _ z => (nomatch put_run.symm.trans z)⟩))) fun _ => keep
    · obtain q | ⟨rfl, q⟩ := store_ready (s := s.put r _) z
      · exact ⟨_, q, fun _ => id⟩
      · cases q; exact ⟨_, e', fun a v => by dsimp only at v; split_ifs at v; exacts [(nomatch v), v]⟩
    · cases put_run.symm.trans z
      exact ⟨view, kept, I, S, e', fun a v => by dsimp only at v; split_ifs at v; exacts [v, nomatch v], rfl,
        s₃ (s₂ (s₁ List.mem_cons_self))⟩
  · next kept _ e =>
    have drop {l rid} := Made.drop (F := F) (x := .openers ‹_›) (l := l) (rid := rid) (e.trans_ne nofun)
    refine stays_ite (fun _ => keep) fun _ => stays_ite (fun _ => drop) fun _ => stays_then fun _ _ _ =>
      stays_ite (fun _ => drop) fun _ => stays_hash (stays_over fun _ _ sub => ⟨fun z => (nomatch e.symm.trans z), nofun, nofun,
        fun _ z => (nomatch put_run.symm.trans z), fun _ => id, fun _ _ _ _ _ z => .inl ⟨_, z, fun _ => id⟩,
        fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), fun _ _ _ _ z => .inr ?_⟩)
    cases put_run.symm.trans z
    refine ⟨_, _, _, _, _, e, fun a v => ?_, rfl, sub List.mem_cons_self⟩
    cases q : kept a <;> simp only [q] at v
    exacts [(nomatch v), rfl]
  · next e =>
    exact stays_ite (fun _ => keep) fun _ => stays_ite (fun _ => Made.drop (e.trans_ne nofun)) fun _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => moved e nofun trivial trivial
  · next e =>
    refine stays_ite (fun _ => keep) fun _ => ?_
    split
    · exact keep
    · exact stays_ite (fun _ => stays_ite (fun _ => stays_over fun _ _ _ => moved e nofun trivial trivial) fun _ =>
        moved e nofun trivial trivial) fun _ => Made.drop (e.trans_ne nofun)
  · exact keep

/-! ## The log -/
def commitAt (c : Party) (rid : Digest) : Event (scheme F Z) → Option ℕ
  | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
  | _ => none
def doneAt (c : Party) (run : ℕ) : Event (scheme F Z) → Option Bodies
  | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
  | _ => none
def runOf (w : Log (scheme F Z)) (c : Party) (rid : Digest) : Option ℕ := w.events.findSome? (commitAt c rid)
theorem bodiesOf_eq (w : Log (scheme F Z)) (c rid) :
    bodiesOf F Z w c rid = (runOf w c rid).bind fun run => w.events.findSome? (doneAt c run) := rfl
theorem commitAt_some {c rid ρ} {e : Event (scheme F Z)} (h : commitAt c rid e = some ρ) :
    ∃ x y n, e = .step c ρ x (Output.commitments rid y) n := by
  unfold commitAt at h; split at h
  · split_ifs at h with u; cases h; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, _, rfl⟩
  · cases h
theorem doneAt_some {c ρ b} {e : Event (scheme F Z)} (h : doneAt c ρ e = some b) : ∃ x n, e = .step c ρ x Output.done n := by
  unfold doneAt at h; split at h
  · split_ifs at h with u; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, rfl⟩
  · cases h
/-- Each run has one command at most. -/
def Once (w : Log (scheme F Z)) : Prop := ∀ i r t o n t' o' n',
  .step i r (.inl t) o n ∈ w.events → .step i r (.inl t') o' n' ∈ w.events → t = t' ∧ o = o'
theorem openedAt_eq {w : Log (scheme F Z)} (once : Once w) {c run cmd view A k k' n S msg rid I}
    (ev : Event.step (S := scheme F Z) c run (.inl cmd) (Output.openers view A k k') n ∈ w.events)
    (ask : asked cmd = some (S, msg, rid, I)) : openedAt F Z w c run = some (S, msg, rid, view, A) := by
  cases h : openedAt F Z w c run with
  | none =>
    have := List.findSome?_eq_none_iff.1 h _ ev
    simp [ask] at this
  | some q =>
    obtain ⟨e, m, u⟩ := List.exists_of_findSome?_eq_some h
    split at u
    swap; · cases u
    split_ifs at u with v
    obtain ⟨rfl, rfl⟩ := v
    obtain ⟨rfl, e⟩ := once _ _ _ _ _ _ _ _ m ev
    cases e
    rw [ask] at u; exact u.symm
theorem input_starts {p} {x : Command types ⊕ Input} {y} (e : input Z p x = some y) (h : Starts y) : ∃ t, x = .inl t := by
  rcases x with t | x
  · exact ⟨t, rfl⟩
  · cases x <;> cases e <;> exact h.elim
theorem input_bodies {p} {x : Command types ⊕ Input} {b} (e : input Z p x = some (.bodies b)) : x = .inr (.bodies b) := by
  obtain ⟨_, -, e⟩ | ⟨_, _, _, _, _, -, e, -⟩ | ⟨_, _, _, _, e⟩ | ⟨e, -⟩ := input_some e
  exacts [(nomatch e), (nomatch e), (nomatch e), e]
/-- The view v hashes a request on the bodies that party i accepted for the batch rid. -/
def Rests (w : Log (scheme F Z)) (l : Seen E) (i : Party) (rid v : Digest) : Prop := ∃ b I S m, bodiesOf F Z w i rid = some b ∧
  .inl (.bodies rid b) ∈ l ∧ v = F.hash (.inr (.request (F.hash (.inl (.bodies rid b))) I S m)) ∧
  .inr (.request (F.hash (.inl (.bodies rid b))) I S m) ∈ l
structure Traced (c : Config (scheme F Z)) (l : Seen E) : Prop where
  once : Once c.log
  started : ∀ i r, State.run (c.state i) r ≠ .idle → ∃ t, c.log.Started i r t
  commit : ∀ i r x rid y n, Event.step (S := scheme F Z) i r x (Output.commitments rid y) n ∈ c.log.events →
    State.batch (c.state i) rid ≠ none
  done : ∀ i r x n, Event.step (S := scheme F Z) i r x Output.done n ∈ c.log.events →
    State.run (c.state i) r = .idle ∧ ∃ t, c.log.Started i r t
  bound : ∀ i r rid, State.run (c.state i) r = .bound rid → runOf c.log i rid = some r
  ready : ∀ i rid t v b kept, State.batch (c.state i) rid = some (.ready t v b kept) → bodiesOf F Z c.log i rid = some b ∧
    Has t kept ∧ v = F.hash (.inl (.bodies rid b)) ∧ .inl (.bodies rid b) ∈ l
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → Has t kept ∧ Rests c.log l i rid v
  told : ∀ i r t rid v live, State.run (c.state i) r = .told t rid v live → Has t live ∧ ∃ v₁ o, Rests c.log l i rid v₁ ∧
    v = F.hash (.inl (.openers v₁ o)) ∧ .inl (.openers v₁ o) ∈ l
/-- Accepted bodies stay as the log shows them. -/
def Stable (c c' : Config (scheme F Z)) : Prop :=
  ∀ i rid b, bodiesOf F Z c.log i rid = some b → bodiesOf F Z c'.log i rid = some b
variable {c : Config (scheme F Z)} {l : Seen E}
theorem Traced.after (h : Traced c l) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E} (me : st i = y.2)
    (off : ∀ j, j ≠ i → st j = c.state j) (sub : l ⊆ l') (ok : x.isLeft → ∀ t, ¬ c.log.Started i r t)
    (e : input Z (State.secrets (c.state i)) x = some x' ∨ y = (.refused, c.state i))
    (keep : ∀ r', r' ≠ r → y.2.run r' = State.run (c.state i) r') (d : Made F (c.state i) r x' y l') :
    let c' : Config (scheme F Z) := ⟨c.log.add (.step i r x y.1 []), st, ()⟩
    Traced c' l' ∧ Stable c c' := by
  intro c'
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨ j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (keep _ z')]
    · exact .inl (by rw [off j z])
  have grow {j r'} (u : ∃ t, c.log.Started j r' t) : ∃ t, c'.log.Started j r' t :=
    let ⟨t, o, n, m⟩ := u; ⟨t, o, n, List.mem_cons_of_mem _ m⟩
  have fresh (u : State.run (c.state i) r = .idle) : y = (.refused, c.state i) ∨ ∃ t, x = .inl t :=
    (d.idle u).elim .inl fun z => e.elim (fun e => .inr (input_starts e z)) .inl
  have batch (j rid) (u : State.batch (c.state j) rid ≠ none) : State.batch (st j) rid ≠ none := by
    by_cases z : j = i
    · subst z; rw [me]; exact d.batch _ u
    · rwa [off j z]
  have runs (j rid ρ) (u : runOf c.log j rid = some ρ) : runOf c'.log j rid = some ρ := by
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, _, rfl⟩ := commitAt_some v
    cases k : commitAt (F := F) (Z := Z) j rid (.step i r x y.1 []) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some ρ' =>
      obtain ⟨_, _, _, z⟩ := commitAt_some k
      obtain ⟨rfl, -, -, out, -⟩ := Event.step.inj z
      exact (h.commit _ _ _ _ _ _ m (d.commit _ _ out).1).elim
  have stable : Stable c c' := fun j rid b u => by
    rw [bodiesOf_eq] at u ⊢
    obtain ⟨ρ, a, u⟩ := Option.bind_eq_some_iff.1 u
    rw [runs j rid ρ a]
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, rfl⟩ := doneAt_some v
    cases k : doneAt (F := F) (Z := Z) j ρ (.step i r x y.1 []) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some b' =>
      obtain ⟨_, _, z⟩ := doneAt_some k
      obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj z
      exact ((d.done out).1 (h.done _ _ _ _ m).1).elim
  have rests {j rid v} (u : Rests c.log l j rid v) : Rests c'.log l' j rid v :=
    let ⟨b, I, S, m, p, q, z, k⟩ := u; ⟨b, I, S, m, stable _ _ _ p, sub q, z, sub k⟩
  refine ⟨⟨fun j r' t o n t' o' n' u v => ?_, fun j r' u => ?_, fun j r' x₀ rid z n m => ?_, fun j r' x₀ n m => ?_, fun j r' rid u => ?_,
    fun j rid t v b kept u => ?_, fun j r' t rid v m b kept u => ?_, fun j r' t rid v live u => ?_⟩, stable⟩
  · rcases List.mem_cons.1 u with p | p <;> rcases List.mem_cons.1 v with q | q
    · have z := Event.step.inj p; have z' := Event.step.inj q
      exact ⟨Sum.inl.inj (z.2.2.1.trans z'.2.2.1.symm), z.2.2.2.1.trans z'.2.2.2.1.symm⟩
    · obtain ⟨rfl, rfl, rfl, -⟩ := Event.step.inj p; exact (ok rfl _ ⟨_, _, q⟩).elim
    · obtain ⟨rfl, rfl, rfl, -⟩ := Event.step.inj q; exact (ok rfl _ ⟨_, _, p⟩).elim
    · exact h.once _ _ _ _ _ _ _ _ p q
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · exact grow (h.started _ _ (z ▸ u))
    by_cases w : State.run (c.state j) r' = .idle
    swap; · exact grow (h.started _ _ w)
    obtain q | ⟨t, rfl⟩ := fresh w
    · rw [q] at z; exact (u (z.trans w)).elim
    · exact ⟨t, _, _, List.mem_cons_self⟩
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      show State.batch (st j) rid ≠ none; rw [me]; exact (d.commit _ _ out.symm).2
    · exact batch _ _ (h.commit _ _ _ _ _ _ q)
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      obtain ⟨a, b⟩ := d.done out.symm
      exact ⟨by show State.run (st j) r' = _; rw [me]; exact b, grow (h.started _ _ a)⟩
    · obtain ⟨a, t, b⟩ := h.done _ _ _ _ q
      refine ⟨?_, grow ⟨t, b⟩⟩
      obtain w | ⟨rfl, rfl, w⟩ := run j r'
      · exact w.trans a
      obtain q | ⟨_, rfl⟩ := fresh a
      exacts [w.trans (by rw [q]; exact a), (ok rfl t b).elim]
  · obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact runs _ _ _ (h.bound _ _ _ (w.symm.trans u))
    obtain q | ⟨z, q⟩ := d.bound _ (w.symm.trans u)
    · exact runs _ _ _ (h.bound _ _ _ q)
    · exact (List.findSome?_cons ..).trans (by rw [q]; simp [commitAt])
  · replace u : State.batch (st j) rid = some (.ready t v b kept) := u
    have old {k} (q : State.batch (c.state j) rid = some (.ready t v b k)) (w : Within kept k) :=
      (h.ready _ _ _ _ _ _ q).imp (stable _ _ _) (And.imp (fun (z : Has t k) a p => z a (w a p)) (And.imp_right (sub ·)))
    by_cases z : j = i
    swap; · exact old (off j z ▸ u) fun _ => id
    subst z
    obtain ⟨_, q, w⟩ | ⟨out, q, rfl, w⟩ := d.ready _ _ _ _ _ (me ▸ u)
    · exact old q w
    · rw [bodiesOf_eq, runs _ _ _ (h.bound _ _ _ q)]
      exact ⟨(List.findSome?_cons ..).trans (by
        rw [out, input_bodies (e.resolve_right fun z => by rw [z] at out; cases out)]; simp [doneAt]), w⟩
  · obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact (h.opened _ _ _ _ _ _ _ _ (w.symm.trans u)).imp_right rests
    obtain q | ⟨v₀, _, I, S, q, a, z, k⟩ := d.opened _ _ _ _ _ _ (w.symm.trans u)
    · exact (h.opened _ _ _ _ _ _ _ _ (q.trans (w.symm.trans u))).imp_right rests
    · obtain ⟨p, has, rfl, p'⟩ := h.ready _ _ _ _ _ _ q
      exact ⟨fun n v => has n (a n v), _, I, S, m, stable _ _ _ p, sub p', z, k⟩
  · have old (q : State.run (c.state j) r' = .told t rid v live) :=
      (h.told _ _ _ _ _ _ q).imp_right (Exists₂.imp fun _ _ => And.imp rests (And.imp_right (sub ·)))
    obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact old (w.symm.trans u)
    obtain q | ⟨v₁, m, b, kept, o, q, a, z⟩ := d.told _ _ _ _ (w.symm.trans u)
    · exact old (q.trans (w.symm.trans u))
    · obtain ⟨has, p⟩ := h.opened _ _ _ _ _ _ _ _ q
      exact ⟨fun n v => has n (a n v), v₁, o, rests p, z⟩
/-- Each move of the ideal game keeps what the log shows. -/
theorem Traced.move (h : Traced c l) (g : (c : Cell) → c.Ans) (x : Move (scheme F Z)) :
    ∀ r ∈ (((ideal F Z C true).fix g).host x (c, l)).support, Traced r.2.1 r.2.2 ∧ Stable c r.2.1 := by
  intro r m
  replace m := (congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m
  have same : Traced c l ∧ Stable c c := ⟨h, fun _ _ _ => id⟩
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
  | corrupt i => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [hosting] at m
    split_ifs at m with ok
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
    obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (Hop.fixed_map ..)).mp m)
    cases e : input Z (State.secrets (c.state i)) x with
    | none =>
      rw [e] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact h.after (x' := .values fun _ => none) (y := (.refused, c.state i)) (update_self ..)
        (fun _ z => update_of_ne z ..) (List.Subset.refl _) ok.2.2 (.inr rfl) (fun _ _ => rfl) (.keep trivial (.inl rfl))
    | some x' =>
      rw [e] at u
      exact h.after (update_self ..) (fun _ z => update_of_ne z ..) (stays_left g (stays_grown _ l l (List.Subset.refl _)) y u)
        ok.2.2 (.inl e) (stays_left g (step_did ..) y u).others (stays_left g (step_made ..) y u)
end Graupel.Turns.Whole.Mirror.Booked
