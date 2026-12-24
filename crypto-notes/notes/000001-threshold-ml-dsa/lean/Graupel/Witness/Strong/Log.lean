import Graupel.Proof.Strong.MirLog
import Graupel.Witness.RunGame
/-! # Graupel: in the real game the log gives the bodies that a party accepted -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Mirror (Made runOf commitAt doneAt commitAt_some doneAt_some bodiesOf_eq input_start input_bodies step_made step_did)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}

structure Filed (c : Conf F T N) : Prop where
  started : ∀ i r, State.run (c.state i) r ≠ .idle → ∃ t, c.log.Started i r t
  commit : ∀ i r x rid y n, Event.step (S := scheme F T N) i r x (Output.commitments rid y) n ∈ c.log.events →
    (State.run (c.state i) r = .bound rid ∨ State.run (c.state i) r = .idle) ∧ (∃ t, c.log.Started i r t) ∧
      State.batch (c.state i) rid ≠ none
  done : ∀ i r x n, Event.step (S := scheme F T N) i r x Output.done n ∈ c.log.events →
    State.run (c.state i) r = .idle ∧ ∃ t, c.log.Started i r t
  bound : ∀ i r rid, State.run (c.state i) r = .bound rid → runOf c.log i rid = some r
  ready : ∀ i rid t v b kept, State.batch (c.state i) rid = some (.ready t v b kept) → bodiesOf F T N c.log i rid = some b
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → bodiesOf F T N c.log i rid = some b
/-- Accepted bodies stay as the log shows them. -/
def Stable (c c' : Conf F T N) : Prop := ∀ i rid b, bodiesOf F T N c.log i rid = some b → bodiesOf F T N c'.log i rid = some b
variable {c : Conf F T N}
theorem Filed.after (h : Filed c) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E} (me : st i = y.2)
    (off : ∀ j, j ≠ i → st j = c.state j) (ok : x.isLeft → ∀ t, ¬ c.log.Started i r t)
    (e : input (State.secrets (c.state i)) x = some x' ∨ y = (.refused, c.state i))
    (keep : ∀ r', r' ≠ r → y.2.run r' = State.run (c.state i) r') (d : Made F g (c.state i) r x' y l') :
    let c' : Conf F T N := ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩
    Filed c' ∧ Stable c c' := by
  intro c'
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨ j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (keep _ z')]
    · exact .inl (by rw [off j z])
  have grow {j r'} (u : ∃ t, c.log.Started j r' t) : ∃ t, c'.log.Started j r' t :=
    let ⟨t, o, n, m⟩ := u; ⟨t, o, n, List.mem_cons_of_mem _ m⟩
  have rest (u : State.run (c.state i) r = .idle) (v : ∃ t, c.log.Started i r t) : y = (.refused, c.state i) := by
    obtain z | z := d.idle u
    · exact z
    obtain e | e := e
    · obtain ⟨t, rfl⟩ := input_start e z
      obtain ⟨t', v⟩ := v
      exact (ok rfl t' v).elim
    · exact e
  have batch (j rid) (u : State.batch (c.state j) rid ≠ none) : State.batch (st j) rid ≠ none := by
    by_cases z : j = i
    · subst z; rw [me]; exact d.batch _ u
    · rwa [off j z]
  have runs (j rid ρ) (u : runOf c.log j rid = some ρ) : runOf c'.log j rid = some ρ := by
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, _, rfl⟩ := commitAt_some v
    cases k : commitAt (F := F) (T := T) (N := N) j rid (.step i r x y.1 (notes y.1)) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some ρ' =>
      obtain ⟨_, _, _, z⟩ := commitAt_some k
      obtain ⟨rfl, -, -, out, -⟩ := Event.step.inj z
      exact ((h.commit _ _ _ _ _ _ m).2.2 (d.commit _ _ out).1).elim
  have stable : Stable c c' := fun j rid b u => by
    rw [bodiesOf_eq] at u ⊢
    obtain ⟨ρ, a, u⟩ := Option.bind_eq_some_iff.1 u
    rw [runs j rid ρ a]
    obtain ⟨q, m, v⟩ := List.exists_of_findSome?_eq_some u
    obtain ⟨_, _, rfl⟩ := doneAt_some v
    cases k : doneAt (F := F) (T := T) (N := N) j ρ (.step i r x y.1 (notes y.1)) with
    | none => exact (List.findSome?_cons ..).trans (by rw [k]; exact u)
    | some b' =>
      obtain ⟨_, _, z⟩ := doneAt_some k
      obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj z
      obtain ⟨_, w, -⟩ := d.done out
      cases (h.done _ _ _ _ m).1.symm.trans w
  have begun (u : State.run (c.state i) r ≠ .idle) : ∃ t, c'.log.Started i r t := grow (h.started _ _ u)
  refine ⟨⟨fun j r' u => ?_, fun j r' x₀ rid z n m => ?_, fun j r' x₀ n m => ?_, fun j r' rid u => ?_, fun j rid t v b kept u => ?_,
    fun j r' t rid v m b kept u => ?_⟩, stable⟩
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · exact grow (h.started _ _ (z ▸ u))
    by_cases w : State.run (c.state j) r' = .idle
    swap; · exact begun w
    obtain q | q := d.idle w
    · rw [q] at z; exact (u (z.trans w)).elim
    obtain e | e := e
    · obtain ⟨t, rfl⟩ := input_start e q
      exact ⟨t, _, _, List.mem_cons_self⟩
    · rw [e] at z; exact (u (z.trans w)).elim
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      obtain ⟨-, early, a, b⟩ := d.commit _ _ out.symm
      refine ⟨.inl (by show State.run (st j) r' = _; rw [me]; exact a), begun fun w => by rw [w] at early; exact early, ?_⟩
      show State.batch (st j) rid ≠ none; rw [me]; exact b
    · obtain ⟨a, b, k⟩ := h.commit _ _ _ _ _ _ q
      refine ⟨?_, grow b, batch _ _ k⟩
      obtain w | ⟨rfl, rfl, w⟩ := run j r'
      · exact w ▸ a
      show State.run (st j) r' = _ ∨ State.run (st j) r' = _
      rw [w]
      rcases a with a | a
      exacts [d.stay _ a, .inr (by rw [rest a b]; exact a)]
  · rcases List.mem_cons.1 m with q | q
    · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj q
      obtain ⟨_, a, b⟩ := d.done out.symm
      exact ⟨by show State.run (st j) r' = _; rw [me]; exact b, begun (a.trans_ne nofun)⟩
    · obtain ⟨a, b⟩ := h.done _ _ _ _ q
      refine ⟨?_, grow b⟩
      obtain w | ⟨rfl, rfl, w⟩ := run j r'
      · exact w.trans a
      · exact w.trans (by rw [rest a b]; exact a)
  · obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact runs _ _ _ (h.bound _ _ _ (w.symm.trans u))
    obtain q | ⟨z, q⟩ := d.bound _ (w.symm.trans u)
    · exact runs _ _ _ (h.bound _ _ _ q)
    · exact (List.findSome?_cons ..).trans (by rw [q]; simp [commitAt])
  · replace u : State.batch (st j) rid = some (.ready t v b kept) := u
    by_cases z : j = i
    swap; · exact stable _ _ _ (h.ready _ _ _ _ _ _ (off j z ▸ u))
    subst z
    obtain ⟨_, q⟩ | ⟨out, q, rfl⟩ := d.ready _ _ _ _ _ (me ▸ u)
    · exact stable _ _ _ (h.ready _ _ _ _ _ _ q)
    · rw [bodiesOf_eq, runs _ _ _ (h.bound _ _ _ q)]
      exact (List.findSome?_cons ..).trans (by
        rw [out, input_bodies (e.resolve_right fun z => by rw [z] at out; cases out)]; simp [doneAt])
  · obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact stable _ _ _ (h.opened _ _ _ _ _ _ _ _ (w.symm.trans u))
    obtain q | ⟨v₀, _, I, q, -⟩ := d.opened _ _ _ _ _ _ (w.symm.trans u)
    · exact stable _ _ _ (h.opened _ _ _ _ _ _ _ _ (q.trans (w.symm.trans u)))
    · exact stable _ _ _ (h.ready _ _ _ _ _ _ q)
theorem sure_stays {keys} {P : α → Seen E → Prop} {p : Code E α} {l}
    (h : LastMessage.Stays (Mirror.answers F g) Mirror.lists P p l) : Sure (answers F g keys) p fun a => ∃ l, P a l := by
  induction p generalizing l with
  | ret a => exact ⟨l, h⟩
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ih _ (h _ (by cases x; exacts [rfl, rfl, trivial]))
theorem Filed.step (h : Filed c) (i run x) :
    Sure g ((model F T N).answer (.step i run x) c) fun r => Filed r.2 ∧ Stable c r.2 := by
  by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
  swap; · rw [Model.answer, if_neg ok]; exact ⟨h, fun _ _ _ => id⟩
  cases e : input (State.secrets (c.state i)) x with
  | some x' =>
    refine (answer_step ok e ((sure_stays (step_made (F := F) g (c.state i) run x' [])).and
      (sure_stays (step_did (F := F) g (c.state i) run x' [])))).mono ?_
    rintro ⟨y, ⟨log, st, ⟨⟩⟩⟩ ⟨o, ⟨⟨_, a⟩, _, b⟩, -, rfl, same⟩
    exact h.after (y := (o, st i)) rfl same ok.2.2 (.inl e) b.others a
  | none =>
    rw [Model.answer, if_pos ok]
    refine sure_skip fun _ => ?_
    simp only [scheme, e]
    exact h.after (g := g) (l' := []) (x' := .values fun _ => none) (y := (.refused, c.state i)) (dif_pos rfl)
      (fun _ z => dif_neg z) ok.2.2 (.inr rfl) (fun _ _ => rfl) .refuse
theorem plays_filed (p : Player F T N α) : ∀ c : Conf F T N, Filed c → Plays g p c fun r => Filed r.2 ∧ Stable c r.2 := by
  induction p with
  | ret a => exact fun _ u => ⟨u, fun _ _ _ => id⟩
  | draw q k ih => exact fun w u b _ => ih b w u
  | ask x k ih =>
    intro w u
    cases x with
    | oracle z => exact ih _ w u
    | corrupt i => exact sure_bind.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ih _ w u))
    | ideal _ x => exact x.elim
    | step i run x =>
      exact Sure.bind (u.step i run x) fun r e => Sure.mono (ih _ _ e.1) fun _ v => ⟨v.1, fun j rid b a => v.2 j rid b (e.2 j rid b a)⟩
theorem filed_start (D : Dealt) : Filed (D.start F C : Conf F T N) :=
  ⟨fun _ _ u => (u rfl).elim, fun _ _ _ _ _ _ m => by simp [Dealt.start] at m, fun _ _ _ _ m => by simp [Dealt.start] at m,
    nofun, nofun, nofun⟩
end Graupel.Control
