import Graupel.Proof.Strong.MirLeft
open Graupel.Proof
/-! # Graupel: the log gives each party's request, bodies and picks -/
noncomputable section
namespace Graupel.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call beside avg_under first_under first_on fix_comp)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Stays Does Watched sideOk sideNote onLeft watch)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
abbrev Ev (F : Primitives E) (T N : ℕ) := Event (scheme F T N)
def commitAt (c : Party) (rid : Digest) : Ev F T N → Option ℕ
  | .step c' run _ (.commitments rid' _) _ => if c' = c ∧ rid' = rid then some run else none
  | _ => none
def doneAt (c : Party) (run : ℕ) : Ev F T N → Option Bodies
  | .step c' run' (.inr (.bodies x)) .done _ => if c' = c ∧ run' = run then some x else none
  | _ => none
def runOf (w : Log (scheme F T N)) (c : Party) (rid : Digest) : Option ℕ := w.events.findSome? (commitAt c rid)
theorem bodiesOf_eq (w : Log (scheme F T N)) (c rid) :
    bodiesOf F T N w c rid = (runOf w c rid).bind fun run => w.events.findSome? (doneAt c run) := rfl
theorem commitAt_some {c rid ρ} {e : Ev F T N} (h : commitAt c rid e = some ρ) :
    ∃ x y n, e = .step c ρ x (Output.commitments rid y) n := by
  unfold commitAt at h; split at h
  · split_ifs at h with u; cases h; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, _, rfl⟩
  · cases h
theorem doneAt_some {c ρ b} {e : Ev F T N} (h : doneAt c ρ e = some b) : ∃ x n, e = .step c ρ x Output.done n := by
  unfold doneAt at h; split at h
  · split_ifs at h with u; obtain ⟨rfl, rfl⟩ := u; exact ⟨_, _, rfl⟩
  · cases h
theorem requestOf_eq {w : Log (scheme F T N)} (once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t') {c run r rid I o n}
    (ev : Event.step (S := scheme F T N) c run (.inl (.sign r)) o n ∈ w.events) (aux : r.aux = .inr (rid, I)) :
    requestOf F T N w c run = some (r, rid) := by
  cases h : requestOf F T N w c run with
  | none =>
    have := List.findSome?_eq_none_iff.1 h _ ev
    simp [aux] at this
  | some q =>
    obtain ⟨e, m, u⟩ := List.exists_of_findSome?_eq_some h
    split at u
    swap; · cases u
    split_ifs at u with v
    obtain ⟨rfl, rfl⟩ := v
    cases once _ _ _ _ ⟨_, _, m⟩ ⟨_, _, ev⟩
    rw [aux] at u; exact u.symm
theorem input_start {p} {x : Command types ⊕ Input} {x'} (e : input p x = some x')
    (h : (∃ t, x' = .start t) ∨ ∃ S rid I m, x' = .sign S rid I m) : ∃ t, x = .inl t := by
  rcases x with t | x
  · exact ⟨t, rfl⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases x <;> cases e
theorem input_bodies {p} {x : Command types ⊕ Input} {b} (e : input p x = some (.bodies b)) : x = .inr (.bodies b) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  case inr => cases x <;> cases e; rfl
  all_goals cases e
namespace Ground
variable (G : Ground F T N C) (c : Config (scheme F T N)) (l : Seen E)
structure Kept : Prop where
  started : ∀ i r, State.run (c.state i) r ≠ .idle → ∃ t, c.log.Started i r t
  commit : ∀ i r x rid y n, Event.step (S := scheme F T N) i r x (Output.commitments rid y) n ∈ c.log.events →
    (State.run (c.state i) r = .bound rid ∨ State.run (c.state i) r = .idle) ∧ (∃ t, c.log.Started i r t) ∧
      State.batch (c.state i) rid ≠ none
  done : ∀ i r x n, Event.step (S := scheme F T N) i r x Output.done n ∈ c.log.events →
    State.run (c.state i) r = .idle ∧ ∃ t, c.log.Started i r t
  bound : ∀ i r rid, State.run (c.state i) r = .bound rid → runOf c.log i rid = some r
  ready : ∀ i rid t v b kept, State.batch (c.state i) rid = some (.ready t v b kept) → bodiesOf F T N c.log i rid = some b
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → bodiesOf F T N c.log i rid = some b ∧
    ∃ v₀ I, v = F.hash (.request v₀ I m) ∧ .request v₀ I m ∈ l
  told : ∀ i r t rid v live, State.run (c.state i) r = .told t rid v live → ∃ v₀ I m b o, bodiesOf F T N c.log i rid = some b ∧
    .request v₀ I m ∈ l ∧ v = F.hash (.openers (F.hash (.request v₀ I m)) o) ∧ .openers (F.hash (.request v₀ I m)) o ∈ l ∧
    ∀ a k, live a = some k → pickVal G.ora (State.secrets (c.state i)).table.A m t.signers rid b o a = some (some k.2)
/-- Accepted bodies stay as the log shows them. -/
def Stable (c c' : Config (scheme F T N)) : Prop :=
  ∀ i rid b, bodiesOf F T N c.log i rid = some b → bodiesOf F T N c'.log i rid = some b
variable {G c l}
theorem Kept.after (h : G.Kept c l) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E} (me : st i = y.2)
    (off : ∀ j, j ≠ i → st j = c.state j) (sub : l ⊆ l') (ok : x.isLeft → ∀ t, ¬ c.log.Started i r t)
    (e : input (State.secrets (c.state i)) x = some x' ∨ y = (.refused, c.state i))
    (keep : y.2.secrets = State.secrets (c.state i) ∧ ∀ r', r' ≠ r → y.2.run r' = State.run (c.state i) r')
    (d : Made F G.ora (c.state i) r x' y l') :
    let c' : Config (scheme F T N) := ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩
    G.Kept c' l' ∧ Stable c c' := by
  intro c'
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨ j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (keep.2 _ z')]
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
  have secrets (j) : State.secrets (st j) = State.secrets (c.state j) := by
    by_cases z : j = i
    · subst z; rw [me]; exact keep.1
    · rw [off j z]
  have begun (u : State.run (c.state i) r ≠ .idle) : ∃ t, c'.log.Started i r t := grow (h.started _ _ u)
  refine ⟨⟨fun j r' u => ?_, fun j r' x₀ rid z n m => ?_, fun j r' x₀ n m => ?_, fun j r' rid u => ?_, fun j rid t v b kept u => ?_,
    fun j r' t rid v m b kept u => ?_, fun j r' t rid v live u => ?_⟩, stable⟩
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
  · have old (q : State.run (c.state j) r' = .opened t rid v m b kept) : bodiesOf F T N c'.log j rid = some b ∧
        ∃ v₀ I, v = F.hash (.request v₀ I m) ∧ .request v₀ I m ∈ l' :=
      (h.opened _ _ _ _ _ _ _ _ q).imp (stable _ _ _) fun ⟨v₀, I, a, k⟩ => ⟨v₀, I, a, sub k⟩
    obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact old (w.symm.trans u)
    obtain q | ⟨v₀, _, I, q, a⟩ := d.opened _ _ _ _ _ _ (w.symm.trans u)
    · exact old (q.trans (w.symm.trans u))
    · exact ⟨stable _ _ _ (h.ready _ _ _ _ _ _ q), v₀, I, a⟩
  · show ∃ v₀ I m b o, _ ∧ _ ∧ _ ∧ _ ∧ ∀ a k, _ → pickVal _ (State.secrets (st j)).table.A _ _ _ _ _ _ = _
    rw [secrets]
    obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · obtain ⟨v₀, I, m, b, o, a₁, a₂, a₃, a₄, a₅⟩ := h.told _ _ _ _ _ _ (w.symm.trans u)
      exact ⟨v₀, I, m, b, o, stable _ _ _ a₁, sub a₂, a₃, sub a₄, a₅⟩
    obtain q | ⟨v₁, m, b, kept, o, q, a₁, a₂, a₃⟩ := d.told _ _ _ _ (w.symm.trans u)
    · obtain ⟨v₀, I, m, b, o, a₁, a₂, a₃, a₄, a₅⟩ := h.told _ _ _ _ _ _ (q.trans (w.symm.trans u))
      exact ⟨v₀, I, m, b, o, stable _ _ _ a₁, sub a₂, a₃, sub a₄, a₅⟩
    · obtain ⟨k, v₀, I, rfl, k'⟩ := h.opened _ _ _ _ _ _ _ _ q
      exact ⟨v₀, I, m, b, o, stable _ _ _ k, sub k', a₁, a₂, a₃⟩
theorem Kept.move (h : G.Kept c l) (x : Move (scheme F T N)) :
    ∀ r ∈ (G.leftGame.host x (c, l)).support, G.Kept r.2.1 r.2.2 ∧ Stable c r.2.1 := by
  intro r m
  replace m := (congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m
  have same : G.Kept c l ∧ Stable c c := ⟨h, fun _ _ _ => id⟩
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
  | corrupt i => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [hosting] at m
    split_ifs at m with ok
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact same
    obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (Hop.fixed_map ..)).mp m)
    cases e : input (State.secrets (c.state i)) x with
    | none =>
      rw [e] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact h.after (x' := .values fun _ => none) (y := (.refused, c.state i)) (update_self ..)
        (fun _ z => update_of_ne z ..) (List.Subset.refl _) ok.2.2 (.inr rfl) ⟨rfl, fun _ _ => rfl⟩ .refuse
    | some x' =>
      rw [e] at u
      replace u := (congrArg (y ∈ PMF.support ·) (Up.fixed_serve ..)).mp u
      replace u := (congrArg (fun h => y ∈ (lawWith h _ l).support) (left_listing (G := G) _)).mp u
      have did := stays_left (step_did ..) y u
      exact h.after (update_self ..) (fun _ z => update_of_ne z ..) (stays_left (stays_grown _ l l (List.Subset.refl _)) y u)
        ok.2.2 (.inl e) ⟨did.secrets, did.others⟩ (stays_left (step_made ..) y u)
end Ground
end Graupel.Mirror
