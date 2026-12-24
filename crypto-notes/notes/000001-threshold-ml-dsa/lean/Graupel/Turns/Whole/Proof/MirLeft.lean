import Graupel.Proof.LastMessage.QuietTool
import Graupel.Proof.UpTool
import Graupel.Turns.Whole.Proof.TopPlan
import Graupel.Turns.Whole.Proof.Walk
/-! # Graupel with tokens: what the log of the ideal game shows of each signing run -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Core (muOf)
open Graupel.LastMessage (Stays)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β : Type}

/-! ## The log and the inputs -/
section
variable (v : Log (scheme F Z)) (i : Party) (r : ℕ) (x : Command types ⊕ Input) (o o' : Output) (n n' : List (Note types))
theorem blocks_add : blocks F Z (v.add (.step i r x o n)) = blocks F Z (v.add (.step i r x o' n')) := by
  rcases x with (_ | _ | _ | _ | (_ | _ | _ | _)) | _ <;> rfl
theorem started_add (j run t) : (v.add (.step i r x o n)).Started j run t → (v.add (.step i r x o' n')).Started j run t := by
  rintro ⟨a, b, m⟩
  rcases List.mem_cons.1 m with e | m
  · cases e; exact ⟨_, _, List.mem_cons_self ..⟩
  · exact ⟨a, b, List.mem_cons_of_mem _ m⟩
theorem attempts_add : attempts F Z (v.add (.step i r x o n)) = attempts F Z (v.add (.step i r x o' n')) :=
  Set.ext fun _ => ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, started_add v i r x o o' n n' _ _ _ g, h⟩,
    fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, started_add v i r x o' o n' n _ _ _ g, h⟩⟩
theorem blocks_le : blocks F Z v ≤ blocks F Z (v.add (.step i r x o n)) := Nat.le_add_left ..
variable {x} {p : Secrets}
/-- The forms of a command or a message that gives an input. -/
theorem input_some {y} (e : input Z p x = some y) : (∃ t, x = .inl (.other (.start t)) ∧ y = .start t) ∨
    (∃ cmd S rid I msg, x = .inl cmd ∧ y = .opening S rid I msg ∧ asked cmd = some (S, msg, rid, I) ∧
      (p.id ∈ S → cmd = .sign ⟨holding Z.toSizes p.table.pk, S, msg, .opening rid I⟩)) ∨
    (∃ S rid D msg, y = .approval S rid D msg) ∨ x = .inr y ∧ Other y ∧ ∀ t, y ≠ .start t := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _ | _ | _⟩ | _ | (_ | _ | _ | _)) | x
  case inl.other.start => cases e; exact .inl ⟨_, rfl, rfl⟩
  case inl.sign.opening =>
    simp only [input] at e; split_ifs at e with h; cases e
    exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, rfl, fun _ => by rw [h.1]⟩)
  case inl.other.helping =>
    simp only [input] at e; split_ifs at e with h; cases e
    exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, rfl, fun m => (h m).elim⟩)
  case inl.sign.approval => simp only [input] at e; split_ifs at e; cases e; exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  case inr => cases x <;> cases e <;> exact .inr (.inr (.inr ⟨rfl, trivial, nofun⟩))
  all_goals cases e
theorem blocks_start {t} (e : input Z p x = some (.start t)) :
    blocks F Z v + (t.extra + 1) ≤ blocks F Z (v.add (.step i r x o n)) := by
  obtain ⟨_, rfl, e⟩ | ⟨_, _, _, _, _, -, e, -⟩ | ⟨_, _, _, _, e⟩ | ⟨-, -, e⟩ := input_some e
  exacts [by cases e; exact (Nat.add_comm ..).le, (nomatch e), (nomatch e), (e _ rfl).elim]
theorem input_opening {S rid I msg} (e : input Z p x = some (.opening S rid I msg)) : ∃ cmd, x = .inl cmd ∧
    asked cmd = some (S, msg, rid, I) ∧ (p.id ∈ S → cmd = .sign ⟨holding Z.toSizes p.table.pk, S, msg, .opening rid I⟩) := by
  obtain ⟨_, -, e⟩ | ⟨_, _, _, _, _, a, e, b⟩ | ⟨_, _, _, _, e⟩ | ⟨-, e, -⟩ := input_some e
  exacts [(nomatch e), by cases e; exact ⟨_, a, b⟩, (nomatch e), e.elim]
theorem input_openers {o} (e : input Z p x = some (.openers o)) : x = .inr (.openers o) := by
  obtain ⟨_, -, e⟩ | ⟨_, _, _, _, _, -, e, -⟩ | ⟨_, _, _, _, e⟩ | ⟨e, -⟩ := input_some e
  exacts [(nomatch e), (nomatch e), (nomatch e), e]
theorem input_values {o} (e : input Z p x = some (.values o)) : x = .inr (.values o) := by
  obtain ⟨_, -, e⟩ | ⟨_, _, _, _, _, -, e, -⟩ | ⟨_, _, _, _, e⟩ | ⟨e, -⟩ := input_some e
  exacts [(nomatch e), (nomatch e), (nomatch e), e]
end
/-- A command to open or to approve names its message. -/
theorem named_asked {w : Log (scheme F Z)} {i r cmd o n S msg rid I} (m : Event.step i r (.inl cmd) o n ∈ w.events)
    (a : asked cmd = some (S, msg, rid, I)) : msg ∈ named F Z w := by
  refine List.mem_filterMap.2 ⟨_, m, ?_⟩
  rcases cmd with _ | _ | ⟨_, _, _, _ | _ | _ | _⟩ | _ | (_ | _ | _ | _) <;> cases a <;> rfl

/-! ## One step of a party -/
/-- Attempt a of the batch rid can no longer be opened. -/
def _root_.Graupel.Turns.Whole.State.Spent (s : State E) (rid : Digest) (a : Attempt) : Prop :=
  s.batch rid = some .dropped ∨ ∃ t v x kept, s.batch rid = some (.ready t v x kept) ∧ kept a = none
theorem spent_store {s : State E} {rid b} (h : ∀ a, s.Spent rid a → b = .dropped ∨ ∃ t v x kept, b = .ready t v x kept ∧ kept a = none)
    (rid' a) (u : s.Spent rid' a) : (s.store rid b).Spent rid' a := by
  unfold State.Spent State.store
  by_cases e : rid' = rid
  · subst e; simpa only [update_self, Option.some.injEq] using h a u
  · simp only [update_of_ne e]; exact u
variable (F) in
def answers (H : Bytes → Out) : (x : Call E ⊕ Extra) → Two Call.Ans Extra.Ans x → Prop
  | .inl (.oracle (.H y)), r => r = H y
  | .inl (.hash x), r => r = F.hash (.inl x)
  | .inr (.hash x), r => r = F.hash (.inr x)
  | _, _ => True
def lists : (x : Call E ⊕ Extra) → Two Call.Ans Extra.Ans x → Seen E → Seen E
  | .inl (.hash y), _, l => .inl y :: l | .inr (.hash y), _, l => .inr y :: l | _, _, l => l
section
variable {H : Bytes → Out} {P : β → Seen E → Prop} {l : Seen E}
theorem stays_grown (p : Code E α) (l₀ : Seen E) : ∀ l, l₀ ⊆ l → Stays (answers F H) lists (fun _ l' => l₀ ⊆ l') p l := by
  induction p with
  | ret a => exact fun _ h => h
  | draw _ k ih => exact fun l h b => ih b l h
  | ask x k ih =>
    refine fun l h r _ => ih r _ ?_
    rcases x with (_ | _ | _) | (_ | _ | _ | _) <;> first | exact h | exact List.subset_cons_of_subset _ h
theorem stays_then {p : Code E α} {k : α → Code E β} (h : ∀ a l', l ⊆ l' → Stays (answers F H) lists P (k a) l') :
    Stays (answers F H) lists P (p >>= k) l := .bind ((stays_grown p l l (List.Subset.refl _)).mono h)
theorem stays_over {p : Code E α} {k : α → β} (h : ∀ a l', l ⊆ l' → P (k a) l') :
    Stays (answers F H) lists P (k <$> p) l := stays_then h
theorem stays_hash {x} {k : Digest → Code E β} (h : Stays (answers F H) lists P (k (F.hash (.inl x))) (.inl x :: l)) :
    Stays (answers F H) lists P (old (hash x) >>= k) l := fun _ e => (e : _ = _) ▸ h
theorem stays_named {x} {k : Digest → Code E β} (h : Stays (answers F H) lists P (k (F.hash (.inr x))) (.inr x :: l)) :
    Stays (answers F H) lists P (new (.hash x) >>= k) l := fun _ e => (e : _ = _) ▸ h
theorem stays_digest {pk m} {k : Bytes → Code E β} (h : Stays (answers F H) lists P (k (muOf H pk m)) l) :
    Stays (answers F H) lists P (old (digest shake pk m) >>= k) l := fun _ e _ e' => by
  cases (e : _ = _); cases (e' : _ = _); exact h
theorem stays_ite {c : Prop} {_ : Decidable c} {a b : Code E β} (h : c → Stays (answers F H) lists P a l)
    (h' : ¬ c → Stays (answers F H) lists P b l) : Stays (answers F H) lists P (ite c a b) l := by
  split_ifs with u; exacts [h u, h' u]
end
variable (F Z) in
/-- What a step of run r on the input x leaves: the output and state y, and the list l of hashed inputs. -/
structure Did (μ : Bytes → Bytes) (s : State E) (r : ℕ) (x : Input) (y : Output × State E) (l : Seen E) : Prop where
  secrets : y.2.secrets = s.secrets
  others : ∀ r', r' ≠ r → y.2.run r' = s.run r'
  spent : ∀ rid a, s.Spent rid a → y.2.Spent rid a
  opened : ∀ t rid v m b kept, y.2.run r = .opened t rid v m b kept → s.run r = y.2.run r ∨ ∃ S I msg v₀ k k',
    x = .opening S rid I msg ∧ y.1 = .openers v t.signers k k' ∧ Z.Takes S ∧ v = F.hash (.inr (.request v₀ I S (μ msg))) ∧
    .inr (.request v₀ I S (μ msg)) ∈ l
  told : ∀ t rid v live, y.2.run r = .told t rid v live → s.run r = y.2.run r ∨ ∃ v₁ m b kept o z,
    s.run r = .opened t rid v₁ m b kept ∧ x = .openers o ∧ y.1 = .valueShares z ∧ v = F.hash (.inl (.openers v₁ o)) ∧
    .inl (.openers v₁ o) ∈ l
  taken : ∀ v A k k', y.1 = .openers v A k k' →
    ∃ S rid I msg, x = .opening S rid I msg ∧ ∀ a ∈ I, ¬ s.Spent rid a ∧ y.2.Spent rid a
section
variable {μ : Bytes → Bytes} {s : State E} {r : ℕ} {x : Input} {l : Seen E} {o : Output} {u : Run E}
theorem put_run : (s.put r u).run r = u := update_self ..
theorem Did.keep (c : ∀ v A k k', o ≠ .openers v A k k') : Did F Z μ s r x (o, s) l :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl, fun _ _ _ _ e => (c _ _ _ _ e).elim⟩
theorem Did.put (a : ∀ t rid v m b kept, u ≠ .opened t rid v m b kept) (b : ∀ t rid v live, u ≠ .told t rid v live)
    (c : ∀ v A k k', o ≠ .openers v A k k') : Did F Z μ s r x (o, s.put r u) l :=
  ⟨rfl, fun _ e => update_of_ne e .., fun _ _ => id, fun _ _ _ _ _ _ e => (a _ _ _ _ _ _ (put_run.symm.trans e)).elim,
    fun _ _ _ _ e => (b _ _ _ _ (put_run.symm.trans e)).elim, fun _ _ _ _ e => (c _ _ _ _ e).elim⟩
theorem Did.store {rid w} (a : ∀ t rid v m b kept, u ≠ .opened t rid v m b kept) (b : ∀ t rid v live, u ≠ .told t rid v live)
    (c : ∀ v A k k', o ≠ .openers v A k k') (d : w = .dropped ∨ ∀ a, ¬ s.Spent rid a) :
    Did F Z μ s r x (o, (s.put r u).store rid w) l :=
  { Did.put (F := F) (Z := Z) (μ := μ) (s := s) (r := r) (x := x) (l := l) a b c with
    spent := spent_store (s := s.put r u) fun i z => d.elim .inl fun d => (d i z).elim
    taken := fun _ _ _ _ e => (c _ _ _ _ e).elim }
end
theorem step_did (H : Bytes → Out) (s : State E) (r : ℕ) (x : Input) (l : Seen E) :
    Stays (answers F H) lists (Did F Z (muOf H s.secrets.table.pk) s r x) (step Z s r x) l := by
  have keep {l} : Did F Z (muOf H s.secrets.table.pk) s r x (.refused, s) l := .keep nofun
  have stop {l} : Did F Z (muOf H s.secrets.table.pk) s r x (.dropped, s.put r .idle) l := .put nofun nofun nofun
  have abort {l rid} : Did F Z (muOf H s.secrets.table.pk) s r x (.dropped, (s.put r .idle).store rid .dropped) l :=
    .store nofun nofun nofun (.inl rfl)
  unfold step
  dsimp only
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  · exact stays_ite (fun _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      Did.put nofun nofun nofun) fun _ => keep
  · exact stays_ite (fun _ => Did.put nofun nofun nofun) fun _ => stop
  · refine stays_ite (fun _ => stop) fun _ => stays_then ?_
    rintro (_ | _) _ _
    · exact stop
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => stays_ite (fun u => stays_then fun _ _ _ => Did.store nofun nofun nofun (.inr fun a z => ?_)) fun _ => stop
    rcases z with z | ⟨_, _, _, _, z, -⟩ <;> cases u.2.symm.trans z
  · split
    · next e =>
      refine stays_ite (fun _ => stays_over fun _ _ _ => Did.store nofun nofun nofun (.inr fun a z => ?_)) fun _ => abort
      rcases z with z | ⟨_, _, _, _, z, -⟩ <;> cases e.symm.trans z
    · exact keep
  · exact stays_ite (fun _ => stays_then fun _ _ _ => stays_over fun _ _ _ => Did.keep nofun) fun _ => keep
  · next S rid I msg _ =>
    split
    · next t view b kept e =>
      refine stays_ite (fun u => stays_digest (stays_named (stays_then fun _ _ s₁ => stays_then fun _ _ s₂ =>
        stays_then fun _ _ s₃ => ⟨rfl, fun _ e => update_of_ne e .., spent_store fun a z => ?_,
        fun _ _ _ _ _ _ z => .inr ?_, fun _ _ _ _ z => ?_, fun _ _ _ _ _ => ⟨_, _, _, _, rfl, fun a m => ⟨fun z => ?_, ?_⟩⟩⟩)))
        fun _ => keep
      · rcases z with z | ⟨_, _, _, _, z, k⟩ <;> cases e.symm.trans z
        exact .inr ⟨_, _, _, _, rfl, by simp only [k, ite_self]⟩
      · cases put_run.symm.trans z
        exact ⟨S, I, msg, view, _, _, rfl, rfl, u.1, rfl, s₃ (s₂ (s₁ List.mem_cons_self))⟩
      · cases put_run.symm.trans z
      · rcases z with z | ⟨_, _, _, _, z, k⟩ <;> cases e.symm.trans z
        have := u.2.2.2 a m; rw [k] at this; cases this
      · exact .inr ⟨_, _, _, _, update_self .., if_pos m⟩
    · exact keep
  · next e =>
    refine stays_ite (fun _ => keep) fun _ => stays_ite (fun _ => abort) fun _ => stays_then fun _ _ _ =>
      stays_ite (fun _ => abort) fun _ => stays_hash (stays_over fun _ _ sub => ⟨rfl, fun _ e => update_of_ne e .., fun _ _ => id,
        fun _ _ _ _ _ _ z => ?_, fun _ _ _ _ z => .inr ?_, nofun⟩) <;> cases put_run.symm.trans z
    exact ⟨_, _, _, _, _, _, e, rfl, rfl, rfl, sub List.mem_cons_self⟩
  · exact stays_ite (fun _ => keep) fun _ => stays_ite (fun _ => abort) fun _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      Did.put nofun nofun nofun
  · refine stays_ite (fun _ => keep) fun _ => ?_
    split
    · exact keep
    · exact stays_ite (fun _ => stays_ite (fun _ => stays_over fun _ _ _ => Did.put nofun nofun nofun) fun _ =>
        Did.put nofun nofun nofun) fun _ => abort
  · exact keep

/-! ## The log -/
variable (H : Bytes → Out) (c : Config (scheme F Z)) (l : Seen E)
/-- Run r of party i opened commitments of the batch rid on the view v. -/
def Opening (i : Party) (r : ℕ) (t : Task) (rid v : Digest) : Prop := ∃ cmd S I msg v₀ k k',
  let p : Secrets := (c.state i).secrets; let μ := muOf H p.table.pk msg
  Event.step (S := scheme F Z) i r (.inl cmd) (Output.openers v t.signers k k') [] ∈ c.log.events ∧
    input Z p (.inl cmd) = some (.opening S rid I msg) ∧ Z.Takes S ∧ v = F.hash (.inr (.request v₀ I S μ)) ∧
    .inr (.request v₀ I S μ) ∈ l
structure Began : Prop where
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → Opening H c l i r t rid v
  told : ∀ i r t rid v live, State.run (c.state i) r = .told t rid v live → ∃ v₁ o z, Opening H c l i r t rid v₁ ∧
    Event.step (S := scheme F Z) i r (.inr (Input.openers o)) (Output.valueShares z) [] ∈ c.log.events ∧
    v = F.hash (.inl (.openers v₁ o)) ∧ .inl (.openers v₁ o) ∈ l
  spent : ∀ i r cmd S msg rid I v A k k' n, Event.step (S := scheme F Z) i r (.inl cmd) (Output.openers v A k k') n ∈ c.log.events →
    asked cmd = some (S, msg, rid, I) → ∀ a ∈ I, State.Spent (c.state i) rid a
  once : ∀ i r cmd S msg rid I v A k k' n r' cmd' S' msg' I' v' A' j j' n',
    Event.step (S := scheme F Z) i r (.inl cmd) (Output.openers v A k k') n ∈ c.log.events → asked cmd = some (S, msg, rid, I) →
    Event.step (S := scheme F Z) i r' (.inl cmd') (Output.openers v' A' j j') n' ∈ c.log.events →
    asked cmd' = some (S', msg', rid, I') → ∀ a ∈ I, a ∈ I' → msg = msg'
variable {H c l}
theorem Began.after (h : Began H c l) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E} (me : st i = y.2)
    (off : ∀ j, j ≠ i → st j = c.state j) (sub : l ⊆ l')
    (e : input Z (State.secrets (c.state i)) x = some x' ∨ y.1 = .refused)
    (d : Did F Z (muOf H (State.secrets (c.state i)).table.pk) (c.state i) r x' y l') :
    Began H ⟨c.log.add (.step i r x y.1 []), st, ()⟩ l' := by
  have old {j r' t rid v} (u : Opening H c l j r' t rid v) : Opening H ⟨c.log.add (.step i r x y.1 []), st, ()⟩ l' j r' t rid v := by
    obtain ⟨cmd, S, I, msg, v₀, k, k', a, b, b', b'', m⟩ := u
    have p : State.secrets (st j) = State.secrets (c.state j) := by
      by_cases z : j = i
      · subst z; rw [me]; exact d.secrets
      · rw [off j z]
    refine ⟨cmd, S, I, msg, v₀, k, k', ?_⟩
    dsimp only; rw [p]; exact ⟨List.mem_cons_of_mem _ a, b, b', b'', sub m⟩
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨
      j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (d.others _ z')]
    · exact .inl (by rw [off j z])
  have keep (j rid a) (u : State.Spent (c.state j) rid a) : State.Spent (st j) rid a := by
    by_cases z : j = i
    · subst z; rw [me]; exact d.spent _ _ u
    · rwa [off j z]
  have new {cmd S msg rid I v A k k'} (a : x = .inl cmd) (q : asked cmd = some (S, msg, rid, I)) (b : y.1 = .openers v A k k') :
      ∀ a ∈ I, ¬ State.Spent (c.state i) rid a ∧ y.2.Spent rid a := by
    obtain ⟨_, _, _, _, rfl, z⟩ := d.taken _ _ _ _ b
    obtain ⟨_, a', q', -⟩ := input_opening (e.resolve_right (by rw [b]; nofun))
    cases a.symm.trans a'
    cases q.symm.trans q'
    exact z
  refine ⟨fun j r' t rid v m b kept u => ?_, fun j r' t rid v live u => ?_, fun j r' cmd S msg rid I v A k k' n u q a m => ?_,
    fun j r₁ cmd S msg rid I v A k k' n r₂ cmd' S' msg' I' v' A' o o' n' u q u' q' a m m' => ?_⟩
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · exact old (h.opened _ _ _ _ _ _ _ _ (z.symm.trans u))
    obtain w | ⟨S, I, msg, v₀, k, k', rfl, o, a⟩ := d.opened _ _ _ _ _ _ (z.symm.trans u)
    · exact old (h.opened _ _ _ _ _ _ _ _ (w.trans (z.symm.trans u)))
    replace e := e.resolve_right (by rw [o]; nofun)
    obtain ⟨cmd, rfl, -⟩ := input_opening e
    refine ⟨cmd, S, I, msg, v₀, k, k', ?_⟩
    dsimp only; rw [me, d.secrets]
    exact ⟨List.mem_cons.2 (.inl (by rw [o]; rfl)), e, a⟩
  · obtain z | ⟨rfl, rfl, z⟩ := run j r'
    · obtain ⟨v₁, o, q, a, b, w⟩ := h.told _ _ _ _ _ _ (z.symm.trans u)
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, w.1, sub w.2⟩
    obtain w | ⟨v₁, m, b, kept, o, q, w, rfl, out, a⟩ := d.told _ _ _ _ (z.symm.trans u)
    · obtain ⟨v₁, o, q, a, b, w⟩ := h.told _ _ _ _ _ _ (w.trans (z.symm.trans u))
      exact ⟨v₁, o, q, old a, List.mem_cons_of_mem _ b, w.1, sub w.2⟩
    refine ⟨v₁, o, q, old (h.opened _ _ _ _ _ _ _ _ w), List.mem_cons.2 (.inl ?_), a⟩
    rw [input_openers (e.resolve_right (by rw [out]; nofun)), out]; rfl
  · rcases List.mem_cons.1 u with z | z
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact (congrArg (State.Spent · rid a) me).mpr (new a'.symm q b'.symm a m).2
    · exact keep _ _ _ (h.spent _ _ _ _ _ _ _ _ _ _ _ _ z q a m)
  · rcases List.mem_cons.1 u with z | z <;> rcases List.mem_cons.1 u' with z' | z'
    · cases ((Event.step.inj z).2.2.1).trans (Event.step.inj z').2.2.1.symm
      cases q.symm.trans q'; rfl
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z
      exact ((new a'.symm q b'.symm a m).1 (h.spent _ _ _ _ _ _ _ _ _ _ _ _ z' q' a m')).elim
    · obtain ⟨rfl, rfl, a', b', -⟩ := Event.step.inj z'
      exact ((new a'.symm q' b'.symm a m').1 (h.spent _ _ _ _ _ _ _ _ _ _ _ _ z q a m)).elim
    · exact h.once _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z q z' q' a m m'
variable (g : (c : Cell) → c.Ans)
/-- The hash of FIPS 204 at the table g. -/
abbrev shakeAt (y : Bytes) : Out := g (.inl (.inl (.H y)))
theorem stays_left {P : α → Seen E → Prop} {p : Secrets} {a : Code E α} (h : Stays (answers F (shakeAt g)) lists P a l) :
    ∀ r ∈ (fixed g (a.serve (listing F C (fun z => call (Sum.inl z)) freshly p) l)).support, P r.1 r.2 := by
  rw [Up.fixed_serve]
  induction a generalizing l with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b) r m
  | ask x k ih =>
    intro r m
    obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (b ∈ PMF.support ·) (Hop.fixed_map ..)).mp u)
    have a : answers F (shakeAt g) x v := by
      rcases x with (z | _ | _) | (_ | _ | _ | _)
      · cases z <;> first | exact (PMF.mem_support_pure_iff ..).1 hv | trivial
      all_goals first | exact (PMF.mem_support_pure_iff ..).1 hv | trivial
    refine ih v (Eq.mp ?_ (h v a)) r m
    rcases x with (_ | _ | _) | (_ | _ | _ | _) <;> rfl
/-- Each move of the ideal game keeps what the log shows. -/
theorem Began.move (h : Began (shakeAt g) c l) (x : Move (scheme F Z)) :
    ∀ r ∈ (((ideal F Z C true).fix g).host x (c, l)).support, Began (shakeAt g) r.2.1 r.2.2 := by
  intro r m
  replace m := (congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m
  cases x with
  | oracle z => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | corrupt i => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [hosting] at m
    split_ifs at m
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
    obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (Hop.fixed_map ..)).mp m)
    cases e : input Z (State.secrets (c.state i)) x with
    | none =>
      rw [e] at u
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact h.after (x' := .values fun _ => none) (y := (.refused, c.state i)) (update_self ..)
        (fun _ z => update_of_ne z ..) (List.Subset.refl _) (.inr rfl) (.keep nofun)
    | some x' =>
      rw [e] at u
      exact h.after (update_self ..) (fun _ z => update_of_ne z ..) (stays_left g (stays_grown _ l l (List.Subset.refl _)) y u)
        (.inl e) (stays_left g (step_did ..) y u)
end Graupel.Turns.Whole.Mirror
