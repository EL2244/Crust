import Refine.Yedoma.Statement.Script
import Refine.Yedoma.Proof.Builder.Follow
/-! # What single steps of the script do, and what all steps keep -/
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring)
variable [X : Engine] {α β γ : Type}

@[simp] theorem run_get {σ : Type} (s : σ) : (get : Does σ σ) s = some (s, s) := rfl
@[simp] theorem run_set {σ : Type} (s t : σ) : (set t : Does σ PUnit) s = some ((), t) := rfl
@[simp] theorem run_modify {σ : Type} (f : σ → σ) (s : σ) : (modify f : Does σ PUnit) s = some ((), f s) := rfl
theorem get_bind {σ : Type} (f : σ → Does σ α) (s : σ) : (get >>= f) s = f s s := rfl
theorem run_on {x : Build.Makes α} {s : Script} {r} : on x s = some r ↔ ∃ p, x s.program = some (r.1, p) ∧ r.2 = { s with program := p } := by
  obtain ⟨a, t⟩ := r
  simp only [on, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, p, e, h, h'⟩ => ⟨p, h ▸ e, h'.symm⟩, fun ⟨p, e, h⟩ => ⟨a, p, e, rfl, h.symm⟩⟩
theorem run_reply {x : Option α} {s : Script} {r} : reply x s = some r ↔ x = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  cases x <;> simp [reply, eq_comm]
theorem run_attempt {a : ℕ} {s : Script} {r} : attempt a s = some r ↔ ∃ h : a < s.tries.length, r = (s.tries[a], s) := run_entry
theorem run_places {a part : ℕ} {s : Script} {r} : places a part s = some r ↔
    ∃ h : a < s.tries.length, ∃ h' : part < s.tries[a].parts.length, r = (s.tries[a].parts[part], s) := by
  unfold places
  rw [run_bind]
  constructor
  · rintro ⟨t, u, e, e'⟩
    obtain ⟨h, e⟩ := run_attempt.1 e
    cases e
    exact ⟨h, run_entry.1 e'⟩
  · rintro ⟨h, e⟩
    exact ⟨_, _, run_attempt.2 ⟨h, rfl⟩, run_entry.2 e⟩
@[simp] theorem run_setTry (a : ℕ) (t : Try) (s : Script) : setTry a t s = some ((), { s with tries := s.tries.set a t }) := rfl
/-- The lists of a part are under the cap. -/
def Places.Small (x : Places) : Prop := x.fetch.length < lanes ∧ x.fetched.length < lanes ∧ x.early.length < lanes ∧ x.shift.length < lanes
theorem run_edit {a part : ℕ} {f : Places → Places} {s : Script} {r} : edit a part f s = some r ↔
    ∃ h : a < s.tries.length, ∃ h' : part < s.tries[a].parts.length, (f s.tries[a].parts[part]).Small ∧
      r = ((), { s with tries := s.tries.set a { s.tries[a] with parts := s.tries[a].parts.set part (f s.tries[a].parts[part]) } }) := by
  unfold edit
  constructor
  · intro e
    obtain ⟨t, u, e1, e⟩ := run_bind.1 e
    obtain ⟨h, e1⟩ := run_attempt.1 e1
    cases e1
    obtain ⟨t, u, e1, e⟩ := run_bind.1 e
    obtain ⟨_, h', e1⟩ := run_places.1 e1
    cases e1
    obtain ⟨t, u, e1, e⟩ := run_bind.1 e
    obtain ⟨hs, e1⟩ := run_need.1 e1
    cases e1
    exact ⟨h, h', hs, (Option.some.inj e).symm⟩
  · rintro ⟨h, h', hs, rfl⟩
    exact run_bind.2 ⟨_, _, run_attempt.2 ⟨h, rfl⟩, run_bind.2 ⟨_, _, run_places.2 ⟨h, h', rfl⟩, run_bind.2 ⟨_, _, run_need.2 ⟨hs, rfl⟩, rfl⟩⟩⟩
theorem run_want {ring : Ring} {n : ℕ} {what : Want} {s : Script} {w t} : want ring n what s = some (w, t) ↔
    ∃ p, Build.given ring n s.done s.program = some (w, p) ∧ s.wants.length < lanes ∧
      t = { s with program := p, wants := s.wants ++ [(w, what)] } := by
  unfold want
  rw [get_bind]
  constructor
  · intro e
    obtain ⟨w, u, e1, e⟩ := run_bind.1 e
    obtain ⟨p, e1, rfl⟩ := run_on.1 e1
    rw [get_bind] at e
    obtain ⟨_, u, e2, e⟩ := run_bind.1 e
    obtain ⟨hs, e2⟩ := run_need.1 e2
    cases e2; cases e
    exact ⟨p, e1, hs, rfl⟩
  · rintro ⟨p, e, hs, rfl⟩
    exact run_bind.2 ⟨_, _, run_on.2 ⟨p, e, rfl⟩, run_bind.2 ⟨_, _, rfl, run_bind.2 ⟨_, _, run_need.2 ⟨hs, rfl⟩, rfl⟩⟩⟩
theorem forM_as_fold {σ : Type} (l : List γ) (f : γ → Does σ PUnit) : l.forM f = l.foldlM (fun _ c => f c) () := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.foldlM_cons]; simp only [← ih]; rfl

/-! ## What stays -/
/-- t has the fixed parts of s, its round, and the facts of its attempts. -/
structure Same (s t : Script) : Prop where
  (p : t.p = s.p) (limits : t.limits = s.limits) (online : t.online = s.online) (mu : t.mu = s.mu) (gates : t.gates = s.gates)
  (done : t.done = s.done) (facts : t.tries.map (·.facts) = s.tries.map (·.facts))
theorem Same.refl (s : Script) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {s t u : Script} (a : Same s t) (b : Same t u) : Same s u :=
  ⟨b.p.trans a.p, b.limits.trans a.limits, b.online.trans a.online, b.mu.trans a.mu, b.gates.trans a.gates, b.done.trans a.done,
    b.facts.trans a.facts⟩
theorem Same.length {s t : Script} (a : Same s t) : t.tries.length = s.tries.length := by simpa using congrArg List.length a.facts
theorem Same.plain {s t : Script} (a : Same s t) (h : s.Plain) : t.Plain := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨a.p ▸ h1, a.online ▸ h2, a.done ▸ h3, a.length ▸ h4, fun x hx => ?_⟩
  have : x.facts ∈ s.tries.map (·.facts) := a.facts ▸ List.mem_map_of_mem hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  rw [a.p, ← e]; exact h5 y hy
theorem Same.single {s t : Script} (a : Same s t) : t.single ↔ s.single := by simp [Script.single, a.length]
theorem same_set {s : Script} {a : ℕ} (h : a < s.tries.length) {t : Try} (e : t.facts = s.tries[a].facts) :
    Same s { s with tries := s.tries.set a t } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [List.map_set, e]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  by_cases hi : a = i
  · subst hi; simp
  · simp [hi]

/-- Each run of x keeps these. -/
def Keeps (x : Grows α) : Prop := ∀ ⦃s a t⦄, x s = some (a, t) → Same s t
theorem Keeps.pure (a : α) : Keeps (pure a) := fun _ _ _ e => by cases e; exact .refl _
theorem Keeps.bind {x : Grows α} {f : α → Grows β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := fun _ _ _ e => by
  obtain ⟨_, _, e1, e2⟩ := run_bind.1 e
  exact (hx e1).trans (hf _ e2)
theorem Keeps.map {x : Grows α} {f : α → β} (hx : Keeps x) : Keeps (f <$> x) := fun _ _ _ e => by
  obtain ⟨_, _, e1, e2⟩ := run_map.1 e
  cases e2; exact hx e1
theorem Keeps.ite {p : Prop} [Decidable p] {x y : Grows α} (hx : Keeps x) (hy : Keeps y) : Keeps (if p then x else y) := by
  split <;> assumption
theorem Keeps.get : Keeps (get : Grows Script) := fun _ _ _ e => by cases e; exact .refl _
theorem Keeps.modify {f : Script → Script} (h : ∀ s, Same s (f s)) : Keeps (modify f : Grows PUnit) := fun _ _ _ e => by cases e; exact h _
theorem Keeps.need (p : Prop) : Keeps (need p) := fun _ _ _ e => by obtain ⟨-, e⟩ := run_need.1 e; cases e; exact .refl _
theorem Keeps.entry (l : List α) (i : ℕ) : Keeps (entry l i) := fun _ _ _ e => by obtain ⟨_, e⟩ := run_entry.1 e; cases e; exact .refl _
theorem Keeps.on (x : Build.Makes α) : Keeps (on x) := fun _ _ _ e => by
  obtain ⟨_, -, e⟩ := run_on.1 e; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Keeps.reply (x : Option α) : Keeps (reply x) := fun _ _ _ e => by obtain ⟨-, e⟩ := run_reply.1 e; cases e; exact .refl _
theorem Keeps.foldlM {f : α → γ → Grows α} (h : ∀ a c, Keeps (f a c)) (l : List γ) (a : α) : Keeps (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact .pure a
  | cons c l ih => rw [List.foldlM_cons]; exact (h a c).bind ih
theorem Keeps.forM {f : γ → Grows PUnit} (h : ∀ c, Keeps (f c)) (l : List γ) : Keeps (l.forM f) := by
  rw [forM_as_fold]; exact .foldlM (fun _ c => h c) l ()
theorem Keeps.mapM {f : γ → Grows β} (h : ∀ c, Keeps (f c)) (l : List γ) : Keeps (l.mapM f) := by
  rw [mapM_as_fold]; exact .foldlM (fun _ c => (h c).map) l []
theorem keeps_tagged (i) : Keeps (tagged i) := .on _
theorem keeps_attempt (a) : Keeps (attempt a) := Keeps.get.bind fun _ => .entry _ _
theorem keeps_places (a part) : Keeps (places a part) := (keeps_attempt a).bind fun _ => .entry _ _
theorem keeps_edit (a part f) : Keeps (edit a part f) := fun _ _ _ e => by
  obtain ⟨h, _, -, e⟩ := run_edit.1 e; cases e; exact same_set h rfl
theorem keeps_want (ring n what) : Keeps (want ring n what) := fun _ _ _ e => by
  obtain ⟨_, -, -, e⟩ := run_want.1 e; cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem same_rfl {s t : Script} (h : t.tries = s.tries := by rfl) (h1 : t.p = s.p := by rfl) (h2 : t.limits = s.limits := by rfl)
    (h3 : t.online = s.online := by rfl) (h4 : t.mu = s.mu := by rfl) (h5 : t.gates = s.gates := by rfl) (h6 : t.done = s.done := by rfl) :
    Same s t := ⟨h1, h2, h3, h4, h5, h6, by rw [h]⟩

variable (y : Replies)
theorem keeps_hash : Keeps (hash y) := Keeps.get.bind fun _ => .foldlM (fun _ a _ _ _ e => by
  obtain ⟨t, _, e1, e⟩ := run_bind.1 e
  obtain ⟨h, e1⟩ := run_attempt.1 e1; cases e1
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨-, e1⟩ := run_need.1 e1; cases e1
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨-, e1⟩ := run_reply.1 e1; cases e1
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨-, e1⟩ := run_need.1 e1; cases e1
  cases e; exact same_set h rfl) _ _
theorem keeps_fetch (a part keep) : Keeps (fetch a part keep) := Keeps.get.bind fun _ => (Keeps.on _).bind fun _ =>
  (Keeps.forM (fun _ => (keeps_attempt _).bind fun _ => (Keeps.need _).bind fun _ => (Keeps.on _).bind fun _ =>
    (keeps_want ..).bind fun _ => (keeps_want ..).bind fun _ => (keeps_edit ..).bind fun _ =>
      .ite ((Keeps.on _).bind fun _ => keeps_edit ..) (.pure _)) _).bind fun _ => keeps_tagged _
theorem keeps_shift (a part) : Keeps (shift a part) := by
  refine Keeps.get.bind fun s => ?_
  have rest : Keeps (do
      on (Build.named a 6)
      (List.range s.p.slots).forM fun r => do
        let (e, b, z) ← entry (← places a part).fetch r
        on (Build.turnTo r)
        let left ← want .Short (z.rows * z.cols) (.outer a part r)
        let zeta ← want .Short z.cols (.masks a part r)
        if s.p.flat then do
          let (early, v) ← on (Build.early (plain left 0) e b z zeta (s.done + 1))
          edit a part fun x => { x with early := x.early ++ [early], shift := x.shift ++ [v] }
        else do
          let kept ← entry (← places a part).fetched r
          let v ← on (Build.openDot (plain left 0) (plain kept 0) ⟨z.cols, 1, 1, z.rows⟩ zeta s.online s.done)
          edit a part fun x => { x with shift := x.shift ++ [v] }
      tagged 45 : Grows Unit) := (Keeps.on _).bind fun _ =>
    (Keeps.forM (fun _ => (keeps_places ..).bind fun _ => (Keeps.entry ..).bind fun ⟨_, _, _⟩ => (Keeps.on _).bind fun _ =>
      (keeps_want ..).bind fun _ => (keeps_want ..).bind fun _ => .ite ((Keeps.on _).bind fun ⟨_, _⟩ => keeps_edit ..)
        ((keeps_places ..).bind fun _ => (Keeps.entry ..).bind fun _ => (Keeps.on _).bind fun _ => keeps_edit ..)) _).bind fun _ => keeps_tagged _
  exact .ite ((keeps_fetch ..).bind fun _ => rest) rest
theorem keeps_afterwards (side) : Keeps (afterwards side) := Keeps.get.bind fun _ => (Keeps.on _).bind fun _ =>
  (Keeps.forM (fun ⟨_, _⟩ => (Keeps.on _).bind fun _ => .forM (fun _ => (Keeps.on _).bind fun _ => (keeps_places ..).bind fun _ =>
    (Keeps.entry ..).bind fun _ => (Keeps.on _).bind fun _ => keeps_edit ..) _) _).bind fun _ => (Keeps.on _).bind fun _ => keeps_tagged _
theorem keeps_mark (a part) : Keeps (mark y a part) := Keeps.get.bind fun _ => (keeps_attempt _).bind fun _ =>
  (keeps_places ..).bind fun _ => (Keeps.reply _).bind fun _ => (keeps_edit ..).bind fun _ => (Keeps.on _).bind fun _ =>
    (Keeps.entry ..).bind fun _ => (Keeps.on _).bind fun _ => (keeps_want ..).bind fun _ => (keeps_want ..).bind fun _ =>
      (keeps_want ..).bind fun _ => (Keeps.on _).bind fun _ => (keeps_edit ..).bind fun _ => keeps_tagged _
theorem keeps_retry (a : ℕ) {g : Try → Try} (hg : ∀ t, (g t).facts = t.facts) : Keeps (attempt a >>= fun t => setTry a (g t)) :=
  fun _ _ _ e => by
    obtain ⟨t, _, e1, e⟩ := run_bind.1 e
    obtain ⟨h, e1⟩ := run_attempt.1 e1; cases e1; cases e
    exact same_set h (hg _)
theorem keeps_filter (side) : Keeps (filter y side) := Keeps.get.bind fun _ =>
  (Keeps.forM (fun ⟨_, _⟩ => (keeps_places ..).bind fun _ => (Keeps.reply _).bind fun _ => keeps_retry _ fun _ => rfl) _).bind fun _ =>
    Keeps.get.bind fun _ => .pure _
theorem keeps_checks (number) : Keeps (checks number) := Keeps.get.bind fun _ => (Keeps.need _).bind fun _ => (Keeps.on _).bind fun _ =>
  (Keeps.on _).bind fun _ => (Keeps.modify fun _ => same_rfl).bind fun _ => keeps_tagged _
theorem keeps_begin : Keeps begin := fun s _ _ e => by
  unfold begin at e
  rw [get_bind] at e
  generalize s.living 0 = l at e
  rcases l with _ | ⟨⟨a, b⟩, l⟩
  case cons =>
    simp only at e
    split at e
    · cases e; exact .refl _
    · obtain ⟨_, _, e1, e⟩ := run_bind.1 e
      obtain ⟨-, e1⟩ := run_need.1 e1; cases e1
      obtain ⟨_, _, e1, e⟩ := run_bind.1 e
      cases e1
      exact Same.trans same_rfl (((keeps_checks 1).bind fun _ => .pure _) e)
  case nil => cases e; exact .refl _
theorem keeps_due : Keeps due := Keeps.get.bind fun s => by
  cases s.check with
  | none => exact .pure _
  | some c => exact (Keeps.on _).bind fun _ => .pure _
theorem keeps_opens (stage total) : Keeps (opens stage total) := by
  refine Keeps.get.bind fun s => ?_
  have rest (slots : List ℕ) : Keeps (do
      need (total < lanes)
      on (Build.named s.current 6)
      modify ({ · with pieces := [] })
      (List.range s.p.t).forM fun i => do
        let first := cut total i s.p.t
        let n := cut total (i + 1) s.p.t - first
        let parts ← slots.foldlM (init := []) fun out r => do
          on (Build.turnTo r)
          if n = 0 then pure out else (out ++ [·]) <$> want .Residue n (match stage with
            | .low => .low s.current r first n | .band => .band first n | _ => .release s.current r first n)
        on (Build.turnTo 0)
        if parts ≠ [] then do
          let senders := panel s.online i (s.p.f + 1)
          let u ← on (if parts.length = 1 then Build.open [] parts.head? senders s.done else Build.openParts parts senders s.done)
          modify fun s => { s with pieces := s.pieces ++ [u] }
      on (Build.tag 0#u64)
      modify ({ · with stage }) : Grows Unit) := (Keeps.need _).bind fun _ => (Keeps.on _).bind fun _ =>
    (Keeps.modify fun _ => same_rfl).bind fun _ => (Keeps.forM (fun _ => (Keeps.foldlM (fun _ _ => (Keeps.on _).bind fun _ =>
      .ite (.pure _) (keeps_want ..).map) _ _).bind fun _ => (Keeps.on _).bind fun _ =>
        .ite ((Keeps.on _).bind fun _ => .modify fun _ => same_rfl) (.pure _)) _).bind fun _ =>
          (Keeps.on _).bind fun _ => .modify fun _ => same_rfl
  exact .ite ((Keeps.pure _).bind rest) ((keeps_attempt _).map.bind rest)
theorem keeps_sealLow (b) : Keeps (sealLow b) := Keeps.get.bind fun _ => .ite (.on _) (.pure _)
theorem keeps_after (number) : Keeps (after number) := (Keeps.modify fun _ => same_rfl).bind fun _ => Keeps.get.bind fun s =>
  keeps_due.bind fun _ => .ite (.pure _) (.ite ((Keeps.modify fun _ => same_rfl).bind fun _ => (keeps_sealLow _).bind fun _ => (keeps_opens ..).bind fun _ =>
    (keeps_sealLow _).bind fun _ => .ite (keeps_afterwards _) (.pure _)) (by split <;> exact keeps_opens ..))
theorem keeps_counted (goes number) : Keeps (counted goes number) := by
  refine .ite ((keeps_checks _).bind fun _ => (keeps_after _).bind fun _ => .pure _) (Keeps.get.bind fun s => ?_)
  rw [← bind_assoc]
  exact (keeps_retry (g := fun t => { t with alive := false }) _ fun _ => rfl).bind fun _ => keeps_begin.bind fun more =>
    .ite (p := more = true) ((keeps_after 1).bind fun _ => .pure _) (.pure _)
theorem keeps_enter (side) : Keeps (enter side) := by
  refine Keeps.get.bind fun s => (Keeps.forM (fun ⟨a, part⟩ => ?_) _).bind fun _ =>
    .ite ((keeps_afterwards _).bind fun _ => .modify fun _ => same_rfl) (.modify fun _ => same_rfl)
  have h : Keeps (if s.p.flat then shift a part else fetch a part true) := .ite (keeps_shift ..) (keeps_fetch ..)
  exact .ite (Keeps.get.bind fun _ => (Keeps.need _).bind fun _ => (Keeps.modify fun _ => same_rfl).bind fun _ => h) h
theorem keeps_tallies (t) : Keeps (tallies y t) := fun s _ _ e => by
  unfold tallies at e
  rw [get_bind] at e
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨-, e1⟩ := run_reply.1 e1; cases e1
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨_, e1⟩ := run_attempt.1 e1; cases e1
  obtain ⟨_, _, e1, e⟩ := run_bind.1 e
  obtain ⟨-, e1⟩ := run_need.1 e1; cases e1
  cases e; exact same_rfl
theorem keeps_banded : Keeps (banded y) := Keeps.get.bind fun s => by
  split
  · exact (keeps_attempt _).bind fun _ => (Keeps.reply _).bind fun _ => (Keeps.need _).bind fun _ => .pure _
  · exact .pure _

theorem keeps_marks (side) : Keeps (marks y side) := by
  refine Keeps.get.bind fun s => ?_
  have last : Keeps (do
      if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1
      modify ({ · with stage := .mark side })
      pure true : Grows Bool) := .ite ((keeps_afterwards _).bind fun _ => (Keeps.modify fun _ => same_rfl).bind fun _ => .pure _)
    ((Keeps.modify fun _ => same_rfl).bind fun _ => .pure _)
  have mid (b : Bool) : Keeps (if ¬ b then pure false else do
      (s.living side).forM fun (a, part) => mark y a part
      if ¬ (← if (side = 1 ∧ s.single) ∧ ¬ s.p.flat then begin else pure true) then pure false else do
      if side = 1 ∧ s.p.flat ∧ ¬ s.single then afterwards 1
      modify ({ · with stage := .mark side })
      pure true : Grows Bool) := .ite (.pure _) ((Keeps.forM (fun ⟨_, _⟩ => keeps_mark ..) _).bind fun _ =>
    .ite (keeps_begin.bind fun _ => .ite (.pure _) last) ((Keeps.pure _).bind fun _ => .ite (.pure _) last))
  exact .ite (keeps_begin.bind mid) ((Keeps.pure _).bind mid)

theorem keeps_marked (side) : Keeps (marked y side) := by
  refine (keeps_filter y _).bind fun _ => .ite (.pure _) (.ite ((keeps_enter _).bind fun _ => .pure _) (Keeps.get.bind fun s => ?_))
  have last (b : Bool) : Keeps (if ¬ b then pure false else do after 1; pure true : Grows Bool) :=
    .ite (.pure _) ((keeps_after _).bind fun _ => .pure _)
  exact .ite ((Keeps.pure _).bind last) (keeps_begin.bind last)
theorem keeps_step (t) : Keeps (step y t) := by
  refine Keeps.get.bind fun s => ?_
  cases s.stage
  · exact (keeps_hash y).bind fun whole => .ite (p := whole = true) ((keeps_enter _).bind fun _ => .pure _) (.pure _)
  · exact Keeps.get.bind fun _ => (Keeps.forM (fun ⟨_, _⟩ => keeps_shift ..) _).bind fun _ =>
      (Keeps.modify fun _ => same_rfl).bind fun _ => .pure _
  · exact keeps_marks ..
  · exact keeps_marked ..
  · exact (keeps_after _).bind fun _ => .pure _
  · exact (keeps_tallies ..).bind fun _ => Keeps.get.bind fun _ => keeps_counted ..
  · exact (keeps_banded y).bind fun _ => keeps_counted ..
  · exact .pure _

end Refine.Yedoma.Sign
