import MoulinMajority.Strong.Proof.Link
import MoulinMajority.Witness.Runs.MoreSigAll
/-! # What each move leaves of the runs, on any path of the game -/
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games
variable {G : Setup} {g : Oracles} {s s' : State G} {a : OnlineRun G} {c : ℕ} {w : World G} {b : Bool}

abbrev Plainly {β : Type} (p : PostCommit G β) : Prop := EveryL (·.step = .other) AnyAsk p
/-- The run has sent no step of an online phase, and never will. -/
def Calm (a : OnlineRun G) : Prop := (∀ e ∈ a.log, e.1.step = .other) ∧ ∀ k ∈ a.wait, ∀ r l, Plainly (k r l)
def Rests (a : OnlineRun G) : Prop := a.result ≠ none → a.wait = none
theorem plainly_listing (i s e x) : Plainly (listing i s e x : PostCommit G _) := EveryL.map _ (EveryL.flight rfl)
theorem plainly_batched (t i n x more) : Plainly (openBatched (G := G) t i n x more) := by
  unfold openBatched
  exact EveryL.bind (EveryL.flight rfl) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => EveryL.bind (plainly_listing ..) fun _ =>
    EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
theorem plainly_storing (s key share) : Plainly (storing (G := G) s key share) := by
  unfold storing
  exact EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (EveryL.flight rfl) fun _ => EveryL.ask trivial
theorem plainly_flow (e : Entry G) : Plainly e.flow := by
  unfold Entry.flow; split <;> refine EveryL.map _ ?_
  · unfold keygenFinish openChecked
    exact EveryL.bind (EveryL.flight rfl) fun _ => EveryL.bind (EveryL.bind (plainly_listing ..) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial)
      fun _ => EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (plainly_batched ..) fun _ =>
        EveryL.bind (EveryL.require _) fun _ => EveryL.bind (EveryL.require _) fun _ => plainly_storing ..
  · unfold openMaskedKey
    exact EveryL.bind (plainly_batched ..) fun _ => EveryL.bind (EveryL.ask trivial) fun _ => trivial
  · unfold resharing
    exact EveryL.bind (EveryL.flight rfl) fun _ => EveryL.bind (plainly_listing ..) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ =>
      EveryL.bind (plainly_listing ..) fun _ => EveryL.bind (EveryL.require _) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ =>
        EveryL.bind (EveryL.fitted _ _ _) fun _ => EveryL.bind (EveryL.require _) fun _ => plainly_storing ..
theorem plainly_head {P : PostCommit G (Option ReadyBatch)} (h : Plainly P) : Plainly (P.head g) := by
  induction P with
  | ask x k ih => exact ih _ (h.2 _)
  | _ => exact h
theorem take_wait {tags ap r p y} (h : a.take tags ap r p = some y) : ∃ k, a.wait = some k ∧ ∀ P, y = .inr P → ∃ l, P = k r l := by
  unfold Run.take at h
  rcases hk : a.wait with _ | k <;> rw [hk] at h
  · cases h
  refine ⟨k, rfl, ?_⟩
  rintro P rfl
  rcases hl : a.log.head? with _ | ⟨f, m⟩ <;> rw [hl] at h
  · cases h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  split_ifs at h <;> first | cases h | (unfold Option.elim at h; split at h <;> cases h; exact ⟨_, rfl⟩)

theorem ends_ne {i} (h : i ≠ c) (P) : (s.ends g c a P).2.runs[i]? = s.runs[i]? := by
  rw [← called_runs g s a P]; unfold State.ends; dsimp only; split
  exacts [List.getElem?_set_ne h.symm, List.getElem?_modify_ne _ _ h.symm, rfl]
theorem ends_length (P) : (s.ends g c a P).2.runs.length = s.runs.length := by
  rw [← called_runs g s a P]; unfold State.ends; dsimp only; split
  exacts [List.length_set, List.length_modify .., rfl]
theorem ends_at (h : s.runs[c]? = some a) (hw : a.wait = none) (P) : ∃ a', (s.ends g c a P).2.runs[c]? = some a' ∧ a'.party = a.party ∧
    a'.own = a.own ∧ ((∀ e ∈ a.log, e.1.step = .other) → Plainly P → Calm a') ∧ (a.result = none → Rests a') := by
  have r := called_runs g s a P
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have p := plainly_head (g := g) (P := P)
  unfold State.ends; dsimp only; split
  · rename_i f k e
    rw [e] at p
    exact ⟨_, List.getElem?_set_self (r ▸ lt), rfl, rfl, fun l q => ⟨List.forall_mem_cons.2 ⟨(p q).1, l⟩, by rintro _ ⟨⟩; exact (p q).2⟩,
      fun n m => (m n).elim⟩
  · rename_i b e
    refine ⟨{ a with result := b }, ?_, rfl, rfl, fun l _ => ⟨l, by simp [hw]⟩, fun _ _ => hw⟩
    dsimp only; rw [List.getElem?_modify_eq, r, h]; rfl
  · exact ⟨a, r ▸ h, rfl, rfl, fun l _ => ⟨l, by simp [hw]⟩, fun _ _ => hw⟩

/-- Old runs keep their place, party and points, and new runs meet a test. -/
structure Turns (new : OnlineRun G → Prop) (still : Prop) (s s' : State G) : Prop where
  old : ∀ (i : ℕ) a, s.runs[i]? = some a → ∃ a', s'.runs[i]? = some a' ∧ a'.party = a.party ∧ a'.own = a.own ∧ (Calm a → Calm a') ∧
    (Rests a → Rests a') ∧ (still → a.wait = none → a' = a)
  fresh : ∀ i a', s.runs.length ≤ i → s'.runs[i]? = some a' → Rests a' ∧ new a'
theorem Turns.refl (new still) (s : State G) : Turns new still s s :=
  ⟨fun _ a h => ⟨a, h, rfl, rfl, id, id, fun _ _ => rfl⟩, fun _ _ l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)⟩
theorem Turns.all {new still} (m : Turns new still s s') {E E' : OnlineRun G → Prop} (h : ∀ a ∈ s.runs, E a)
    (old : ∀ a a', a'.party = a.party → a'.own = a.own → (Calm a → Calm a') → (Rests a → Rests a') → E a → E' a')
    (fresh : ∀ a', Rests a' → new a' → E' a') : ∀ a ∈ s'.runs, E' a := fun a' ha => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  by_cases l : i < s.runs.length
  · obtain ⟨x, hx, p, o, q, r, -⟩ := m.old i _ (List.getElem?_eq_getElem l)
    cases hi.symm.trans hx
    exact old _ _ p o q r (h _ (List.getElem_mem l))
  · exact let ⟨r, n⟩ := m.fresh i a' (by omega) hi; fresh a' r n
theorem moves_added {new still} {x : OnlineRun G} {s₁ : State G} {P} (len : s₁.runs.length = s.runs.length + 1) (hx : s₁.runs[s.runs.length]? = some x)
    (hw : x.wait = none) (hr : x.result = none) (old : ∀ (i : ℕ) a, s.runs[i]? = some a → ∃ a', s₁.runs[i]? = some a' ∧ a'.party = a.party ∧ a'.own = a.own ∧
      (Calm a → Calm a') ∧ (Rests a → Rests a') ∧ (still → a.wait = none → a' = a))
    (n : ∀ a', a'.party = x.party → a'.own = x.own → ((∀ e ∈ x.log, e.1.step = .other) → Plainly P → Calm a') → new a') :
    Turns new still s (s₁.ends g s.runs.length x P).2 := by
  refine ⟨fun i a h => ?_, fun i a' l h => ?_⟩
  · rw [ends_ne (List.getElem?_eq_some_iff.1 h).1.ne]; exact old i a h
  · have := (List.getElem?_eq_some_iff.1 h).1
    rw [ends_length, len] at this
    obtain rfl : i = s.runs.length := by omega
    obtain ⟨y, hy, p, o, q, r⟩ := ends_at (g := g) hx hw P
    cases h.symm.trans hy
    exact ⟨r hr, n _ p o q⟩
theorem moves_enter (e : Entry G) : ∀ q ∈ (fixed g (State.enter realHooks e s)).support,
    Turns (fun a => Calm a ∧ a.party = e.party ∧ ∃ u, a.own = (e.run s u).own) True s q.2 := by
  intro q hq
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hq
  obtain ⟨u, -, hq⟩ := hq
  rw [show (realHooks : Hooks G _) = plainHooks fun _ => drawWideMask from rfl, fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hq
  subst hq
  exact moves_added (by simp [State.add]) (add_get ..) rfl rfl (fun i a h => ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h,
    rfl, rfl, id, id, fun _ _ => rfl⟩) fun a' p o k => ⟨k nofun (plainly_flow e), p, u, o⟩
theorem moves_answer (x : OnlineMove G) : ∀ q ∈ (fixed g (State.answer realHooks x s)).support,
    Turns (fun a => (∃ c ts m, x = .sign c ts m) ∧ q.2.sessions ≠ [] ∧ ∃ b ∈ s.runs, a.party = b.party ∧ a.own = b.own)
      (∀ c ts m, x ≠ .sign c ts m) s q.2 := by
  intro q hq
  have same {β : Type} {y : β} {q : β × State G} {new still} (h : q ∈ (fixed g (pure (y, s) : Box.X _)).support) : Turns new still s q.2 :=
    (PMF.mem_support_pure_iff ..).1 h ▸ .refl ..
  rw [show (realHooks : Hooks G _) = plainHooks fun _ => drawWideMask from rfl] at hq
  cases x with
  | ora z => exact same hq
  | look => exact same hq
  | sign c ts msg =>
    rw [answer_wave] at hq; split at hq
    · exact same hq
    rename_i a ha; split at hq
    swap; · exact same hq
    rename_i pool hp; split_ifs at hq
    swap; · exact same hq
    rw [fixed_settle g _ _ _ (waved_get ..), PMF.mem_support_pure_iff] at hq
    have ne : q.2.sessions ≠ [] := by rw [hq]; exact List.cons_ne_nil _ _
    refine hq ▸ moves_added (by simp [State.waved]) (waved_get ..) rfl rfl (fun i b h => ?_) fun a' p o _ =>
      ⟨⟨_, _, _, rfl⟩, hq ▸ ne, a, List.mem_of_getElem? ha, p, o⟩
    have lt := (List.getElem?_eq_some_iff.1 h).1
    rw [State.waved]; dsimp only
    rw [List.getElem?_append_left (by simpa using lt)]
    by_cases e : c = i
    · subst e; cases ha.symm.trans h
      exact ⟨_, List.getElem?_set_self lt, rfl, rfl, id, fun r _ => r (by rw [hp]; nofun), fun n => (n _ _ _ rfl).elim⟩
    · exact ⟨b, (List.getElem?_set_ne e).trans h, rfl, rfl, id, id, fun _ _ => rfl⟩
  | next c y p =>
    rw [answer_next] at hq; split at hq
    · exact same hq
    rename_i a ha
    have lt := (List.getElem?_eq_some_iff.1 ha).1
    have none' {new : OnlineRun G → Prop} {s₁ : State G} (len : s₁.runs.length = s.runs.length) : ∀ i a', s.runs.length ≤ i → s₁.runs[i]? = some a' → Rests a' ∧ new a' :=
      fun i _ l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)
    split at hq
    · exact same hq
    · rename_i x ht
      obtain ⟨k, hk, -⟩ := take_wait ht
      cases (PMF.mem_support_pure_iff ..).1 hq
      refine ⟨fun i b h => ?_, none' List.length_set⟩
      by_cases e : c = i
      · subst e; cases ha.symm.trans h
        exact ⟨_, put_get ha _, rfl, rfl, fun n => ⟨n.1, nofun⟩, fun _ _ => rfl, fun _ n => by rw [n] at hk; cases hk⟩
      · exact ⟨b, (List.getElem?_set_ne e).trans h, rfl, rfl, id, id, fun _ _ => rfl⟩
    · rename_i P ht
      obtain ⟨k, hk, hP⟩ := take_wait ht
      obtain ⟨l, rfl⟩ := hP P rfl
      rw [fixed_settle g _ _ _ (put_get ha _), PMF.mem_support_pure_iff] at hq
      subst hq
      refine ⟨fun i b h => ?_, none' ((ends_length _).trans List.length_set)⟩
      by_cases e : c = i
      · subst e; cases ha.symm.trans h
        obtain ⟨a', h', p, o, q, r⟩ := ends_at (g := g) (put_get ha (a.took y)) rfl (k y l)
        exact ⟨a', h', p, o, fun n => q n.1 (n.2 k hk y l), fun n => r (by_contra fun m => by rw [n m] at hk; cases hk),
          fun _ n => by rw [n] at hk; cases hk⟩
      · exact ⟨b, (ends_ne (Ne.symm e) _).trans ((List.getElem?_set_ne e).trans h), rfl, rfl, id, id, fun _ _ => rfl⟩

theorem late_online {tk} {x : Move G} {u f} (h : MoveOutcome.late u f ∈ (w.ahead tk x).support) : x = .online u := by
  cases x with
  | online y => cases (PMF.mem_support_pure_iff ..).1 h; rfl
  | look => cases (PMF.mem_support_pure_iff ..).1 h
  | start j t => have := (PMF.mem_support_pure_iff ..).1 h; split_ifs at this
  | abort c => have := (PMF.mem_support_pure_iff ..).1 h; split at this <;> cases this
  | reply c r p =>
    simp only [World.ahead] at h; split at h
    · obtain ⟨w₁, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      have : ∃ a k, MoveOutcome.late u f = w₁.land c r p a k := by
        split_ifs at h <;> obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h <;> exact ⟨_, _, (PMF.mem_support_pure_iff ..).1 h⟩
      obtain ⟨a, k, e⟩ := this
      unfold World.land at e; split at e <;> cases e
    · cases (PMF.mem_support_pure_iff ..).1 h
    · cases (PMF.mem_support_pure_iff ..).1 h
theorem step_cases (hG : G.Ok) (sane : w.Sane Task.plan) {x : Move G} {r y} (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x (w, s, b)).support) :
    (∃ w', y = (w', s, b) ∧ w'.Sane Task.plan ∧ w.Goes s.takes w') ∨
    (∃ u, x = .online u ∧ ∃ q ∈ (fixed g (State.answer realHooks u s)).support, y = (w, q.2, b)) ∨
    ∃ w' a κ I, w.Passing s.takes w' a κ I ∧ let w₂ := if (w.committed.lookup I).isSome then w' else w'.with I 0
      ∃ q ∈ (fixed g (State.enter realHooks (w₂.entryAt I a κ) s)).support, y = (w₂, q.2, b) := by
  obtain ⟨o, ho, h⟩ := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (at' Task.plan g) x w (s, b) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ ▸ h)
  have F := (fronts_holds G w s.takes x hG sane).2 o ho
  cases o with
  | said r' w' => cases (PMF.mem_support_pure_iff ..).1 h; exact .inl ⟨w', rfl, F.1, F.2.1⟩
  | late u f =>
    obtain ⟨v, hv, e⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    cases e; exact .inr (.inl ⟨u, late_online ho, q, hq, rfl⟩)
  | pass w' a κ f =>
    obtain ⟨I, P⟩ := F
    simp only [MoveOutcome.rest, P.run.2.2, Option.elim, P.grows.passed, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨z, hz, v, hv, e⟩ := h
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    cases e
    refine .inr (.inr ⟨w', a, κ, I, P, ?_⟩)
    split_ifs at hz ⊢
    · cases (PMF.mem_support_pure_iff ..).1 hz; exact ⟨q, hq, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
      simp only [at', mode', Bool.false_eq_true, false_and, if_false, Nat.not_lt_zero, and_false, exists_false] at hn
      cases (PMF.mem_support_pure_iff ..).1 hn
      exact ⟨q, hq, rfl⟩

/-! ## What holds on each path -/
/-- The noise points of a run follow from its session and its party. -/
def Tied (w : World G) (ds : List (Due G)) (a : OnlineRun G) : Prop := ∃ D y, ds[a.own.1]? = some D ∧ w.committed[a.own.1]? = some y ∧
  ∀ τ, a.own.2 (.noise τ) = fill D.base.afterCommit.task a.party 0 (D.raw a.party + y.2 a.party) (.noise τ)
structure Held (z : Play G) : Prop where
  sane : z.1.Sane Task.plan
  rests : ∀ a ∈ z.2.1.runs, Rests a
  calm : z.2.1.sessions = [] → ∀ a ∈ z.2.1.runs, Calm a
  tied : ∃ ds, z.1.Owes ds ∧ ∀ a ∈ z.2.1.runs, Tied z.1 ds a
theorem owes_goes {tk w' ds} (h : w.Owes ds) (m : w.Goes tk w') : w'.Owes ds := by
  unfold World.Owes; rw [m.passed]; exact List.Forall₂.imp (fun D y h => ⟨h.1, m.pays D h.2⟩) h
theorem held_step (hG : G.Ok) {x : Move G} {z r y} (i : Held z) (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Held y := by
  obtain ⟨w, s, b⟩ := z
  obtain ⟨ds, ow, td⟩ := i.tied
  rcases step_cases hG i.sane h with ⟨w', rfl, sane, m⟩ | ⟨u, rfl, q, hq, rfl⟩ | ⟨w', a, κ, I, P, q, hq, rfl⟩
  · exact ⟨sane, i.rests, i.calm, ds, owes_goes ow m, fun a ha => by unfold Tied; rw [m.passed]; exact td a ha⟩
  · have m := moves_answer u q hq
    have gr := (Strong.grows_answer (g := g) (fun _ => drawWideMask) u s q hq).2.1
    exact ⟨i.sane, m.all i.rests (fun _ _ _ _ _ r => r) fun _ r _ => r,
      fun e => m.all (i.calm (List.eq_nil_of_subset_nil (e ▸ gr))) (fun _ _ _ _ k _ => k) fun _ _ n => (n.2.1 e).elim,
      ds, ow, m.all td (fun _ _ p o _ _ t => by unfold Tied; rwa [p, o]) fun _ _ ⟨_, _, b, hb, p, o⟩ => by unfold Tied; rw [p, o]; exact td b hb⟩
  · have m := moves_enter _ q hq
    have gr := (Strong.grows_enter (g := g) (fun _ => drawWideMask) _ s q hq).2.1
    have ow' := owes_goes ow P.grows
    obtain ⟨w₂, ds₂, e, sane, ow₂, run, td₂⟩ : ∃ w₂ ds₂, (if (w.committed.lookup I).isSome then w' else w'.with I 0) = w₂ ∧ w₂.Sane Task.plan ∧
        w₂.Owes ds₂ ∧ a ∈ w₂.runs ∧ ∀ b ∈ s.runs, Tied w₂ ds₂ b := by
      have sane := P.sane
      split_ifs at sane ⊢
      · exact ⟨_, ds, rfl, sane, ow', P.run.1, fun b hb => by unfold Tied; rw [P.grows.passed]; exact td b hb⟩
      · refine ⟨_, _, rfl, sane 0, (firsts_holds G w' ds a κ I s hG sane ow' P.run.1 P.run.2.1 P.run.2.2).1 0, P.run.1, fun b hb => ?_⟩
        obtain ⟨D, y, h1, h2, h3⟩ := td b hb
        exact ⟨D, y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1).trans h1, by
          show (w'.committed ++ _)[_]? = _
          rw [P.grows.passed]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h2).1).trans h2, h3⟩
    rw [e] at m ⊢
    refine ⟨sane, m.all i.rests (fun _ _ _ _ _ r => r) fun _ r _ => r,
      fun e => m.all (i.calm (List.eq_nil_of_subset_nil (e ▸ gr))) (fun _ _ _ _ k _ => k) fun _ _ n => n.1,
      ds₂, ow₂, m.all td₂ (fun _ _ p o _ _ t => by unfold Tied; rwa [p, o]) fun a' _ ⟨_, p, u, o⟩ => ?_⟩
    obtain ⟨no, D, v, hD, hc, en, -, up, -⟩ := enters_holds G w₂ ds₂ a κ I hG sane ow₂ run P.run.2.1 P.run.2.2
    rw [en] at p o
    refine ⟨D, (I, v), by rw [o]; exact hD, by rw [o]; exact hc, fun τ => ?_⟩
    have t : D.base.afterCommit.task = a.transcript.afterCommit.task := by rw [Transcript.after_t, Transcript.after_t, ← up]; rfl
    rw [o, p, t]
    simp only [Entry.run, Pi.add_apply, Pi.single_eq_of_ne (show Output.noise τ ≠ .wideMask from nofun), add_zero]
    cases a.transcript.afterCommit.task <;> simp [fill]
theorem held_path (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Held z) : Held z' := by
  induction h with
  | nil => exact i
  | cons x z r y xs z' hx _ ih => exact ih (held_step hG i hx)
theorem held (hG : G.Ok) {z : Play G} (h : Reached g z) : Held z :=
  h.elim fun _ p => held_path hG p ⟨(kept_holds G g hG).1.sane, nofun, fun _ => nofun, [], .nil, nofun⟩
theorem Held.points {z : Play G} (i : Held z) {a b : OnlineRun G} (ha : a ∈ z.2.1.runs) (hb : b ∈ z.2.1.runs) (p : a.party = b.party)
    (n : a.own.1 = b.own.1) (τ : ℕ) : a.own.2 (.noise τ) = b.own.2 (.noise τ) := by
  obtain ⟨ds, -, td⟩ := i.tied
  obtain ⟨D, y, h1, h2, h3⟩ := td a ha; obtain ⟨D', y', h1', h2', h3'⟩ := td b hb
  rw [n] at h1 h2
  cases h1.symm.trans h1'; cases h2.symm.trans h2'
  rw [h3, h3', p]
/-- A calm run stays calm. With no new phase, a run at rest stays as it is, and new runs are calm. -/
theorem frame (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Held z) :
    Turns (fun a => (∀ x ∈ xs, NoWave x) → Calm a) (∀ x ∈ xs, NoWave x) z.2.1 z'.2.1 := by
  induction h with
  | nil => exact .refl ..
  | cons x z r y xs z' hx _ ih =>
    have one : Turns (fun a => NoWave x → Calm a) (NoWave x) z.2.1 y.2.1 := by
      obtain ⟨w, s, b⟩ := z
      rcases step_cases hG i.sane hx with ⟨w', rfl, -⟩ | ⟨u, rfl, q, hq, rfl⟩ | ⟨w', a, κ, I, P, q, hq, rfl⟩
      · exact .refl ..
      · have m := moves_answer u q hq
        exact ⟨fun i a h => let ⟨a', h, p, o, k, r, e⟩ := m.old i a h; ⟨a', h, p, o, k, r, fun n => e fun c ts m e => n c ts m (e ▸ rfl)⟩,
          fun i a l h => let ⟨r, ⟨c, ts, m, e⟩, _⟩ := m.fresh i a l h; ⟨r, fun n => (n c ts m (e ▸ rfl)).elim⟩⟩
      · have m := moves_enter _ q hq
        exact ⟨fun i a h => let ⟨a', h, p, o, k, r, e⟩ := m.old i a h; ⟨a', h, p, o, k, r, fun _ => e trivial⟩,
          fun i a l h => let ⟨r, k, _⟩ := m.fresh i a l h; ⟨r, fun _ => k⟩⟩
    have two := ih (held_step hG i hx)
    refine ⟨fun n a h => ?_, fun n a l h => ?_⟩
    · obtain ⟨a₁, h₁, p, o, k, r, e⟩ := one.old n a h
      obtain ⟨a₂, h₂, p', o', k', r', e'⟩ := two.old n a₁ h₁
      refine ⟨a₂, h₂, p'.trans p, o'.trans o, k' ∘ k, r' ∘ r, fun q v => ?_⟩
      obtain rfl := e (q x List.mem_cons_self) v
      exact e' (fun x' m => q x' (List.mem_cons_of_mem _ m)) v
    · by_cases l' : n < y.2.1.runs.length
      · obtain ⟨r, k⟩ := one.fresh n _ l (List.getElem?_eq_getElem l')
        obtain ⟨a₂, h₂, -, -, k', r', -⟩ := two.old n _ (List.getElem?_eq_getElem l')
        cases h.symm.trans h₂
        exact ⟨r' r, fun q => k' (k (q x List.mem_cons_self))⟩
      · exact let ⟨r, k⟩ := two.fresh n a (by omega) h; ⟨r, fun q => k fun x' m => q x' (List.mem_cons_of_mem _ m)⟩
end MoulinMajority.Witness.More
