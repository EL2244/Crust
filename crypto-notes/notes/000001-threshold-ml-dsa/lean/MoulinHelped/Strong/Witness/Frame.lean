import MoulinHelped.Strong.Proof.Link
import MoulinHelped.Witness.Correct.Fast
/-! # What each move leaves of the runs, on any path of the game -/
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinHelped.Witness.More
open MoulinMajority (Vals)
open Classical Finset Function MoulinHelped Shared.Games
variable {G : Setup} {g : Oracles} {s s' : State G} {a : OnlineRun G} {c : ℕ} {w : World G} {b : Bool}

/-- The step names no challenge and no test value. -/
def Off (x : Step) : Prop := (∀ cs, x ≠ .testValue cs) ∧ ∀ tv, x ≠ .release tv
theorem off : Off .other := ⟨nofun, nofun⟩
abbrev Plainly {β : Type} (p : PostCommit G β) : Prop := EveryL (Off ·.step) (fun _ => True) p
def Calm (a : OnlineRun G) : Prop := (∀ e ∈ a.log, Off e.1.step) ∧ ∀ k ∈ a.wait, ∀ r l, Plainly (k r l)
def Rests (a : OnlineRun G) : Prop := a.result ≠ none → a.wait = none
/-- Two runs of one party in one session, with the same noise points. -/
def Twins (a a' : OnlineRun G) : Prop := a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ ∀ τ, a'.own.2 (.noise τ) = a.own.2 (.noise τ)
theorem Twins.refl (a : OnlineRun G) : Twins a a := ⟨rfl, rfl, fun _ => rfl⟩
def Free (s : State G) (i : ℕ) : Prop := ∀ k, (i, k) ∉ s.fast.waits
theorem plainly_listing (i s e x) : Plainly (listing i s e x : PostCommit G _) := EveryL.map _ (EveryL.flight off)
theorem plainly_batched (t i n x more) : Plainly (openBatched (G := G) t i n x more) := by
  unfold openBatched
  exact EveryL.bind (EveryL.flight off) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => EveryL.bind (plainly_listing ..) fun _ =>
    EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
theorem plainly_storing (s key share) : Plainly (storing (G := G) s key share) := by
  unfold storing
  exact EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (EveryL.flight off) fun _ => EveryL.ask trivial
theorem plainly_tags (t i of n x s more) : Plainly (tagTest (G := G) t i of n x s more) := by
  have l (k : ℕ) (y : OutputShares → Vals) : Plainly (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    EveryL.bind (EveryL.map _ (EveryL.flight ⟨nofun, nofun⟩)) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
  exact EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.require _
theorem plainly_flow (e : Entry G) : Plainly e.flow := by
  unfold Entry.flow; split <;> refine EveryL.map _ ?_
  · unfold keygenFinish openChecked
    exact EveryL.bind (EveryL.flight off) fun _ => EveryL.bind (EveryL.bind (plainly_listing ..) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial)
      fun _ => EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (EveryL.ask trivial) fun _ => EveryL.bind (plainly_batched ..) fun _ =>
        EveryL.bind (EveryL.require _) fun _ => EveryL.bind (EveryL.require _) fun _ => EveryL.bind (plainly_tags ..) fun _ => plainly_storing ..
  · unfold openMaskedKey
    exact EveryL.bind (plainly_batched ..) fun _ => EveryL.bind (EveryL.ask trivial) fun _ => trivial
  · unfold resharing
    exact EveryL.bind (EveryL.flight off) fun _ => EveryL.bind (EveryL.require _) fun _ => EveryL.bind (plainly_tags ..) fun _ => plainly_storing ..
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
theorem ends_at (h : s.runs[c]? = some a) (hw : a.wait = none) (P) : ∃ a', (s.ends g c a P).2.runs[c]? = some a' ∧ Twins a a' ∧
    ((∀ e ∈ a.log, Off e.1.step) → Plainly P → Calm a') ∧ (a.result = none → Rests a') := by
  have r := called_runs g s a P
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have p := plainly_head (g := g) (P := P)
  unfold State.ends; dsimp only; split
  · rename_i f k e
    rw [e] at p
    exact ⟨_, List.getElem?_set_self (r ▸ lt), .refl _, fun l q => ⟨List.forall_mem_cons.2 ⟨(p q).1, l⟩, by rintro _ ⟨⟩; exact (p q).2⟩,
      fun n m => (m n).elim⟩
  · rename_i b e
    refine ⟨a.ready b, ?_, ⟨rfl, rfl, fun τ => by cases b; exacts [rfl, update_of_ne (show Output.noise τ ≠ .part from nofun) ..]⟩, fun l _ => ⟨l, fun k hk => by cases hw.symm.trans hk⟩, fun _ _ => hw⟩
    dsimp only; rw [List.getElem?_modify_eq, r, h]; rfl
  · exact ⟨a, r ▸ h, .refl _, fun l _ => ⟨l, by simp [hw]⟩, fun _ _ => hw⟩
theorem ends_waits (P) : (s.ends g c a P).2.fast.waits = s.fast.waits := by
  rw [← congrArg (·.waits) (foldl_did_side (g := g) (a := a) (P.asks g) s)]; unfold State.ends; dsimp only; split <;> rfl
theorem ends_sessions (P) (h : (s.ends g c a P).2.sessions = []) : s.sessions = [] := by
  refine List.eq_nil_of_subset_nil (h ▸ ?_)
  have := (grows_called (g := g) (s := s) (a := a) P).3
  unfold State.ends; dsimp only; split <;> exact this

/-- What a move leaves of the run at place i. -/
def Keeps (s s' : State G) (i : ℕ) (a a' : OnlineRun G) : Prop := Twins a a' ∧ (Rests a → Rests a') ∧
  (Free s i → Free s' i ∧ (Calm a → Calm a') ∧ (a.wait = none → a'.wait = none ∧ a'.log = a.log))
structure Turns (new : OnlineRun G → Prop) (s s' : State G) : Prop where
  old : ∀ (i : ℕ) a, s.runs[i]? = some a → ∃ a', s'.runs[i]? = some a' ∧ Keeps s s' i a a'
  fresh : ∀ i a', s.runs.length ≤ i → s'.runs[i]? = some a' → Rests a' ∧ new a'
theorem Keeps.same {i} (h : Free s i → Free s' i) : Keeps s s' i a a := ⟨.refl a, id, fun f => ⟨h f, id, fun e => ⟨e, rfl⟩⟩⟩
theorem Turns.refl (new) (s : State G) : Turns new s s :=
  ⟨fun _ a h => ⟨a, h, .same id⟩, fun _ _ l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)⟩
theorem Turns.all {new} (m : Turns new s s') {E E' : OnlineRun G → Prop} (h : ∀ a ∈ s.runs, E a)
    (old : ∀ i a a', Keeps s s' i a a' → E a → E' a') (fresh : ∀ a', Rests a' → new a' → E' a') : ∀ a ∈ s'.runs, E' a := fun a' ha => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  by_cases l : i < s.runs.length
  · obtain ⟨x, hx, k⟩ := m.old i _ (List.getElem?_eq_getElem l)
    cases hi.symm.trans hx
    exact old _ _ _ k (h _ (List.getElem_mem l))
  · exact let ⟨r, n⟩ := m.fresh i a' (by omega) hi; fresh a' r n
theorem moves_added {new} {x : OnlineRun G} {s₁ s₂ : State G} (len : s₁.runs.length = s.runs.length + 1) (len' : s₂.runs.length = s₁.runs.length)
    (old : ∀ (i : ℕ) a, s.runs[i]? = some a → ∃ a', s₁.runs[i]? = some a' ∧ Keeps s s₂ i a a')
    (ne : ∀ i ≠ s.runs.length, s₂.runs[i]? = s₁.runs[i]?) (hx : s₂.runs[s.runs.length]? = some x) (n : Rests x ∧ new x) : Turns new s s₂ := by
  refine ⟨fun i a h => ?_, fun i a' l h => ?_⟩
  · rw [ne i (List.getElem?_eq_some_iff.1 h).1.ne]; exact old i a h
  · have := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : i = s.runs.length := by omega
    cases h.symm.trans hx; exact n
theorem moves_enter (e : Entry G) : ∀ q ∈ (fixed g (State.enter realHooks e s)).support,
    (q.2.fast.waits = s.fast.waits ∧ (q.2.sessions = [] → s.sessions = [])) ∧ Turns (fun a => Calm a ∧ ∃ u, Twins (e.run s u) a) s q.2 := by
  intro q hq
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hq
  obtain ⟨u, -, hq⟩ := hq
  rw [show (realHooks : Hooks G _) = plainHooks (fun _ => drawWideMask) State.padded from rfl, fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hq
  subst hq
  obtain ⟨x, hx, t, k, r⟩ := ends_at (g := g) (add_get (s := s) (e.run s u)) rfl e.flow
  exact ⟨⟨ends_waits _, ends_sessions (s := s.add _) _⟩, moves_added (s₁ := s.add (e.run s u)) (by simp [State.add]) (ends_length _) (fun i a h =>
    ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h, .same fun f k => by rw [ends_waits]; exact f k⟩)
    (fun _ h => ends_ne h _) hx ⟨r rfl, k nofun (plainly_flow e), u, t⟩⟩
theorem briefly_keeps {P : PostCommit G Unit} {y} (ha : s.runs[c]? = some a) (h : s.Briefly g c a P y) : s.sessions ⊆ y.2.sessions ∧ y.2.runs.length = s.runs.length ∧
    (∀ i ≠ c, y.2.runs[i]? = s.runs[i]? ∧ (Free s i → Free y.2 i)) ∧ ∃ x, y.2.runs[c]? = some x ∧ Twins a x ∧ x.wait = a.wait ∧ x.result = a.result := by
  have r := called_runs g s a P
  have sd := congrArg (·.waits) (foldl_did_side (g := g) (a := a) (P.asks g) s)
  unfold State.Briefly at h; split at h
  · obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    refine ⟨(grows_called (g := g) (s := s) (a := a) P).3, List.length_set.trans (congrArg _ r), fun i n => ⟨(List.getElem?_set_ne n.symm).trans (by rw [← r]), fun f k m => ?_⟩, _,
      List.getElem?_set_self (r ▸ (List.getElem?_eq_some_iff.1 ha).1), .refl a, rfl, rfl⟩
    exact (List.mem_cons.1 m).elim (fun e => n (congrArg Prod.fst e)) fun m => f k (sd ▸ m)
  · subst h; exact ⟨(grows_called (g := g) (s := s) (a := a) P).3, congrArg _ r, fun i _ => ⟨by rw [← r], fun f k m => f k (sd ▸ m)⟩, a, r ▸ ha, .refl a, rfl, rfl⟩
theorem moves_answer (x : OnlineMove G) : ∀ q ∈ (fixed g (State.answer realHooks x s)).support,
    (q.2.sessions = [] → s.sessions = [] ∧ (s.fast.waits = [] → q.2.fast.waits = [])) ∧ Turns (fun a => q.2.sessions ≠ [] ∧ ∃ b ∈ s.runs, Twins b a) s q.2 := by
  intro q hq
  have same {β : Type} {y : β} {q : β × State G} {new} (h : q ∈ (fixed g (pure (y, s) : Box.X _)).support) :
      (q.2.sessions = [] → s.sessions = [] ∧ (s.fast.waits = [] → q.2.fast.waits = [])) ∧ Turns new s q.2 := (PMF.mem_support_pure_iff ..).1 h ▸ ⟨fun e => ⟨e, id⟩, .refl ..⟩
  have opens {c : ℕ} {a : OnlineRun G} {pool ts x} {s₂ : State G} (ha : s.runs[c]? = some a) (hp : a.result = some (some pool))
      (fr : ∀ i ≠ s.runs.length, Free s i → Free s₂ i) (i b) (h : s.runs[i]? = some b) :
      ∃ a', (s.runs.set c (a.left pool ts) ++ [x])[i]? = some a' ∧ Keeps s s₂ i b a' := by
    have lt := (List.getElem?_eq_some_iff.1 h).1
    rw [List.getElem?_append_left (by simpa using lt)]
    by_cases e : c = i
    · subst e; cases ha.symm.trans h
      exact ⟨_, List.getElem?_set_self lt, .refl a, fun r _ => r (by rw [hp]; nofun), fun f => ⟨fr _ lt.ne f, id, fun e => ⟨e, rfl⟩⟩⟩
    · exact ⟨b, (List.getElem?_set_ne e).trans h, .same (fr i lt.ne)⟩
  have none' {new : OnlineRun G → Prop} {s₁ : State G} (len : s₁.runs.length = s.runs.length) : ∀ i a', s.runs.length ≤ i → s₁.runs[i]? = some a' → Rests a' ∧ new a' :=
    fun i _ l h => absurd (List.getElem?_eq_some_iff.1 h).1 (by omega)
  rw [show (realHooks : Hooks G _) = plainHooks (fun _ => drawWideMask) State.padded from rfl] at hq
  cases x with
  | ora z => exact same hq
  | look => exact same hq
  | peek c r => rw [fixed_peek] at hq; exact same hq
  | sign c ts msg =>
    rw [answer_wave] at hq; split at hq
    · exact same hq
    rename_i a ha; split at hq
    swap; · exact same hq
    rename_i pool hp; split_ifs at hq
    swap; · exact same hq
    rw [fixed_settle g _ _ _ (waved_get ..), PMF.mem_support_pure_iff] at hq
    have ne : q.2.sessions ≠ [] := by rw [hq]; exact List.cons_ne_nil _ _
    obtain ⟨x, hx, t, -, r⟩ := ends_at (g := g) (waved_get (s := s) c a pool ts msg) rfl ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
    subst hq
    exact ⟨fun e => (ne e).elim, moves_added (s₁ := s.waved c a pool ts msg) (by simp [State.waved]) (ends_length _)
      (opens ha hp fun i _ f k => by rw [ends_waits]; exact f k) (fun _ h => ends_ne h _) hx ⟨r rfl, ne, a, List.mem_of_getElem? ha, t⟩⟩
  | fastSign c ts msg x =>
    rw [answer_brief] at hq; split at hq
    · exact same hq
    rename_i a ha; split at hq
    swap; · exact same hq
    rename_i pool hp; split_ifs at hq
    swap; · exact same hq
    have br := briefly_of g _ (fits_padded g) (briefed_get ..) x _ q hq
    have ne : q.2.sessions ≠ [] := by
      rw [short_eq] at br
      obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := br
      exact List.cons_ne_nil _ _
    obtain ⟨-, len, other, y, hy, t, e1, e2⟩ := briefly_keeps (briefed_get ..) br
    exact ⟨fun e => (ne e).elim, moves_added (s₁ := s.briefed c a pool ts msg) (by simp [State.briefed]) len
      (opens ha hp fun i n => (other i n).2) (fun i n => (other i n).1) hy ⟨fun _ => e1, ne, a, List.mem_of_getElem? ha, t⟩⟩
  | fastNext c r x =>
    rw [answer_onward] at hq; split at hq
    swap; · exact same hq
    rename_i a k ha hw
    obtain ⟨ss, len, other, y, hy, t, e1, e2⟩ := briefly_keeps (onward_get ha r) (briefly_of g _ (fits_padded g) (onward_get ha r) x _ q hq)
    refine ⟨fun e => ⟨List.eq_nil_of_subset_nil (e ▸ ss), fun e => by rw [e] at hw; cases hw⟩, fun i b h => ?_, none' (len.trans List.length_set)⟩
    by_cases e : i = c
    · subst e; cases ha.symm.trans h
      exact ⟨y, hy, t, fun r n => e1.trans (r (e2 ▸ n)), fun f => (f k (pair_of_lookup hw)).elim⟩
    · exact ⟨b, (other i e).1.trans ((List.getElem?_set_ne (Ne.symm e)).trans h), .same fun f => (other i e).2 fun k m => f k (List.mem_of_mem_filter m)⟩
  | next c y p =>
    rw [answer_next] at hq; split at hq
    · exact same hq
    rename_i a ha
    split at hq
    · exact same hq
    · rename_i x ht
      obtain ⟨k, hk, -⟩ := take_wait ht
      cases (PMF.mem_support_pure_iff ..).1 hq
      refine ⟨fun e => ⟨e, id⟩, fun i b h => ?_, none' List.length_set⟩
      by_cases e : c = i
      · subst e; cases ha.symm.trans h
        exact ⟨_, put_get ha _, .refl a, fun _ _ => rfl, fun f => ⟨f, fun n => ⟨n.1, nofun⟩, fun n => by rw [n] at hk; cases hk⟩⟩
      · exact ⟨b, (List.getElem?_set_ne e).trans h, .same id⟩
    · rename_i P ht
      obtain ⟨k, hk, hP⟩ := take_wait ht
      obtain ⟨l, rfl⟩ := hP P rfl
      rw [fixed_settle g _ _ _ (put_get ha _), PMF.mem_support_pure_iff] at hq
      subst hq
      have fr {i} (f : Free s i) : Free ((s.put c (a.took y)).ends g c (a.took y) (k y l)).2 i := fun k => by rw [ends_waits]; exact f k
      refine ⟨fun e => ⟨ends_sessions (s := s.put c _) _ e, fun e => (ends_waits _).trans e⟩, fun i b h => ?_, none' ((ends_length _).trans List.length_set)⟩
      by_cases e : c = i
      · subst e; cases ha.symm.trans h
        obtain ⟨a', h', t, q, r⟩ := ends_at (g := g) (put_get ha (a.took y)) rfl (k y l)
        exact ⟨a', h', t, fun n => r (by_contra fun m => by rw [n m] at hk; cases hk),
          fun f => ⟨fr f, fun n => q n.1 (n.2 k hk y l), fun n => by rw [n] at hk; cases hk⟩⟩
      · exact ⟨b, (ends_ne (Ne.symm e) _).trans ((List.getElem?_set_ne e).trans h), .same fr⟩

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
theorem Tied.twin {ds} {a' : OnlineRun G} (h : Tied w ds a) (t : Twins a a') : Tied w ds a' := by
  unfold Tied; simp only [t.1, t.2.1, t.2.2]; exact h
structure Held (z : Play G) : Prop where
  sane : z.1.Sane Task.plan
  rests : ∀ a ∈ z.2.1.runs, Rests a
  calm : z.2.1.sessions = [] → z.2.1.fast.waits = [] ∧ ∀ a ∈ z.2.1.runs, Calm a
  tied : ∃ ds, z.1.Owes ds ∧ ∀ a ∈ z.2.1.runs, Tied z.1 ds a
theorem owes_goes {tk w' ds} (h : w.Owes ds) (m : w.Goes tk w') : w'.Owes ds := by
  unfold World.Owes; rw [m.passed]; exact List.Forall₂.imp (fun D y h => ⟨h.1, m.pays D h.2⟩) h
theorem held_step (hG : G.Ok) {x : Move G} {z r y} (i : Held z) (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : Held y := by
  obtain ⟨w, s, b⟩ := z
  obtain ⟨ds, ow, td⟩ := i.tied
  rcases step_cases hG i.sane h with ⟨w', rfl, sane, m⟩ | ⟨u, rfl, q, hq, rfl⟩ | ⟨w', a, κ, I, P, q, hq, rfl⟩
  · exact ⟨sane, i.rests, i.calm, ds, owes_goes ow m, fun a ha => by unfold Tied; rw [m.passed]; exact td a ha⟩
  · obtain ⟨wt, m⟩ := moves_answer u q hq
    refine ⟨i.sane, m.all i.rests (fun _ _ _ k => k.2.1) fun _ r _ => r, fun e => ?_,
      ds, ow, m.all td (fun _ _ _ k t => t.twin k.1) fun _ _ ⟨_, b, hb, t⟩ => (td b hb).twin t⟩
    obtain ⟨w0, cm⟩ := i.calm (wt e).1
    exact ⟨(wt e).2 w0, m.all cm (fun _ _ _ k => (k.2.2 fun _ => by rw [w0]; nofun).2.1) fun _ _ n => (n.1 e).elim⟩
  · obtain ⟨wt, m⟩ := moves_enter _ q hq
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
    refine ⟨sane, m.all i.rests (fun _ _ _ k => k.2.1) fun _ r _ => r, fun e => ?_,
      ds₂, ow₂, m.all td₂ (fun _ _ _ k t => t.twin k.1) fun a' _ ⟨_, u, t⟩ => Tied.twin ?_ t⟩
    · obtain ⟨w0, cm⟩ := i.calm (wt.2 e)
      exact ⟨wt.1.trans w0, m.all cm (fun _ _ _ k => (k.2.2 fun _ => by rw [w0]; nofun).2.1) fun _ _ n => n.1⟩
    obtain ⟨no, D, v, hD, hc, en, -, up, -⟩ := enters_holds G w₂ ds₂ a κ I hG sane ow₂ run P.run.2.1 P.run.2.2
    rw [en]
    refine ⟨D, (I, v), hD, hc, fun τ => ?_⟩
    have t : D.base.afterCommit.task = a.transcript.afterCommit.task := by rw [Transcript.after_t, Transcript.after_t, ← up]; rfl
    rw [t]
    simp only [Entry.run, Pi.add_apply, Pi.single_eq_of_ne (show Output.noise τ ≠ .wideMask from nofun), add_zero]
    cases a.transcript.afterCommit.task <;> simp [fill]
theorem held_path (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Held z) : Held z' := by
  induction h with
  | nil => exact i
  | cons x z r y xs z' hx _ ih => exact ih (held_step hG i hx)
theorem held (hG : G.Ok) {z : Play G} (h : Reached g z) : Held z :=
  h.elim fun _ p => held_path hG p ⟨(kept_holds G g hG).1.sane, nofun, fun _ => ⟨rfl, nofun⟩, [], .nil, nofun⟩
theorem Held.points {z : Play G} (i : Held z) {a b : OnlineRun G} (ha : a ∈ z.2.1.runs) (hb : b ∈ z.2.1.runs) (p : a.party = b.party)
    (n : a.own.1 = b.own.1) (τ : ℕ) : a.own.2 (.noise τ) = b.own.2 (.noise τ) := by
  obtain ⟨ds, -, td⟩ := i.tied
  obtain ⟨D, y, h1, h2, h3⟩ := td a ha; obtain ⟨D', y', h1', h2', h3'⟩ := td b hb
  rw [n] at h1 h2
  cases h1.symm.trans h1'; cases h2.symm.trans h2'
  rw [h3, h3', p]
/-- A run at rest, with no short phase of its own, keeps its log. -/
theorem still (hG : G.Ok) {z z' : Play G} {xs} (h : Path Task.plan g z xs z') (i : Held z) {n a} (ha : z.2.1.runs[n]? = some a) (f : Free z.2.1 n)
    (e : a.wait = none) : ∃ a', z'.2.1.runs[n]? = some a' ∧ a'.log = a.log := by
  induction h generalizing a with
  | nil => exact ⟨a, ha, rfl⟩
  | cons x z r y xs z' hx _ ih =>
    obtain ⟨a₁, h₁, k⟩ : ∃ a₁, y.2.1.runs[n]? = some a₁ ∧ Keeps z.2.1 y.2.1 n a a₁ := by
      obtain ⟨w, s, b⟩ := z
      rcases step_cases hG i.sane hx with ⟨w', rfl, -⟩ | ⟨u, rfl, q, hq, rfl⟩ | ⟨w', a, κ, I, P, q, hq, rfl⟩
      exacts [⟨_, ha, .same id⟩, (moves_answer u q hq).2.old n _ ha, (moves_enter _ q hq).2.old n _ ha]
    obtain ⟨f₁, -, k⟩ := k.2.2 f
    obtain ⟨a₂, h₂, l⟩ := ih (held_step hG i hx) h₁ f₁ (k e).1
    exact ⟨a₂, h₂, l.trans (k e).2⟩
end MoulinHelped.Witness.More
