import MoulinMajority.Sealed.Adaptive.Proof.Inner.ApprovalsCoreFlow
/-! # Moves after the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} [Bad] (o : Oracles)
/-- The steps that wait open no session, a ready batch has the key of its task, and the run of a fallen party has ended. -/
structure RunOk (a : OnlineRun G) : Prop where
  wait : ∀ k ∈ a.wait, ∀ r l, Calm (Fin' a.transcript.task) (k r l)
  kept : ∀ pool, a.result = some (some pool) → ∃ S K, a.transcript.task = .batch S pool.key K
  ended : a.party ∈ G.corrupt → a.wait = none ∧ a.result = none
def view (s : State G) : List (Party G × Transcript G) := s.runs.map fun a => (a.party, a.transcript)
structure Settled (s : State G) (a : Party G × Transcript G) (s' : State G) : Prop where
  (runs : ∀ a ∈ s'.runs, RunOk a) (view : view s' = view s) (waves : s'.sessions = s.sessions)
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a
theorem at_serve (s : State G) (a : OnlineRun G) (x : Ask) (u : ∀ key A m, x ≠ .spend key A m) :
    At o (fun r => r.2.runs = s.runs ∧ r.2.sessions = s.sessions ∧ r.2.tags = s.tags) (s.serve a x) := by
  cases x with
  | spend key A m => exact (u _ _ _ rfl).elim
  | store key share => exact at_pure ⟨rfl, rfl, rfl⟩
  | report key => exact at_pure ⟨rfl, rfl, rfl⟩
  | _ => exact at_map (at_any fun _ => ⟨rfl, rfl, rfl⟩)
theorem view_set {s : State G} {c : ℕ} {a a' : OnlineRun G} (h : s.runs[c]? = some a) (e : (a'.party, a'.transcript) = (a.party, a.transcript)) :
    (s.runs.set c a').map (fun a => (a.party, a.transcript)) = view s := by
  rw [List.map_set, e]
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have := List.set_getElem_self (as := s.runs.map fun a => (a.party, a.transcript)) (i := c) (by simpa using l)
  simpa [view] using this
theorem at_settle {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a)
    (ok : ∀ a ∈ s.runs, RunOk a) (st : a.party ∉ G.corrupt) (g : Calm (Fin' a.transcript.task) p) :
    At o (fun r => Settled s (a.party, a.transcript) r.2) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done x =>
    refine at_pure ⟨fun a' m => ?_, ?_, rfl, fun _ m => .inl m⟩
    · rw [List.modify_eq_set_getElem? , h] at m
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      exacts [ok _ m, ⟨(ok a (List.mem_of_getElem? h)).wait, fun pool u => g pool (by cases x <;> simp_all), fun u => (st u).elim⟩]
    · show (s.runs.modify c _).map _ = _
      rw [List.modify_eq_set_getElem?, h]; exact view_set h rfl
  | fail => exact at_pure ⟨ok, rfl, rfl, fun _ m => .inl m⟩
  | send m k ih =>
    have e : State.settle realHooks c (.send m k) s = pure (.sent (m.body a.own.2), { s with
        runs := s.runs.set c (a.send m (m.body a.own.2) k s.tags).1, tags := (a.send m (m.body a.own.2) k s.tags).2 }) := by
      simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD]
    rw [e]
    refine at_pure ⟨fun a' u => ?_, view_set h rfl, rfl, fun τ u => ?_⟩
    · rcases List.mem_or_eq_of_mem_set u with u | rfl
      · exact ok _ u
      · exact ⟨fun k' u => (by cases u; exact g), (ok a (List.mem_of_getElem? h)).kept, fun u => (st u).elim⟩
    · simp only [Run.send] at u; split_ifs at u
      · rcases List.mem_cons.1 u with rfl | u
        exacts [.inr rfl, .inl u]
      · exact .inl u
  | ask x k ih =>
    have e : State.settle realHooks c (.ask x k) s = s.serve a x >>= fun r => State.settle realHooks c (k r.1) r.2 := by
      simp only [State.settle, h, Option.elim, realHooks, id]
    rw [e]
    refine at_bind (at_serve o s a x g.1) fun r ⟨e₁, e₂, e₃⟩ => (ih r.1 (e₁ ▸ h) (e₁ ▸ ok) (g.2 r.1)).mono fun r' u => ?_
    exact ⟨u.runs, u.view.trans (by simp only [view, e₁]), u.waves.trans e₂, fun τ m => e₃ ▸ u.tags τ m⟩
theorem view_append {s : State G} (a : OnlineRun G) : (s.runs ++ [a]).map (fun a => (a.party, a.transcript)) = view s ++ [(a.party, a.transcript)] := by
  simp [view]
theorem ok_append {s : State G} {a : OnlineRun G} (ok : ∀ a ∈ s.runs, RunOk a) (w : a.wait = none) (k : a.result = none) :
    ∀ b ∈ s.runs ++ [a], RunOk b := fun b m => by
  rcases List.mem_append.1 m with m | m
  · exact ok b m
  · rw [List.mem_singleton.1 m]; exact ⟨fun _ u => (by rw [w] at u; cases u), fun _ u => (by rw [k] at u; cases u), fun _ => ⟨w, k⟩⟩
structure Entered (s : State G) (a : Party G × Transcript G) (s' : State G) : Prop where
  (runs : ∀ a ∈ s'.runs, RunOk a) (view : view s' = view s ++ [a])
  tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a
theorem at_new {p : PostCommit G (Option ReadyBatch)} {s : State G} {j d own} (ok : ∀ a ∈ s.runs, RunOk a) (st : j ∉ G.corrupt)
    (g : Calm (Fin' d.task) p) : At o (fun r => Entered s (j, d) r.2 ∧ r.2.sessions = s.sessions)
      (State.settle realHooks s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) :=
  (at_settle o (a := ⟨j, d, own, [], none, none⟩) (by simp) (ok_append ok rfl rfl) st g).mono fun _ u =>
    ⟨⟨u.runs, u.view.trans (view_append _), u.tags⟩, u.waves⟩
theorem at_enter (e : Entry G) {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (st : e.party ∉ G.corrupt) :
    At o (fun r => Entered s (e.party, e.transcript) r.2 ∧ r.2.sessions = s.sessions) (State.enter realHooks e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    exact at_bind (at_map (U := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Calm (Fin' (.keygen ρ : Task G)) r.2)
      (at_any fun _ => calm_keying)) fun r u => at_new o (d := ⟨_, past⟩) ok st u
  | batch S key K => exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ at_new o (d := ⟨_, past⟩) ok st calm_loading
  | reshare S key ρ => exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ at_new o (d := ⟨_, past⟩) ok st calm_handing
/-- A run that takes a reply waits, and goes on with the steps that wait or ends. -/
theorem take_some {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r p y} (h : a.take tags apart r p = some y) :
    ∃ k, a.wait = some k ∧ ((∃ x, y = .inl x) ∨ ∃ l, y = .inr (k r l)) := by
  rcases hk : a.wait with _ | k
  · simp [Run.take, hk] at h
  rcases hm : a.log.head? with _ | ⟨m, b⟩
  · simp [Run.take, hk, hm] at h
  refine ⟨k, rfl, ?_⟩
  simp only [Run.take, hk, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  subst h
  generalize (if m.spread then p.received false else r.list) = l
  split_ifs with c
  · exact .inl ⟨_, rfl⟩
  generalize Finset.min (α := Party G) _ = mn
  rcases mn with _ | j
  exacts [.inr ⟨l, rfl⟩, .inl ⟨_, rfl⟩]
theorem at_next {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (e r p) :
    At o (fun y => y.2 = s ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (view s)[e]? = some (j, d) ∧ j ∉ G.corrupt ∧ view y.2 = (view s).set e a ∧ (∀ a ∈ y.2.runs, RunOk a) ∧ y.2.sessions = s.sessions ∧
      ∀ τ ∈ y.2.tags, τ ∈ s.tags ∨ (τ.1, τ.2.1) = a) (State.answer realHooks (.next e r p) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inl rfl)
  rcases hy : a.take s.tags (fun _ => False) r p with _ | y
  · simp only [State.answer, ha, hy]; exact at_pure (.inl rfl)
  simp only [State.answer, ha, hy]
  obtain ⟨k, hk, u⟩ := take_some hy
  let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  have A := ok a (List.mem_of_getElem? ha)
  have st : a.party ∉ G.corrupt := fun c => by rw [(A.ended c).1] at hk; cases hk
  have ok' : ∀ b ∈ s.runs.set e a', RunOk b := fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e =>
    e ▸ ⟨nofun, A.kept, fun c => (st c).elim⟩
  have v : (view s)[e]? = some (a.party, a.transcript) := by simp [view, ha]
  have v' : (s.runs.set e a').map (fun a => (a.party, a.transcript)) = (view s).set e (a.party, a'.transcript) := List.map_set
  rcases u with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact at_pure (.inr ⟨a.party, a.transcript, v, st, v', ok', rfl, fun _ m => .inl m⟩)
  have lt : e < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  exact (at_settle o (a := a') (s := { s with runs := s.runs.set e a' }) (by simp [lt]) ok' st (A.wait k hk r l)).mono fun y u =>
    .inr ⟨a.party, a.transcript, v, st, u.view.trans v', u.runs, u.waves, u.tags⟩
theorem at_wave {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (e ts m) :
    At o (fun y => y.1.2 = [] ∧ y.2 = s ∨ ∃ j S key K past mu, let d : Transcript G := ⟨.batch S key K, { request := (ts, m) } :: past⟩
      (view s)[e]? = some (j, ⟨.batch S key K, past⟩) ∧ j ∉ G.corrupt ∧ ts ≠ [] ∧ Entered s (j, d) y.2 ∧
        y.2.sessions = (key.keyNo, d, m, mu) :: s.sessions ∧ y.1.2 = [(j, .batch S key K, ts.length)])
      (State.open realHooks e ts m s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.open, ha]; exact at_pure (.inl ⟨rfl, rfl⟩)
  rcases hp : a.result with _ | _ | pool
  · simp only [State.open, ha, hp]; exact at_pure (.inl ⟨rfl, rfl⟩)
  · simp only [State.open, ha, hp]; exact at_pure (.inl ⟨rfl, rfl⟩)
  simp only [State.open, ha, hp]
  split_ifs with c
  swap; · exact at_pure (.inl ⟨rfl, rfl⟩)
  have A := ok a (List.mem_of_getElem? ha)
  have st : a.party ∉ G.corrupt := fun c => by rw [(A.ended c).2] at hp; cases hp
  obtain ⟨S, K, ht⟩ := A.kept pool hp
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := ht
  obtain ⟨k, ek, g⟩ := calm_signing (i := j) (t := .batch S pool.key K) (pool := pool) (ts := ts) (m := m)
  dsimp only
  rw [ek]
  generalize ha' : (⟨j, ⟨.batch S pool.key K, past⟩, own, log, wait, some (some _)⟩ : OnlineRun G) = a'
  have ea : (a'.party, a'.transcript) = (j, ⟨.batch S pool.key K, past⟩) := by rw [← ha']
  have ok' : ∀ b ∈ s.runs.set e a', RunOk b := fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e =>
    e ▸ ha' ▸ ⟨A.wait, fun _ u => (by cases u; exact ⟨S, K, rfl⟩), fun c => (st c).elim⟩
  have len : (s.runs.set e a').length = s.runs.length := List.length_set
  let b : OnlineRun G := ⟨j, ⟨.batch S pool.key K, { request := (ts, m) } :: past⟩, own, [], none, none⟩
  have hb : (s.runs.set e a' ++ [b])[s.runs.length]? = some b := by rw [← len]; simp
  refine at_map ?_
  rw [State.settle]
  simp only [b] at hb
  simp only [hb, Option.elim, realHooks, id, State.serve]
  refine at_bind (at_map (U := fun r : Bytes × State G => r.2 = { s with
      runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, r.1) :: s.sessions }) (at_any fun _ => rfl)) fun r u => ?_
  obtain ⟨mu, s'⟩ := r
  dsimp only at u
  subst u
  refine (at_settle o (c := s.runs.length) (a := b) (s := { s with
      runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions }) hb
    (ok_append (s := { s with runs := s.runs.set e a' }) ok' rfl rfl) st (g mu)).mono fun y u =>
      .inr ⟨j, S, pool.key, K, past, mu, by simp [view, ha], st, c.1, ⟨u.runs, u.view.trans ?_, u.tags⟩, u.waves, rfl⟩
  show (s.runs.set e a' ++ [b]).map _ = _
  rw [List.map_append, view_set ha ea]; rfl
end MoulinMajority.Adaptive.Approvals.Core
