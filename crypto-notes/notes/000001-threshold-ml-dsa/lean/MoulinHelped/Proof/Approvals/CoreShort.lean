import MoulinHelped.Proof.Approvals.CoreLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (o : Oracles)

theorem quiet_bind {β γ : Type} {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Quiet p) (u : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  induction p with
  | done a => exact u a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem quiet_summed (l : List ℕ) (n : ℕ × ℕ) (x : OutputShares → ℕ → Vals) (step : Step) (own : ℕ → Prop) (holds : Vals → Prop) :
    Quiet (summed (G := G) l n x step own holds) := by
  intro _ _; trivial
theorem quiet_require (p : Prop) : Quiet (require p : PostCommit G Unit) := by unfold require; split_ifs <;> trivial
theorem quiet_picks {r A mu wt} : Quiet (ask (.offsets r A mu wt) : PostCommit G _) := ⟨trivial, fun _ => trivial⟩
theorem short_form (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    ∃ k, fastSigning t i p ts m = .ask (.spend p.key p.A m) k ∧ ∀ mu, (∃ f k', k mu = .send f k') ∧ Quiet (k mu) := by
  refine ⟨_, rfl, fun mu => ⟨⟨_, _, rfl⟩, ?_⟩⟩
  dsimp only [PartySteps.bind]
  refine quiet_bind (quiet_summed _ _ _ _ _ _) fun w => ?_
  refine quiet_bind quiet_picks fun pick => ?_
  refine quiet_bind (quiet_require _) fun _ => ?_
  refine quiet_bind (quiet_summed _ _ _ _ _ _) fun x => ?_
  refine quiet_bind (quiet_summed _ _ _ _ _ _) fun y => ?_
  exact quiet_bind (quiet_summed _ _ _ _ _ _) fun _ => trivial
theorem at_padded (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    At o (fun r => r.2.runs = s.runs ∧ r.2.sessions = s.sessions ∧ r.2.tags = s.tags ∧ r.2.stored = s.stored ∧ r.2.fast.waits = s.fast.waits ∧
      ∀ m ∈ r.2.fast.marks, m ∈ s.fast.marks ∨ m.1 = (a.party, a.transcript)) (State.padded a f x s) := by
  unfold State.padded
  split_ifs
  · refine at_bind (at_any fun _ => trivial) fun v _ => at_pure ⟨rfl, rfl, rfl, rfl, rfl, fun m hm => ?_⟩
    simp only [State.formed, List.mem_cons] at hm
    rcases hm with rfl | hm
    exacts [.inr rfl, .inl hm]
  · exact at_pure ⟨rfl, rfl, rfl, rfl, rfl, fun m hm => .inl hm⟩
structure Briefed (s : State G) (a : Party G × Transcript G) (s' : State G) : Prop where
  runs : ∀ b ∈ s'.runs, RunOk b
  view : view s' = view s
  waves : s'.sessions = s.sessions
  tags : s'.tags = s.tags
  keys : keys s' = keys s
  marks : ∀ x ∈ s'.fast.marks, x ∈ s.fast.marks ∨ x.1 = a
  waits : WaitsOk s'
theorem at_briefed {c : ℕ} {x : Vals} {p : PostCommit G Unit} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a)
    (ok : ∀ a ∈ s.runs, RunOk a) (w : a.wait = none) (hb : ∃ S key K, a.transcript.task = .batch S key K) (q : Quiet p)
    (wk : WaitsOk s) : At o (fun r => Briefed s (a.party, a.transcript) r.2) (State.fastSettle realHooks c x p s) := by
  induction p generalizing s with
  | done _ => exact at_pure ⟨ok, rfl, rfl, rfl, rfl, fun _ m => .inl m, wk⟩
  | fail => exact at_pure ⟨ok, rfl, rfl, rfl, rfl, fun _ m => .inl m, wk⟩
  | send f k ih =>
    simp only [State.fastSettle, h, Option.elim, realHooks]
    refine at_map (at_padded o a f x s |>.mono fun r u => ?_)
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := u
    refine ⟨fun b m => ?_, ?_, e₂, e₃, by simp only [keys, e₄], e₆, fun v m => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (e₁ ▸ m) with m | rfl
      · exact ok b m
      · exact ⟨fun k' u => by simp [w] at u, (ok a (List.mem_of_getElem? h)).kept⟩
    · show (r.2.runs.set c _).map _ = _; rw [e₁]; exact view_set h rfl
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨{ a with log := (f, { sum := r.1 }) :: a.log }, by rw [e₁, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1], w, hb, q⟩
      · have wk₂ : WaitsOk r.2 := fun v m => by rw [e₁]; exact wk v (by rw [← e₅]; exact m)
        exact waits_set (a := a) (a' := { a with log := (f, { sum := r.1 }) :: a.log }) wk₂ (by rw [e₁]; exact h) (fun w' => ⟨w', rfl⟩)
          (fun v m => m) v m
  | ask z k ih =>
    simp only [State.fastSettle, h, Option.elim, realHooks, id]
    refine at_bind (at_serve o s a z fun key A m u => by subst u; exact q.1) fun r ⟨e₁, e₂, e₃, e₄, e₅⟩ => ?_
    have k₄ : keys r.2 = keys s := by
      revert e₄; cases z <;> first | exact id | exact fun _ => (q.1 : False).elim
    have wk' : WaitsOk r.2 := fun v m => by rw [e₁]; exact wk v (by rw [← e₅]; exact m)
    refine (ih r.1 (e₁ ▸ h) (e₁ ▸ ok) (q.2 r.1) wk').mono fun r' u => ?_
    exact ⟨u.runs, u.view.trans (by simp only [view, e₁]), u.waves.trans e₂, u.tags.trans e₃, u.keys.trans k₄,
      fun x m => (u.marks x m).imp_left fun m => by rw [← e₅]; exact m, u.waits⟩
theorem lookup_mem {β : Type} : ∀ {l : List (ℕ × β)} {c : ℕ} {k : β}, l.lookup c = some k → (c, k) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: l, c, k, h => by
    by_cases e : c = a
    · subst e; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have ne : (c == a) = false := beq_false_of_ne e
      simp only [List.lookup, ne] at h; exact List.mem_cons_of_mem _ (lookup_mem h)
structure Opened (s : State G) (a : Party G × Transcript G) (s' : State G) : Prop where
  runs : ∀ b ∈ s'.runs, RunOk b
  view : view s' = view s ++ [a]
  keys : keys s' = keys s
  tags : s'.tags = s.tags
  marks : ∀ x ∈ s'.fast.marks, x ∈ s.fast.marks ∨ x.1 = a
  waits : WaitsOk s'
theorem at_brief {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (wk : WaitsOk s) (e ts m x) :
    At o (fun y => ¬ Flew y.1 ∧ y.2 = s ∨ Flew y.1 ∧ ∃ j S key K past mu,
      let d : Transcript G := ⟨.batch S key K, { request := (ts, m), fast := true } :: past⟩
      (view s)[e]? = some (j, ⟨.batch S key K, past⟩) ∧ ts ≠ [] ∧ Opened s (j, d) y.2 ∧ y.2.sessions = (key.keyNo, d, m, mu) :: s.sessions)
      (State.answer realHooks (.fastSign e ts m x) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  rcases hp : a.result with _ | _ | pool
  · simp only [State.answer, ha, hp]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  · simp only [State.answer, ha, hp]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  simp only [State.answer, ha, hp]
  generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  swap; · exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  have A := ok a (List.mem_of_getElem? ha)
  obtain ⟨S, K, ht⟩ := A.kept pool hp
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := ht
  obtain ⟨k, ek, g⟩ := short_form (Task.batch S pool.key K) j pool ts m
  dsimp only
  rw [ek]
  generalize ha' : (⟨j, ⟨.batch S pool.key K, past⟩, own, log, wait, some (some _)⟩ : OnlineRun G) = a'
  have ea : (a'.party, a'.transcript) = (j, ⟨.batch S pool.key K, past⟩) := by rw [← ha']
  have ok' : ∀ b ∈ s.runs.set e a', RunOk b := fun b m => (List.mem_or_eq_of_mem_set m).elim (ok b) fun e =>
    e ▸ ha' ▸ ⟨A.wait, fun _ u => by cases u; exact ⟨S, K, rfl⟩⟩
  have len : (s.runs.set e a').length = s.runs.length := List.length_set
  let b : OnlineRun G := ⟨j, ⟨.batch S pool.key K, { request := (ts, m), fast := true } :: past⟩, own, [], none, none⟩
  have hb : (s.runs.set e a' ++ [b])[s.runs.length]? = some b := by rw [← len]; simp
  rw [State.fastSettle]
  simp only [b] at hb
  simp only [hb, Option.elim, realHooks, id, State.serve]
  refine at_bind (at_map (U := fun r : Bytes × State G => r.2 = { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, r.1) :: s.sessions }) (at_any fun _ => rfl)) fun r u => ?_
  obtain ⟨mu, s'⟩ := r
  dsimp only at u
  subst u
  obtain ⟨⟨f, k', ef⟩, q⟩ := g mu
  have fl : At o (fun r => Flew r.1) (State.fastSettle realHooks s.runs.length x (k mu) { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions }) := by
    rw [ef, State.fastSettle]; simp only [b, hb, Option.elim, realHooks]; exact at_map (at_any fun _ => ⟨_, rfl⟩)
  have wk' : WaitsOk { s with attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions } := by
    intro v mv
    obtain ⟨b', hb', bw, bt, bq⟩ := waits_set (a' := a') wk ha (fun w' => ⟨by rw [← ha']; exact w', by rw [← ha']⟩) (fun v m => m) v mv
    have lt : v.1 < (s.runs.set e a').length := (List.getElem?_eq_some_iff.1 hb').1
    exact ⟨b', by show (s.runs.set e a' ++ [b])[v.1]? = _; rw [List.getElem?_append_left lt, hb'], bw, bt, bq⟩
  have st := at_briefed o (c := s.runs.length) (a := b) (x := x) (s := { s with
      attemptsSpent := met, runs := s.runs.set e a' ++ [b], sessions := (pool.key.keyNo, b.transcript, m, mu) :: s.sessions }) hb
    (ok_append (s := { s with runs := s.runs.set e a' }) ok' rfl rfl) rfl ⟨S, pool.key, K, rfl⟩ q wk'
  intro y hy
  have u := st y hy
  refine .inr ⟨fl y hy, j, S, pool.key, K, past, mu, by simp [view, ha], c.1,
    ⟨u.runs, u.view.trans ?_, u.keys, u.tags, u.marks, u.waits⟩, u.waves⟩
  show (s.runs.set e a' ++ [b]).map _ = _
  rw [List.map_append, view_set ha ea]; rfl
theorem at_onward {s : State G} (ok : ∀ a ∈ s.runs, RunOk a) (wk : WaitsOk s) (e r x) :
    At o (fun y => ¬ Flew y.1 ∧ y.2 = s ∨ ∃ j d, let a := (j, (⟨d.task, r :: d.past⟩ : Transcript G))
      (view s)[e]? = some (j, d) ∧ (∃ S key K, d.task = .batch S key K) ∧ view y.2 = (view s).set e a ∧
        (∀ b ∈ y.2.runs, RunOk b) ∧ y.2.sessions = s.sessions ∧ y.2.tags = s.tags ∧ keys y.2 = keys s ∧
        (∀ x ∈ y.2.fast.marks, x ∈ s.fast.marks ∨ x.1 = a) ∧ WaitsOk y.2) (State.answer realHooks (.fastNext e r x) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  rcases hk : s.fast.waits.lookup e with _ | k
  · simp only [State.answer, ha, hk]; exact at_pure (.inl ⟨not_flew_quiet, rfl⟩)
  simp only [State.answer, ha, hk]
  obtain ⟨a₀, h₀, w, bt, q⟩ := wk (e, k) (lookup_mem hk)
  rw [ha] at h₀; cases h₀
  have l : e < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have ok' : ∀ b ∈ s.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, RunOk b := fun b m =>
    (List.mem_or_eq_of_mem_set m).elim (ok b) fun u => u ▸ ⟨fun k' u => by simp [w] at u, (ok a (List.mem_of_getElem? ha)).kept⟩
  have wk' : WaitsOk { s with runs := s.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ e) } :=
    waits_set (a' := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) wk ha (fun w' => ⟨w', rfl⟩) fun v m => (List.mem_filter.1 m).1
  refine (at_briefed o (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) (by simp [l]) ok' w bt (q r 0) wk').mono fun y u =>
    .inr ⟨a.party, a.transcript, by simp [view, ha], bt, ?_, u.runs, u.waves, u.tags, u.keys, fun x m => u.marks x m, u.waits⟩
  rw [u.view]; exact List.map_set ..
end MoulinHelped.Approvals.Core
