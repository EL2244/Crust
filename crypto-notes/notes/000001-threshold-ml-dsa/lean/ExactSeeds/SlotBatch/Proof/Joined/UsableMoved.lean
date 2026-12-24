import ExactSeeds.SlotBatch.Proof.Joined.UsableActs
/-! # The steps that the honest parties take -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local MayJoin)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map joinAt dropAt startAt stepAt challenges_eq)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st st' : J.State} {i : G.H}

/-- What a close or a drop does to a memory. -/
def sweep (p : Local Γ.N) : Protocol.Ask Γ.N noRule → Local Γ.N
  | .closeAttempt _ x => if p.ready x then p.close Γ [x] else p
  | .drop _ k x => if p.hold k x = .free then dropAt p k x else p
  | _ => p
/-- The ask is a close or a drop by party `i`. -/
def Sweeps (i : G.H) (x : Protocol.Ask Γ.N noRule) : Prop := (∃ y, x = .closeAttempt i y) ∨ ∃ k y, x = .drop i k y
theorem unused_sweeps (b r gives) : ∀ x ∈ unused (ρ := noRule) i b r gives, Sweeps i x := by
  intro x hx
  simp only [unused, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, rfl⟩, .inr ⟨_, _, rfl⟩]
theorem fold_sweeps (reqs) (l : List (Protocol.Ask Γ.N noRule)) (h : ∀ x ∈ l, Sweeps i x) (p : Local Γ.N) :
    l.foldlM (fun m x => Prod.snd <$> rules (J := J) H C a s i reqs x m) p = pure (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons, ← ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases h x List.mem_cons_self with ⟨y, rfl⟩ | ⟨k, y, rfl⟩
    · rw [rules_close]; simp only [sweep]; split_ifs <;> rfl
    · rw [rules_drop]; simp only [sweep]; split_ifs <;> rfl
theorem fades_sweep {E} (p : Local Γ.N) (x) : Fades E p (sweep p x) := by
  unfold sweep
  split
  · split_ifs; exacts [fades_close p _, .refl p]
  · split_ifs; exacts [fades_drop p _ _, .refl p]
  · exact .refl p
theorem fades_sweeps {E} (l : List (Protocol.Ask Γ.N noRule)) (p : Local Γ.N) : Fades E p (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => exact .refl p
  | cons x l ih => exact (fades_sweep p x).trans (ih _)

variable (C) in
/-- The memory of party `i` after the end of its batch `b`. -/
def ended (i : G.H) (p : Local Γ.N) (b : ℕ) (B : J.Book) (out : Option J.E.Result) : Local Γ.N :=
  (out.elim [] fun o => unused i b B.req (J.gives B.x o.shown)).foldl sweep (if i ∉ C then p.verdict b B.req out.isSome else p)
theorem ends_eq {b B} (out) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
    ends H C a s st i b B out = pure (if out.isSome then .done else .stopped, st.put i { st.party i with
      mind := ended C i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } }) := by
  unfold ends
  simp only [List.foldlM_cons]
  rw [rules_verdict (r := B.req) _ (by simp [Party.mem, e]), bind_assoc]
  have : ∀ x ∈ out.elim [] fun o => unused (ρ := noRule) i b B.req (J.gives B.x o.shown), Sweeps i x := by
    cases out
    · exact fun _ h => nomatch h
    · exact unused_sweeps _ _ _
  simp only [map_pure, pure_bind, fold_sweeps _ _ this, w, and_true, ended]
  by_cases c : i ∈ C <;> simp [c]

variable (H C a s) in
/-- One call moves the state in one of these ways. -/
inductive Moved (st : J.State) : J.State → Prop
  | same : Moved st st
  | fix y : st.known = none → Moved st { st with known := some y }
  | salt i n : Moved st (st.put i { st.party i with salts := n })
  | start i x r rid : J.request x (st.party i).books.length (byName (st.party i).books) = some r → i ∉ C →
      MayJoin Γ (alone ((st.party i).mem.reqs ++ [r]) (st.party i).mind) i (st.party i).books.length r →
      Moved st (st.put i { st.party i with
        mind := joinAt (st.party i).mind (st.party i).books.length r
        books := (st.party i).books ++ [⟨x, (st.party i).salts, rid, r, none⟩] })
  | ends i b B out : (st.party i).mind.joined b = some true → (st.party i).books[b]? = some B →
      Moved st (st.put i { st.party i with
        mind := ended C i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } })
  | acts i mind sights : Fades (hints H a s) (st.party i).mind mind ∨ Opens C i (st.party i).mem.reqs (st.party i).mind mind →
      (Tied (st.party i).sights (st.party i).mind → Tied sights mind) →
      (Planned (st.party i).books (st.party i).sights (st.party i).mind → Planned (st.party i).books sights mind) →
      Moved st (st.put i { st.party i with mind := mind, sights := sights })

theorem host_moved (c : J.Calls) (st : J.State) : Leaves (fun r => Moved H C a s st r.2) (host H C a s streams c st) := by
  have act {i x} (hx : Acting i x) (ok : ∀ j r l, x = .start j r l → Admits (st.party i).books r l) :
      Leaves (fun r => Moved H C a s st r.2) (acts H C a s streams st i x) :=
    leaves_mono (Label.leaves_and (leaves_acts hx) (leaves_planned hx ok)) fun _ ⟨⟨_, _, e, f, t⟩, k⟩ =>
      e ▸ .acts _ _ _ f t (by simpa only [e, State.put, update_self] using k)
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → Leaves (fun r => Moved H C a s st r.2) (k B)) :
      Leaves (fun r => Moved H C a s st r.2)
        (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) := by
    split_ifs with w
    · cases e : (st.party i).books[b]? with
      | none => exact .same
      | some B => exact hk B w e
    · exact .same
  have fin {i b B} (out) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
      Leaves (fun r => Moved H C a s st r.2) (ends H C a s st i b B out) := by
    rw [ends_eq out w e]; exact .ends _ _ _ _ w e
  rcases c with (z | z) | ask
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => .same
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => .same
  cases ask with
  | fix table known key =>
    simp only [host]; split_ifs with k
    · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => .fix _ k
    · exact .same
  | draw i =>
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    exacts [.same, .salt _ _]
  | start i x =>
    simp only [host]
    cases e : J.request x (st.party i).books.length (byName (st.party i).books) with
    | none => exact .same
    | some r =>
      have l : (st.party i).books.length = (st.party i).mem.reqs.length := by simp [Party.mem]
      simp only [Option.elim_some]
      rw [l, rules_join, ← l, pure_bind]
      split_ifs with m
      · refine leaves_then fun o => ?_
        rcases o with _ | ⟨rid, macs⟩
        exacts [.same, .start _ _ _ _ e m.1 m.2]
      · exact .same
  | join i b y =>
    refine wait fun B w e => leaves_then fun o => ?_
    cases o
    exacts [fin none w e, .same, .same]
  | round i b y =>
    refine wait fun B w e => leaves_then fun o => ?_
    cases o
    exacts [fin none w e, .same, .same]
  | verdict i b y => exact wait fun B w e => leaves_then fun _ => leaves_then fun o => fin o w e
  | fail i b => exact wait fun B w e => fin none w e
  | approve i msg => exact act (x := .plain (.approve i msg)) rfl nofun
  | run i r =>
    simp only [host]
    cases own (st.party i).books r
    · exact .same
    · simp only [Option.elim]
      split_ifs with k
      exacts [act (by exact rfl) fun _ _ _ e => by cases e; exact k, .same]
  | approved i n y => exact act (x := .approved i n y) rfl nofun
  | reply i n e y => exact act (x := .reply i n e y) rfl nofun
  | closeRun i n => exact act (x := .plain (.closeRun i n)) rfl nofun
  | closeAttempt i x =>
    simp only [host]
    cases item (st.party i).books x
    exacts [.same, act (by exact rfl) nofun]
  | drop i k x =>
    simp only [host]
    cases item (st.party i).books x
    exacts [.same, act (by exact rfl) nofun]
  | restart i => exact act (x := .plain (.restart i)) rfl nofun

/-- A property of all parties holds after a step of party `i` if it holds for its new memory. -/
theorem put_all {P : G.H → J.Party → Prop} {p : J.Party} (h : ∀ j, P j (st.party j)) (hp : P i p) (j) : P j ((st.put i p).party j) := by
  unfold State.put
  by_cases e : j = i
  · subst e; simpa using hp
  · simpa [update_of_ne e] using h j
/-- The same for a relation between the old and the new memory. -/
theorem put_rel {P : J.Party → J.Party → Prop} {p : J.Party} (h : ∀ q, P q q) (hp : P (st.party i) p) (j) :
    P (st.party j) ((st.put i p).party j) := by
  unfold State.put
  by_cases e : j = i
  · subst e; simpa using hp
  · simpa [update_of_ne e] using h _
theorem ended_runs {E} (p : Local Γ.N) (b) (B : J.Book) (out) :
    ∃ q : Local Γ.N, q.runs = p.runs ∧ Fades E q (ended C i p b B out) :=
  ⟨_, by split_ifs <;> rfl, fades_sweeps _ _⟩
end ExactSeeds.SlotBatch.Joined.Proof
