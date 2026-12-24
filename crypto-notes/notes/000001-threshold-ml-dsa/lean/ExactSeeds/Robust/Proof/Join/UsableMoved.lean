import ExactSeeds.Robust.Proof.Join.UsableActs
/-! # The steps that the honest parties take -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Robust.Proof (joinAt dropAt startAt)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
  {streams : J.State → G.H → G.Streams} {st st' : J.State} {i : G.H}

/-- What a close or a drop does to a memory. -/
def sweep (p : Local Γ) : Robust.Ask Γ noRule → Local Γ
  | .closeAttempt _ x => if p.ready x then p.close [x] else p
  | .drop _ k x => if p.hold k x = .free then dropAt p k x else p
  | _ => p
/-- The ask is a close or a drop by party `i`. -/
def Sweeps (i : G.H) (x : Robust.Ask Γ noRule) : Prop := (∃ y, x = .closeAttempt i y) ∨ ∃ k y, x = .drop i k y
theorem unused_sweeps (b r gives) : ∀ x ∈ unused (ρ := noRule) i b r gives, Sweeps i x := by
  intro x hx
  simp only [unused, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
  exacts [.inl ⟨_, rfl⟩, .inr ⟨_, _, rfl⟩, .inr ⟨_, _, rfl⟩]
theorem fold_sweeps (reqs) (l : List (Robust.Ask Γ noRule)) (h : ∀ x ∈ l, Sweeps i x) (p : Local Γ) :
    l.foldlM (fun m x => Prod.snd <$> rules (J := J) H a s i reqs x m) p = pure (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons, List.foldl_cons, ← ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases h x List.mem_cons_self with ⟨y, rfl⟩ | ⟨k, y, rfl⟩
    · rw [rules_close]; simp only [sweep]; split_ifs <;> rfl
    · rw [rules_drop]; simp only [sweep]; split_ifs <;> rfl
theorem fades_sweep {E} (p : Local Γ) (x) : Fades E p (sweep p x) := by
  unfold sweep
  split
  · split_ifs; exacts [fades_close p _, .refl p]
  · split_ifs; exacts [fades_drop p _ _, .refl p]
  · exact .refl p
theorem fades_sweeps {E} (l : List (Robust.Ask Γ noRule)) (p : Local Γ) : Fades E p (l.foldl sweep p) := by
  induction l generalizing p with
  | nil => exact .refl p
  | cons x l ih => exact (fades_sweep p x).trans (ih _)

/-- The memory of party `i` after the end of its batch `b`. -/
def ended (i : G.H) (p : Local Γ) (b : ℕ) (B : J.Book) (out : Option J.E.Result) : Local Γ :=
  (out.elim [] fun o => unused i b B.req (J.gives B.x o.shown)).foldl sweep (if i ∉ G.corrupt then p.verdict b B.req out.isSome else p)
theorem ends_eq {b B} (out) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
    ends H a s st i b B out = pure (st.put i { st.party i with
      mind := ended i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } }) := by
  unfold ends
  simp only [List.foldlM_cons]
  rw [rules_verdict (r := B.req) _ (by simp [e]), bind_assoc]
  have : ∀ x ∈ out.elim [] fun o => unused (ρ := noRule) i b B.req (J.gives B.x o.shown), Sweeps i x := by
    cases out
    · exact fun _ h => nomatch h
    · exact unused_sweeps _ _ _
  simp only [map_pure, pure_bind, fold_sweeps _ _ this, w, and_true, ended]
  by_cases c : i ∈ G.corrupt <;> simp [c]
/-- A reply that a party takes changes only the list of replies in its book. -/
theorem hears_eq (B : J.Book) (e y) : ∃ l, B.hears e y = { B with said := l } := by
  unfold Book.hears
  split
  iterate 2
    cases J.X.parse B.x with
    | none => exact ⟨_, rfl⟩
    | some z =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases J.X.read z.prog (B.said.length + 1) e <;> exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

variable (H a s) in
/-- One call moves the state in one of these ways. -/
inductive Moved (st : J.State) : J.State → Prop
  | same : Moved st st
  | fix y : st.known = none → Moved st { st with known := some y }
  | salt i n : Moved st (st.put i { st.party i with salts := n })
  | start i x r rid : J.request x (st.party i).books.length (byName (st.party i).books) = some r → i ∉ G.corrupt →
      MayJoin (alone ((st.party i).books.map (·.req) ++ [r]) (st.party i).mind) i (st.party i).books.length r →
      Moved st (st.put i { st.party i with
        mind := joinAt (st.party i).mind (st.party i).books.length r
        books := (st.party i).books ++ [⟨x, (st.party i).salts, rid, r, [], none⟩] })
  | hears i b B l : (st.party i).mind.joined b = some true → (st.party i).books[b]? = some B →
      Moved st (st.put i { st.party i with books := (st.party i).books.set b { B with said := l } })
  | ends i b B out : (st.party i).mind.joined b = some true → (st.party i).books[b]? = some B →
      Moved st (st.put i { st.party i with
        mind := ended i (st.party i).mind b B out, books := (st.party i).books.set b { B with out := out } })
  | acts i mind notes tally :
      Fades (hints H a s) (st.party i).mind mind ∨ Opens i ((st.party i).books.map (·.req)) (st.party i).mind mind →
      (Tied (st.party i).books (st.party i).mind (st.party i).notes.tasks (st.party i).notes.ended →
        Tied (st.party i).books mind notes.tasks notes.ended) →
      Moved st { st.put i { st.party i with mind := mind, notes := notes } with tally := tally }

/-- An account changes only the messages and the signed digests in the notes. -/
theorem account_notes {Q : Type} {R : Q → Type} (oracle : (z : J.Hash) → Prog Q R z.Ans) (pk books) (n : Notes (G := G)) (j l prove) :
    Leaves (fun y => y.2.tasks = n.tasks ∧ y.2.ended = n.ended ∧ y.2.trail = n.trail) (account oracle pk books n j l prove) := by
  unfold account
  refine acts_ite (fun _ => leaves_then fun g => ?_) fun _ => ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  · refine leaves_then fun t => ?_
    cases t
    exacts [⟨rfl, rfl, rfl⟩, leaves_then fun _ => ⟨rfl, rfl, rfl⟩]
theorem Moved.notes (j) {n : Notes (G := G)} (h : n.tasks = (st.party j).notes.tasks ∧ n.ended = (st.party j).notes.ended ∧
    n.trail = (st.party j).notes.trail) : Moved H a s st (st.put j { st.party j with notes := n }) :=
  .acts j _ n st.tally (.inl (.refl _)) fun k => h.1 ▸ h.2.1 ▸ k

theorem acts_elim {Q α β : Type} {R : Q → Type} {P : α → Prop} {o : Option β} {f : Prog Q R α} {k : β → Prog Q R α} (hf : Leaves P f)
    (hk : ∀ y, o = some y → Leaves P (k y)) : Leaves P (o.elim f k) := by
  cases o
  exacts [hf, hk _ rfl]
theorem host_moved (c : J.Calls) (st : J.State) : Leaves (fun r => Moved H a s st r.2) (Setup.host H a s hid streams c st) := by
  have any {α β : Type} {P : β → Prop} {f : α → β} (p : J.Code α) (h : ∀ y, P (f y)) : Leaves P (f <$> p) :=
    leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun y _ => h y
  have act {i x} (hx : Acting i x) (ok : ∀ j r l, x = .start j r l → Admits (st.party i).books r l) :
      Leaves (fun r => Moved H a s st r.2) (acts H a s streams st i x) :=
    leaves_mono (leaves_acts hx ok) fun _ ⟨_, _, _, e, f, t⟩ => e ▸ .acts _ _ _ _ f t
  have book {i} {b : ℕ} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).books[b]? = some B →
      Leaves (fun r => Moved H a s st r.2) (k B)) :
      Leaves (fun r => Moved H a s st r.2) ((st.party i).books[b]?.elim (pure (.refused, st)) k) := acts_elim (by exact .same) hk
  have wait {i b} {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
      (st.party i).books[b]? = some B → Leaves (fun r => Moved H a s st r.2) (k B)) :
      Leaves (fun r => Moved H a s st r.2)
        (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st)) :=
    acts_ite (fun w => book fun B => hk B w) fun _ => .same
  have fin {i b B} (out) (y : J.Answer) (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) :
      Leaves (fun r => Moved H a s st r.2) ((y, ·) <$> ends H a s st i b B out) := by
    rw [ends_eq out w e]; exact .ends _ _ _ _ w e
  rcases c with (z | z | z) | ask
  iterate 3 exact any _ fun _ => .same
  cases ask with
  | fix table marks known key => exact acts_ite (fun k => any _ fun _ => .fix _ k) fun _ => .same
  | draw i =>
    refine leaves_then fun o => ?_
    split
    exacts [.salt _ _, .same]
  | start i x =>
    refine acts_elim (by exact .same) fun r e => ?_
    have l : (st.party i).books.length = ((st.party i).books.map (·.req)).length := by simp
    rw [l, rules_join, ← l, pure_bind]
    split_ifs with m
    · refine leaves_then fun o => ?_
      split
      exacts [.start _ _ _ _ e m.1 m.2, .same]
    · exact .same
  | root i b y | list i b y =>
    refine wait fun B w e => leaves_then fun o => ?_
    cases o
    case stop => exact fin none _ w e
    all_goals exact .hears _ _ B B.said w e
  | round i b y =>
    refine wait fun B w e => leaves_then fun o => ?_
    obtain ⟨l, h⟩ := hears_eq B y o
    rw [h]
    cases o
    case stop => exact fin none _ w e
    all_goals exact .hears _ _ B l w e
  | ready i b y =>
    refine wait fun B w e => leaves_then fun o => ?_
    split
    · refine leaves_then fun o => ?_
      split
      exacts [fin _ _ w e, .same]
    · exact .same
  | opens i b =>
    refine book fun B e => leaves_then fun o => ?_
    split
    · split_ifs with w
      exacts [fin _ _ w e, .same]
    · exact .same
  | pads i b r | entry i b => exact book fun B e => any _ fun _ => .same
  | fail i b => exact wait fun B w e => fin none _ w e
  | approve i msg => exact act (x := .plain (.approve i msg)) rfl nofun
  | run i r =>
    exact acts_elim (by exact .same) fun _ _ => acts_ite (fun k => act (by exact rfl) fun _ _ _ e => by cases e; exact k) fun _ => .same
  | audit i l | closeAttempt i x | drop i k x => exact acts_elim (by exact .same) fun _ _ => act (by exact rfl) nofun
  | reply i au n e root list => exact act (x := .reply i au n e root list) rfl nofun
  | account j l => exact leaves_map (account_notes ..) fun _ h => .notes j h
  | answer l y =>
    exact acts_ite (fun _ => leaves_then fun _ => acts_ite (fun _ => leaves_then fun _ => .same) fun _ => .same) fun _ => .same
  | closeRun i n => exact act (x := .plain (.closeRun i n)) rfl nofun
  | restart i => exact act (x := .plain (.restart i)) rfl nofun

theorem moved_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (g : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via g) := by
  induction p with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_then fun y => ih y (h y)
/-- The parties with simulated accounts take the same steps. -/
theorem quiet_moved (c : J.Calls) (q : Quiet J) : Leaves (fun r => Moved H a s q.st r.2.st) (quiet H a s streams c q) := by
  have other (c) {f : J.Answers c × J.State → J.Answers c × Quiet J} (h : ∀ y, (f y).2.st = y.2) : Leaves (fun r => Moved H a s q.st r.2.st)
      (f <$> (Setup.host H a s (Classical.arbitrary _) streams c q.st).via blind) :=
    leaves_map (moved_via (host_moved c q.st) _) fun y k => (h y).symm ▸ k
  rcases c with z | ask
  · exact other _ fun _ => rfl
  cases ask
  case account j l => exact moved_via (leaves_map (account_notes ..) fun _ h => .notes j h) _
  case answer l y =>
    simp only [quiet]; split
    · exact acts_ite (fun _ => leaves_then fun _ => acts_ite (fun _ => leaves_then fun _ => .same) fun _ => .same) fun _ => .same
    · exact .same
  all_goals exact other _ fun _ => rfl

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
theorem ended_runs {E} (p : Local Γ) (b) (B : J.Book) (out) : ∃ q : Local Γ, q.runs = p.runs ∧ Fades E q (ended i p b B out) :=
  ⟨_, by split_ifs <;> rfl, fades_sweeps _ _⟩
end ExactSeeds.Robust.Join.Proof
