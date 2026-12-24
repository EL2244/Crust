import ExactSeeds.SlotBatch.Proof.Joined.SignsShape
/-! # The honest coordinator over the world with true values: facts on all runs, and the run that the parties refuse -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Shape
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Protocol (Local MayStart)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H} {x : J.Session} {k na ng : ℕ}
/-- The calls before the run. -/
def Early (c : J.Calls) : Prop :=
  Late c ∨ match c with | .inr (.fix ..) | .inr (.approve ..) | .inr (.draw _) | .inr (.start ..) => True | _ => False
theorem only_mono {Q α : Type} {R : Q → Type} {ok ok' : Q → Prop} (h : ∀ c, ok c → ok' c) {p : Prog Q R α} (hp : Only ok p) :
    Only ok' p := by
  induction p with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih => exact ⟨h c hp.1, fun r => ih r (hp.2 r)⟩
theorem only_prepare : Only Early x.prepare :=
  only_bind (only_call (.inr trivial)) fun _ => only_bind (only_toAll _ fun _ => .inr trivial) fun _ =>
    only_bind (only_toAll _ fun _ => .inr trivial) fun _ => only_bind (only_call (.inl trivial)) fun _ =>
      only_bind (only_toAll _ fun _ => .inr trivial) fun _ => only_bind (only_toAll _ fun _ => .inl trivial) fun _ =>
        only_mono (fun _ => .inl) (only_rounds ..)
theorem host_early (c : J.Calls) (st : J.State) (h : Early c) : Only (fun c => c.isLeft = true) (host H C a s streams c st) := by
  rcases h with h | h
  · exact (host_late h).1
  rcases c with c | c
  · exact h.elim
  cases c with
  | fix => simp only [host]; split_ifs; exacts [⟨rfl, fun _ => trivial⟩, trivial]
  | approve => rw [host_approve]; trivial
  | draw => exact ⟨rfl, fun o => by cases o <;> trivial⟩
  | start => exact (host_start _).1
  | _ => exact h.elim
/-- The calls of the run. -/
def Running : J.Calls → Prop
  | .inl (.inr _) | .inr (.run ..) | .inr (.approved ..) | .inr (.reply ..) => True
  | _ => False
theorem only_closed {Q α : Type} {R : Q → Type} {ok : Q → Prop} {p : Prog Q R α} {y : α} (e : p = pure y) : Only ok p := e ▸ trivial
theorem only_steps (pk) : ∀ left (u : G.Sight) y, Only Running (steps (J := J) H pk left u y)
  | 0, _, _ => trivial
  | left + 1, u, y => by
    unfold steps
    split
    · trivial
    · trivial
    · exact only_bind (only_toAll _ fun _ => trivial) fun _ => only_bind
        (only_closed (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)) fun _ =>
          only_bind (only_call trivial) fun _ => only_steps pk left ..
theorem only_run (pk g) : Only Running (x.runPart H pk na ng g) := by
  refine only_bind (only_toAll _ fun _ => trivial) fun o => ?_
  split_ifs
  · trivial
  · exact only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ => only_steps ..
  · exact only_bind (only_call trivial) fun _ => only_steps ..
theorem books_stay {c : J.Calls} (h : Running c) :
    Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books) (host H C a s streams c st) := by
  have act {i y} (hy : Acting i y) :
      Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books) (acts H C a s streams st i y) :=
    leaves_mono (leaves_acts hy) fun _ ⟨_, _, e, _⟩ => e ▸ put_all (P := fun j p => p.books = (st.party j).books) (fun _ => rfl) rfl
  rcases c with (z | z) | c
  · exact h.elim
  · exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ _ => rfl
  cases c with
  | run i r =>
    simp only [host]
    cases own (st.party i).books r
    · exact fun _ => rfl
    · simp only [Option.elim_some]
      split_ifs
      exacts [act (by exact rfl), fun _ => rfl]
  | approved i n y => exact act (y := .approved i n y) rfl
  | reply i n e y => exact act (y := .reply i n e y) rfl
  | _ => exact h.elim
theorem run_books (pk g) : Leaves (fun r => ∀ j, (r.2.party j).books = (st.party j).books)
    ((x.runPart H pk na ng g).serve (host H C a s streams) st) :=
  only_leaves (I := fun st' : J.State => ∀ j, (st'.party j).books = (st.party j).books)
    (fun _ _ r h => leaves_mono (books_stay r) fun _ e j => (e j).trans (h j)) (only_run pk g) fun _ => rfl
/-- With one input in the books, the attempts that went on are at most those of the order. -/
theorem attempts_le (h : OneInput x st) : st.attempts C ≤ x.y.r.attempts.length := by
  obtain ⟨name, order, all⟩ := h
  unfold State.attempts
  refine (sum_le_sum_of_subset (t := {name}) fun y hy => ?_).trans ?_
  · simp only [mem_biUnion, List.mem_toFinset, List.mem_map] at hy
    obtain ⟨j, -, B, hB, rfl⟩ := hy
    exact mem_singleton.2 ((all j).2 B hB).1
  · rw [sum_singleton, order, Option.elim_some]
    split_ifs <;> omega

/-- A party refuses a run with an attempt that is not ready. -/
theorem refuses {r : G.Named} (h : ∀ q ∈ own (st.party i).books r, ∃ y ∈ q.attempts, (st.party i).mind.ready y ≠ true) :
    Leaves (fun y => y.1 = .refused ∧ y.2 = st) (host H C a s streams (.inr (.run i r)) st) := by
  simp only [host]
  cases e : own (st.party i).books r with
  | none => exact ⟨rfl, rfl⟩
  | some q =>
    obtain ⟨y, hy, no⟩ := h q e
    have same : st.put i { st.party i with mind := (st.party i).mind, sights := (st.party i).mem.runs i } = st := by
      simp [State.put, Party.mem]
    simp only [Option.elim_some]
    split_ifs
    swap
    · exact ⟨rfl, rfl⟩
    simp only [acts, Engine.front]
    refine leaves_map (P := fun z => z = (.refused, (st.party i).mem, (st.party i).mind)) ?_ (by rintro _ rfl; exact ⟨rfl, same⟩)
    by_cases c : q.attempts.length ≤ G.most ∧ q.gates.length ≤ G.most ∧ ∀ y ∈ q.attempts ++ q.gates, y.2 < 2 ^ 16
    · rw [if_pos c]
      refine leaves_bind (rules_start q) ?_
      rintro ⟨o, p⟩ (⟨-, -, may, -⟩ | ⟨rfl, rfl⟩)
      exacts [absurd (may.2.2.2.2.2.2.2.2.1 y hy) no, rfl]
    · rw [if_neg c]; exact rfl
theorem each_refused : ∀ (N : ℕ) (f : Fin N → J.Caller J.Answer),
    (∀ j, Leaves (fun y => y.1 = .refused ∧ y.2 = st) ((f j).serve (host H C a s streams) st)) →
    Leaves (fun r => (∀ j, r.1 j = .refused) ∧ r.2 = st) ((each N f).serve (host H C a s streams) st)
  | 0, _, _ => ⟨fun j => j.elim0, rfl⟩
  | N + 1, f, h => by
    rw [each_succ, serve_seq]
    refine leaves_bind (h 0) fun r hr => ?_
    rw [serve_seq, hr.2]
    exact leaves_bind (each_refused N _ fun j => h j.succ) fun r' hr' => ⟨fun j => Fin.cases hr.1 hr'.1 j, hr'.2⟩
/-- If one attempt is not ready at any online party, the coordinator gets no signature and nothing changes. -/
theorem run_refused (F : x.Takes C k na ng) (V : Γ.Valid) {n : ℕ} (hn : n < na) (pk g)
    (h : ∀ j ∈ x.O, (∃ B, (st.party j).books = [B]) ∧ (st.party j).mind.ready (0, n) ≠ true) :
    Leaves (fun r => r.1 = none ∧ r.2 = st) ((x.runPart H pk na ng g).serve (host H C a s streams) st) := by
  have small : n < 2 ^ 16 := by have := F.sizes; omega
  simp only [Session.runPart, serve_seq]
  have all : Leaves (fun r : (G.H → J.Answer) × J.State => (∀ j, r.1 j = .refused) ∧ r.2 = st)
      ((toAll x.O (.run · (({ Engine.Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some (J.digest g) } :
        G.Mem noRule).naming (x.part na ng) x.plan))).serve (host H C a s streams) st) := by
    generalize e : Engine.Mem.naming _ (x.part na ng) x.plan = r
    have one (j : G.H) : Leaves (fun y : J.Answer × J.State => y.1 = .refused ∧ y.2 = st)
        ((if j ∈ x.O then call (R := J.Answers) (.inr (.run j r)) else pure .refused : J.Caller _).serve (host H C a s streams) st) := by
      split_ifs with c
      swap
      · exact ⟨rfl, rfl⟩
      rw [serve_call]
      refine refuses fun q hq => ⟨(0, n), ?_, (h j c).2⟩
      obtain ⟨B, hB⟩ := (h j c).1
      simp only [own, hB, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff] at hq
      obtain ⟨l, hl, _, -, hq⟩ := hq
      cases hq
      have mem : (J.digest g, (n : ZMod (2 ^ 16))) ∈ r.attempts := by
        rw [← e]
        exact List.mem_map.2 ⟨(0, n), List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, rfl⟩
      have key : ∀ (t : List G.Tag) (l : List Name), t.mapM (fun y => item [B] (y.1, y.2.val)) = some l → ∀ y ∈ t, (0, y.2.val) ∈ l := by
        intro t
        induction t with
        | nil => exact fun _ _ _ h => nomatch h
        | cons w t ih =>
          intro l hl y hy
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
          obtain ⟨z, hz, l', hl', rfl⟩ := hl
          rcases List.mem_cons.1 hy with rfl | hy
          · simp only [item, byDigest, List.findIdx?_singleton, Option.map_eq_map, Option.map_eq_some_iff] at hz
            obtain ⟨b, hb, rfl⟩ := hz
            split_ifs at hb
            cases hb
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih l' hl' y hy)
      have := key _ l hl _ mem
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt small] at this
    exact each_refused _ _ one
  refine leaves_bind all ?_
  rintro ⟨o, st'⟩ ⟨ho, rfl⟩
  have : x.O.Nonempty := card_pos.1 (by have := V.online; have := F.sets.2.2.1; omega)
  rw [if_pos (this.imp fun j hj => ⟨hj, ho j⟩)]
  exact ⟨rfl, rfl⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {α : Type} {p : (J a.2).Caller α} {u : Left J h a}
theorem mem_left {r} (hr : r ∈ (lawWith (left J h H C a s hid) p u).support) :
    ∃ y ∈ (lawWith (under (watched (J a.2) (h a.2)).answer (keeps G.uniform)) (p.serve (host H C a s (moved C hid)) u.1) u.2).support,
      r = (y.1.1, y.1.2, y.2) := by
  refine ⟨((r.1, r.2.1), r.2.2), ?_, rfl⟩
  erw [lawWith_serve]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
theorem left_leaves {P : α × (J a.2).State → Prop} (hp : Leaves P (p.serve (host H C a s (moved C hid)) u.1)) :
    ∀ r ∈ (lawWith (left J h H C a s hid) p u).support, P (r.1, r.2.1) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_left hr
  exact lawWith_leaves hp _ y hy
theorem left_tape (hp : Only Early p) : ∀ r ∈ (lawWith (left J h H C a s hid) p u).support, r.2.2.1 = u.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_left hr
  refine only_inv (I := fun w : Tape G × _ => w.1 = u.2.1) (fun c w hc hw z hz => ?_) (only_serve host_early hp _) rfl y hy
  rcases c with c | c
  · obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    obtain ⟨z'', -, rfl⟩ := mem_lawWith_map.1 hz'
    exact hw
  · cases hc
end ExactSeeds.SlotBatch.Joined.Proof.Shape
