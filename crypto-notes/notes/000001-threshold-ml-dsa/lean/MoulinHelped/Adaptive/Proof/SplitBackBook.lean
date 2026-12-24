import MoulinHelped.Adaptive.Proof.SplitBackRuns
/-! # The runs after the commit point and the sessions in which they lie -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {z z' : Stand G} {I : SessionId G} {a b : OnlineRun G} {j : Party G} {no : ℕ}

/-- The sessions that have passed, in order. -/
def ids (z : Stand G) : List (SessionId G) := z.w.committed.map (·.1)
/-- The run a lies in the session I, which its party has passed. -/
structure Seat (z : Stand G) (a : OnlineRun G) (I : SessionId G) : Prop where
  long : a.transcript.past ≠ []
  prep : ∃ b ∈ z.w.runs, b.party = a.party ∧ b.result.isSome ∧ b.transcript.sid = some I
  id : (ids z)[a.own.1]? = some I
  task : a.transcript.task = I.1.afterCommit
  sid : Testing a → a.transcript.sid = some I
structure Book (z : Stand G) : Prop where
  tidy : z.Tidy
  gone : Gone z.fallen z.s
  zero : ∀ y ∈ z.w.committed, y.2 = 0
  seat : ∀ a ∈ z.s.runs, ∃ I, Seat z a I
  bare : ∀ a ∈ z.s.runs, Testing a → Bare a
  short : ∀ c k, (c, k) ∈ z.s.fast.waits → ∀ a, z.s.runs[c]? = some a → ¬ Testing a
/-- Run number c, which is a, passes its commit point in the session I and stands as b, and e is its entry. -/
structure Passes (z z' : Stand G) (c : ℕ) (a b : PrepRun G) (κ : PrepResult G) (I : SessionId G) (e : Entry G) : Prop where
  old : z.w.runs[c]? = some a ∧ a.wait.isSome
  runs : z'.w.runs = z.w.runs.set c b
  same : b.party = a.party ∧ b.transcript.task = a.transcript.task ∧ ∃ r, b.transcript.past = r :: a.transcript.past
  kept : b.result = some κ ∧ b.wait = none ∧ b.transcript.sid = some I
  first : z'.w.committed = z.w.committed ∧ I ∈ ids z ∨ z'.w.committed = z.w.committed ++ [(I, 0)] ∧ I ∉ ids z
  entry : e = @World.entryAt (Bad.of z.fallen) G z'.w I b κ
variable (g) in
/-- A move as the runs after the commit point see it. -/
inductive Turn (z : Stand G) : Stand G → Prop
  | quiet (z' : Stand G) : z.Steps z' → z'.s = z.s → z'.w.committed = z.w.committed → Turn z z'
  | fall (j : Party G) : z.May j → Turn z (z.without j)
  | next (c r p) : Turn z { z with s := (@nextOf G g (Bad.of z.fallen) z.s c r p).2 }
  | signs (s o π) : Signed (¬ Testing ·) z.s s → Turn z { z with s := s, opened := o, links := π }
  | enter (z' : Stand G) (c : ℕ) (a b : PrepRun G) (κ : PrepResult G) (I : SessionId G) (e u) :
      z.Steps z' → Passes z z' c a b κ I e → z'.s = (enterOf g e z.s u).2 → Turn z z'

theorem sid_task {d : Transcript G} (h : d.sid = some I) : I.1 = d.task := by obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem sid_long {d : Transcript G} (h : d.sid = some I) : d.past ≠ [] := fun e => by simp [Transcript.sid, e] at h
theorem after_test {t : Task G} (h : ¬ t.afterCommit matches .batch ..) : t.afterCommit = t ∧ t.slots = 0 := by
  rcases t with _ | ⟨S, key, K, _ | k, n, T⟩ | _ <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl h
theorem Seat.test (h : Seat z a I) (t : Testing a) : a.transcript.task = I.1 := (sid_task (h.sid t)).symm
theorem Book.turn (B : Book z) (h : Went g z z') : Turn g z z' := by
  let _ := Bad.of z.fallen
  have st := h.steps
  have held (a) (ha : a ∈ z.s.runs) (p) (e : a.result = some (some p)) : ¬ Testing a := fun t => (B.bare a ha t).1 p e
  cases h with
  | same => exact .quiet _ ⟨rfl, .same⟩ rfl rfl
  | fall j m => exact .fall j m
  | start j t h => exact .quiet _ ⟨rfl, .begun h.1 (by rw [corrupt_of]; exact h.2.1) h.2.2.1⟩ rfl rfl
  | stop c a ha => exact .quiet _ ⟨rfl, .quiet ha⟩ rfl rfl
  | next c r p => exact .next c r p
  | sign c ts msg => exact .signs _ _ z.links (signs_open held c ts msg)
  | three s o π h => exact .signs _ _ _ (signs_short held B.short h)
  | reply c r p a k w v y ha hk hw hv hy =>
    have fs := (landed_keeps hy).1
    replace st : z.Steps y.2 := st.resolve_left fun ⟨j, _, e⟩ => by
      have := congrArg List.length (fs.symm.trans (congrArg Stand.falls e))
      simp [Stand.without] at this
    obtain ⟨runs, com⟩ := draw_keeps hw
    cases k with
    | ask x _ => exact x.elim
    | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .quiet _ st rfl com
    | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .quiet _ st rfl com
    | done κ =>
      unfold landed at hy
      dsimp only at hy
      rcases hI : (heard a r (z.names c p) v).transcript.sid with _ | I <;> rw [hI] at hy
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .quiet _ st rfl com
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine .enter _ c a { heard a r (z.names c p) v with result := some κ } κ I _ u st ⟨⟨ha, hears_wait ha hk⟩,
        (passed_runs ..).trans (by rw [← runs]), ⟨rfl, rfl, r, rfl⟩, ⟨rfl, rfl, hI⟩, ?_, rfl⟩ rfl
      dsimp only
      unfold Apart.passed ids
      split_ifs with o
      · exact .inl ⟨com, com ▸ lookup_isSome_iff.1 o⟩
      · exact .inr ⟨congrArg (· ++ _) com, com ▸ mt lookup_isSome_iff.2 o⟩
theorem kept_stays (T : z.Tidy) (st : z.Steps z') {b : PrepRun G} (hb : b ∈ z.w.runs) (kept : b.result.isSome) : b ∈ z'.w.runs := by
  let _ := Bad.of z.fallen
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem T.tidy hb
  obtain ⟨x, hx, o⟩ := (T.grows st).runs c b hc
  exact o.2.2.2.2.2.2.2 (Fallen.idle_of_kept f kept) ▸ List.mem_of_getElem? hx
theorem ids_step (T : z.Tidy) (st : z.Steps z') (h : (ids z)[no]? = some I) : (ids z')[no]? = some I := by
  obtain ⟨l, e⟩ := (T.grows st).passed
  unfold ids at h ⊢
  rw [← e, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem Seat.from (h : Seat z a I) (f : From a b) : Seat z b I :=
  ⟨fun e => h.long (List.eq_nil_of_suffix_nil (e ▸ f.past)), f.party ▸ h.prep, f.no ▸ h.id, f.task.trans h.task,
    fun t => (Fallen.sid_of_suffix f.task f.past h.long).trans (h.sid (f.testing.1 t))⟩
theorem Seat.step (h : Seat z a I) (T : z.Tidy) (st : z.Steps z') : Seat z' a I :=
  ⟨h.long, let ⟨b, hb, x⟩ := h.prep; ⟨b, kept_stays T st hb x.2.1, x⟩, ids_step T st h.id, h.task, h.sid⟩
theorem Seat.late (h : Seat z a I) (e : z'.w = z.w) : Seat z' a I := ⟨h.long, e ▸ h.prep, by unfold ids; rw [e]; exact h.id, h.task, h.sid⟩
section
variable {c : ℕ} {x y : PrepRun G} {κ : PrepResult G} {e : Entry G}
theorem Passes.mem (P : Passes z z' c x y κ I e) : y ∈ z'.w.runs := P.runs ▸ List.mem_set (List.getElem?_eq_some_iff.1 P.old.1).1 _
theorem Passes.standing (P : Passes z z' c x y κ I e) (T : z.Tidy) : y.party ∉ z.fallen := fun h => by
  have := T.idle x (List.mem_of_getElem? P.old.1) (by rw [corrupt_of, ← P.same.1]; exact h)
  have w := P.old.2
  rw [this] at w; cases w
theorem Passes.facts (P : Passes z z' c x y κ I e) : e.party = y.party ∧ e.transcript = y.transcript.afterCommit ∧ (ids z')[e.runNo]? = some I := by
  let _ := Bad.of z.fallen
  have m : I ∈ z'.w.committed.map (·.1) := by
    rcases P.first with h | h <;> rw [h.1]
    exacts [h.2, by simp]
  obtain ⟨v, hv, -⟩ := lookup_idxOf m
  rw [P.entry]
  exact ⟨rfl, rfl, by rw [ids, List.getElem?_map]; exact congrArg (Option.map (·.1)) hv⟩
theorem Passes.seat (P : Passes z z' c x y κ I e) (s : State G) (u : Vals) : Seat z' (e.run s u) I := by
  let _ := Bad.of z.fallen
  obtain ⟨h1, h2, h3⟩ := P.facts
  have tk : (e.run s u).transcript.task = I.1.afterCommit := by
    show e.transcript.task = _
    rw [h2, Transcript.after_t, sid_task P.kept.2.2]
  refine ⟨?_, ⟨y, P.mem, h1.symm, by rw [P.kept.1]; rfl, P.kept.2.2⟩, h3, tk, fun t => ?_⟩
  · show e.transcript.past ≠ []
    rw [h2, Transcript.afterCommit]; split_ifs
    exacts [sid_long P.kept.2.2, by simp]
  · show e.transcript.sid = _
    rw [h2, Transcript.after_plain (sid_task P.kept.2.2 ▸ (after_test (tk ▸ t)).2), P.kept.2.2]
end
theorem bare_enter (e : Entry G) (s : State G) (u : Vals) (t : Testing (e.run s u)) : Bare (ended g (e.run s u) e.flow) := by
  refine Bare.ended ⟨nofun, nofun⟩ ?_
  obtain ⟨j, ⟨k, past⟩, no, of, told, out⟩ := e
  cases k
  exacts [blank_map _, absurd rfl t, blank_map _]
theorem Book.step (B : Book z) (h : Went g z z') : Book z' := by
  let _ := Bad.of z.fallen
  have T := h.tidy B.tidy
  have gone := h.gone B.tidy B.gone
  cases B.turn h with
  | quiet _ st e com => exact ⟨T, gone, com ▸ B.zero, fun a ha => let ⟨I, x⟩ := B.seat a (e ▸ ha); ⟨I, x.step B.tidy st⟩, e ▸ B.bare, e ▸ B.short⟩
  | fall j m =>
    refine ⟨T, gone, B.zero, fun a ha => ?_, fun a ha t => ?_, fun c k hk a ha t => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      obtain ⟨I, h1, ⟨y, hy, p⟩, h3, h4, h5⟩ := B.seat b hb
      refine ⟨I, ?_⟩
      split_ifs <;> exact ⟨h1, ⟨z.leave j y, List.mem_map_of_mem hy, p⟩, h3, h4, h5⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      split_ifs at t ⊢
      exacts [⟨nofun, nofun⟩, B.bare b hb t]
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans ha)
      refine B.short c k (List.mem_of_mem_filter hk) b hb ?_
      split_ifs at t <;> exact t
  | next c r p =>
    obtain ⟨f, runs⟩ := next_form (g := g) z.s c r p
    have all (n : ℕ) (b) (hb : (nextOf g z.s c r p).2.runs[n]? = some b) : ∃ a, z.s.runs[n]? = some a ∧ From a b ∧ (Bare a → Bare b) := by
      rcases runs with e | ⟨a, ha, e | ⟨P, tk, e⟩⟩ <;> rw [e] at hb
      · exact ⟨b, hb, .refl b, id⟩
      · rcases get_set hb with hb | ⟨rfl, rfl⟩
        exacts [⟨b, hb, .refl b, id⟩, ⟨a, ha, from_took a r, fun x => ⟨x.1, nofun⟩⟩]
      · rcases get_set hb with hb | ⟨rfl, rfl⟩
        · exact ⟨b, hb, .refl b, id⟩
        obtain ⟨k, l, w, rfl⟩ := take_wait tk
        exact ⟨a, ha, (from_took a r).trans (from_ended ..), fun x => Bare.ended ⟨x.1, nofun⟩ (x.2 k w r l)⟩
    refine ⟨T, gone, B.zero, fun b hb => ?_, fun b hb t => ?_, fun n k hk b hb t => ?_⟩
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem hb
      obtain ⟨a, ha, fr, -⟩ := all n b hn
      obtain ⟨I, x⟩ := B.seat a (List.mem_of_getElem? ha)
      exact ⟨I, (x.from fr).late rfl⟩
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem hb
      obtain ⟨a, ha, fr, x⟩ := all n b hn
      exact x (B.bare a (List.mem_of_getElem? ha) (fr.testing.1 t))
    · obtain ⟨a, ha, fr, -⟩ := all n b hb
      exact B.short n k (f ▸ hk) a ha (fr.testing.1 t)
  | signs s o π S =>
    refine ⟨T, gone, B.zero, fun b hb => ?_, fun b hb t => ?_, fun n k hk b hb t => ?_⟩
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem hb
      obtain ⟨a, ha, fr⟩ : ∃ a ∈ z.s.runs, From a b :=
        (S.runs n b hn).elim (fun x => ⟨b, List.mem_of_getElem? x, .refl b⟩) fun ⟨a, ha, _, fr⟩ => ⟨a, ha, fr⟩
      obtain ⟨I, x⟩ := B.seat a ha
      exact ⟨I, (x.from fr).late rfl⟩
    · obtain ⟨n, hn⟩ := List.getElem?_of_mem hb
      exact (S.runs n b hn).elim (fun x => B.bare b (List.mem_of_getElem? x) t) fun ⟨a, _, nt, fr⟩ => absurd (fr.testing.1 t) nt
    · rcases S.waits n k hk with x | ⟨b', hb', a, -, nt, fr⟩
      · exact (S.runs n b hb).elim (fun y => B.short n k x b y t) fun ⟨a, _, nt, fr⟩ => nt (fr.testing.1 t)
      · obtain rfl := Option.some.inj (hb.symm.trans hb')
        exact nt (fr.testing.1 t)
  | enter _ c a b κ I e u st P es =>
    obtain ⟨runs, f⟩ := enter_form (g := g) e z.s u
    rw [← es] at runs f
    refine ⟨T, gone, fun y hy => ?_, fun x hx => ?_, fun x hx t => ?_, fun n k hk x hx t => ?_⟩
    · rcases P.first with h | h <;> rw [h.1] at hy
      · exact B.zero y hy
      · exact (List.mem_append.1 hy).elim (B.zero y) fun m => List.mem_singleton.1 m ▸ rfl
    · rcases List.mem_append.1 (runs ▸ hx) with m | m
      · exact let ⟨J, s⟩ := B.seat x m; ⟨J, s.step B.tidy st⟩
      · exact ⟨I, List.mem_singleton.1 m ▸ (P.seat z.s u).from (from_ended ..)⟩
    · rcases List.mem_append.1 (runs ▸ hx) with m | m
      · exact B.bare x m t
      · obtain rfl := List.mem_singleton.1 m
        exact bare_enter e z.s u ((from_ended ..).testing.1 t)
    · obtain ⟨y, hy, -⟩ := B.gone.2 _ (f ▸ hk)
      rw [runs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1] at hx
      exact B.short n k (f ▸ hk) x hx t
theorem Reach.book (h : Reach g z) : Book z := by
  induction h with
  | refl => exact ⟨Stand.tidy_init, ⟨nofun, nofun⟩, nofun, nofun, nofun, nofun⟩
  | tail _ w ih => exact ih.step w
theorem Reach.sane (fit : G.Fit) (h : Reach g z) : z.Sane := by
  induction h with
  | refl => exact Stand.sane_init
  | tail _ w ih =>
    rcases w.steps with ⟨j, m, rfl⟩ | s
    exacts [ih.without m, ih.step fit s]
theorem Reach.step (h : Reach g z) (w : Went g z z') : Reach g z' := h.tail w
/-- Runs with one session number have one session. -/
theorem Book.task (B : Book z) (ha : a ∈ z.s.runs) (hb : b ∈ z.s.runs) (e : b.own.1 = a.own.1) : b.transcript.task = a.transcript.task := by
  obtain ⟨I, x⟩ := B.seat a ha
  obtain ⟨J, y⟩ := B.seat b hb
  rw [x.task, y.task, Option.some.inj (y.id.symm.trans (e ▸ x.id))]
theorem Seat.ok (h : Seat z a I) (T : z.Tidy) : I.1.Ok := by
  let _ := Bad.of z.fallen
  obtain ⟨b, hb, -, -, s⟩ := h.prep
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem T.tidy hb
  exact sid_task s ▸ f.task.1
end MoulinHelped.Adaptive.Rift
