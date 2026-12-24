import RobustTools.Witness.BatchRuns
/-! # Played batches: a run up to ready, and a run that opens -/
noncomputable section
namespace RobustTools.Witness.Batch
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Witness Extra
open SeedEngine.Witness.Small (Z spotsQ)

variable {S : Type} [Fintype S] [Inhabited S] {g : Fn (more S)} {m : (more S).Mem} {s : (more S).Held}
theorem gives (κ a) (P : a.P = {0, 1, 2}) (y y' : (more S).tallies.Entry) (z z' : (more S).Salt) (sum : ∀ c ∈ a.rings, y c + y' c = 0) :
    Gives g κ a (g (.inr (.inl (.root κ ![some (g (.inr (.inl (.commit κ 0 0 default)))), some (g (.inr (.inl (.commit κ 1 y z)))),
      some (g (.inr (.inl (.commit κ 2 y' z')))), none])))) ![(0, default), (y, z), (y', z'), (0, default)] := by
  refine ⟨by congr; funext j; rw [P]; fin_cases j <;> rfl, fun c hc => ?_⟩
  rw [P, sum_three]
  exact (zero_add _).trans (sum c hc)

/-- Both honest preparers have committed under the key, and take their roots. -/
theorem sure_roots {b : Bool} {u : Course W} {a y y' z z'} {Q} (ph : u.phase = if b then .closing else .joining)
    (h₁ : m.runs 1 1 = some u) (h₂ : m.runs 2 1 = some u) (P : a.P = {0, 1, 2}) (sum : ∀ c ∈ a.rings, y c + y' c = 0)
    (e₁ : m.tally.seat (tag b u.view) 1 = some ⟨a, y, z, none, False, False, False⟩)
    (e₂ : m.tally.seat (tag b u.view) 2 = some ⟨a, y', z', none, False, False, False⟩) {o o' : (more S).Answer}
    (d₁ : digest o = g (.inr (.inl (.commit (tag b u.view) 1 y z)))) (d₂ : digest o' = g (.inr (.inl (.commit (tag b u.view) 2 y' z'))))
    (h : ∀ (t : (more S).commits.State) ρ l f f', t.seat (tag b u.view) 1 = some ⟨a, y, z, some ρ, False, False, f⟩ →
      t.seat (tag b u.view) 2 = some ⟨a, y', z', some ρ, False, False, f'⟩ → l 1 = (y, z) → l 2 = (y', z') → Gives g (tag b u.view) a ρ l →
      (∀ κ ≠ tag b u.view, t.seat κ = m.tally.seat κ) → Q (l, { m with tally := t }, s)) :
    Sure g ((roots (tag b u.view) o o').serve (host profile) (m, s)) Q := by
  have k : decide (u.phase = .closing) = b := by cases b <;> simp [ph]
  have ph' : u.phase = .joining ∨ u.phase = .closing := by cases b <;> simp [ph]
  simp only [roots, serve_seq, asks, hashes, serve_call, sure_bind, serve_pure, sure_pure]
  refine sure_root h₁ ph' (k ▸ e₁) ⟨rfl, id⟩ fun f => sure_root h₂ ph' (x := ⟨a, y', z', none, False, False, False⟩)
    (by simp [k, Committing.State.put, e₂]) ⟨rfl, id⟩ fun f' => ?_
  rw [k]
  refine h _ _ _ f f' (by simp [Committing.State.put] <;> rfl) (by simp [Committing.State.put] <;> rfl) rfl rfl ?_ fun κ e => by simp [Committing.State.put, e]
  have := gives (g := g) (tag b u.view) _ P _ _ z z' sum
  rw [← d₁, ← d₂] at this
  exact this

/-- After Join both honest preparers run on one name, have sent round 1 and hold their notes. -/
structure Joined (g : Fn (more S)) (t : W.Table × (more S).Marks) (r : (W.Dg × (more S).Answer × (more S).Answer) × (more S).Mem × (more S).Held) : Prop where
  table : r.2.2.table prog = t.1.mix zero ∧ r.2.2.marks = t.2.mix 0
  runs : ∃ x n, ∀ j, j = 1 ∨ j = 2 → r.2.1.runs j 1 = some ⟨⟨prog, x, fun _ _ => (default, false)⟩, ⟨r.1.1, []⟩, .live, 1, n⟩ ∧
    ∃ a, r.2.2.runs j 1 = some (live x ⟨r.1.1, []⟩ a)
  sum : sent r.1.2.1 + sent r.1.2.2 = t.1.src r.1.1 W.plus
  notes : (∃ y, r.2.1.locks.noted (r.1.1, true) 1 = some (y, digest r.1.2.1) ∧ g (.inr (.inr ((r.1.1, true), 1, y))) = digest r.1.2.1) ∧
    ∃ y, r.2.1.locks.noted (r.1.1, true) 2 = some (y, digest r.1.2.2) ∧ g (.inr (.inr ((r.1.1, true), 2, y))) = digest r.1.2.2
  round : ∃ a h, r.1.2.2 = .round a (some h)
  free : ∀ d j, r.2.1.tally.seat (r.1.1, some d) j = none

theorem fits (x : W.Name) {j : Fin 4} (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) {a} (e : a = some (x j)) (k) :
    Request.Fits (G := W) ⟨prog, x, fun _ _ => (default, false)⟩ j a (0 : Z) k fun _ _ => none :=
  ⟨hj, e, trivial, fun _ l => l.elim, nofun, nofun⟩

theorem honest : ((1 : Fin 4) ∈ prog.preparers ∧ (1 : Fin 4) ∉ W.corrupt) ∧ (2 : Fin 4) ∈ prog.preparers ∧ (2 : Fin 4) ∉ W.corrupt := by simp
theorem put_self {β : Type} (s : W.H → ℕ → β) (i n b) : Setting.put s i n b i n = b := by simp [Setting.put]
theorem one {i : DecidableEq (Fin 4)} : 1 ∈ @SDiff.sdiff _ (@Finset.instSDiff _ i) prog.preparers W.corrupt :=
  (@mem_sdiff _ i ..).2 honest.1
theorem two {i : DecidableEq (Fin 4)} : 2 ∈ @SDiff.sdiff _ (@Finset.instSDiff _ i) prog.preparers W.corrupt :=
  (@mem_sdiff _ i ..).2 honest.2

abbrev req (x : W.Name) : W.Request := ⟨prog, x, fun _ _ => (default, false)⟩
theorem both_live {β : Type} (s : W.H → ℕ → β) (a b) : Setting.put (Setting.put s 1 1 a) 2 1 b 1 1 = a := by simp [Setting.put]

theorem sure_starts {t : W.Table × (more S).Marks} {x : W.Name} (tb : s.table prog = t.1.mix zero ∧ s.marks = t.2.mix 0)
    (c : s.count 1 = 1 ∧ s.count 2 = 1) (y : s.salt 1 = some (x 1) ∧ s.salt 2 = some (x 2)) :
    Sure g (host profile (.inr (.start 1 x (0 : Z))) (.start, s)) fun a => Sure g (host profile (.inr (.start 2 x (0 : Z))) a.2) fun b =>
      named b.1 = named a.1 ∧ Sure g ((roots (named a.1, none) a.1 b.1).serve (host profile) b.2) fun l =>
        Sure g (host profile (.inr (.list 1 1 l.1)) l.2) fun r => Sure g (host profile (.inr (.list 2 1 l.1)) r.2) fun r' =>
          Joined g t ((named a.1, r.1, r'.1), r'.2) := by
  refine sure_start c.1 rfl (fits _ (by decide) y.1 _) (fun _ _ => rfl) ?_
  generalize e : (g (.inl (.name x)) : W.Dg) = rid
  refine sure_commits (L := live x ⟨rid, []⟩ 0) ⟨one, rfl, singleton_nonempty _⟩ (by dsimp only; exact put_self ..) fun z₁ m₁ a₁ k₁ => ?_
  refine sure_start (G := W) (X := profile) (y := req x) (i := 2) c.2 rfl (fits x (j := 2) (by decide) (by simpa using y.2) _) (fun _ _ => rfl) ?_
  rw [e]
  refine sure_commits (L := live x ⟨rid, []⟩ 0) ⟨two, a₁.seats 2 (by decide), singleton_nonempty _⟩ (by dsimp only; exact put_self ..) fun z₂ m₂ a₂ k₂ => ⟨rfl, ?_⟩
  refine sure_roots (b := false) (u := ⟨req x, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩) rfl ((congrFun (a₂.runs 1 (by decide)) 1).trans a₁.run)
    a₂.run rfl ?_ ((a₂.seats 1 (by decide)).trans a₁.seat) a₂.seat rfl rfl fun T ρ l f f' e₁ e₂ l₁ l₂ fit rest => ?_
  · have := entry_sum false t.2 ⟨rid, []⟩ ((live x ⟨rid, []⟩ 0).world (s.table prog)) _ (congrArg (·.src rid) tb.1) nofun
    rwa [← tb.2] at this
  have fresh (j) : m₂.locks.noted (rid, true) j = none := by rw [k₂, k₁]; rfl
  refine sure_join (L := live x ⟨rid, []⟩ 0) ((congrFun (a₂.runs 1 (by decide)) 1).trans a₁.run) rfl e₁ rfl ⟨id, id⟩ l₁ fit honest.1.2 (fresh 1)
    (by dsimp only; exact both_live ..) rfl (last_eq.symm ▸ one_pos) fun s₁ m₃ a₃ n₁ o₁ => ?_
  refine sure_join (L := live x ⟨rid, []⟩ 0) ((congrFun (a₃.runs 2 (by decide)) 1).trans a₂.run) rfl ((a₃.seats 2 (by decide)).trans e₂) rfl
    ⟨id, id⟩ l₂ fit honest.2.2 ((o₁ 2 (by decide)).trans (fresh 2)) (by simp [Setting.put] <;> rfl) rfl (last_eq.symm ▸ one_pos)
    fun s₂ m₄ a₄ n₂ o₂ => ?_
  refine ⟨tb, ⟨x, fun _ => rid, ?_⟩, tb.1 ▸ sent_sum t.1 x rid, ⟨⟨s₁, (o₂ 1 (by decide)).trans n₁, rfl⟩, s₂, n₂, rfl⟩, ⟨_, _, rfl⟩, fun d j => ?_⟩
  · rintro j (rfl | rfl)
    · exact ⟨(congrFun (a₄.runs 1 (by decide)) 1).trans a₃.run, _, by dsimp only; exact both_live ..⟩
    · exact ⟨a₄.run, _, by dsimp only; exact put_self ..⟩
  · have ne : (rid, some d) ≠ tag false ⟨rid, []⟩ := by simp [tag]
    exact congrFun ((a₄.keys _ ne).trans ((a₃.keys _ ne).trans ((rest _ ne).trans ((a₂.keys _ ne).trans (a₁.keys _ ne))))) j

theorem sure_joins (t) (g : Fn (more S)) : Sure g (joins.serve (host profile) (begin t)) (Joined g t) := by
  simp only [joins, serve_seq, asks, serve_call, sure_bind, serve_pure, sure_pure]
  exact sure_fix (sure_draw (by decide) rfl fun y₁ => sure_draw (by decide) rfl fun y₂ =>
    (sure_starts ⟨rfl, rfl⟩ (by simp [begin]) (by simp [digest])).mono fun _ k => k.mono fun _ k => by
      simpa only [if_pos k.1, serve_seq, serve_call, sure_bind, serve_pure, sure_pure] using k.2)

/-- **An honest preparer opens after round 1.** It shows the hidden stream, whose value is the sum of the two honest messages. -/
theorem batchOpens : ∀ r ∈ ((more S).real profile opens).support, ∃ o, r.2 = .opened o ∧ o.src W.plus = some r.1 :=
  real_support fun t g => by
    simp only [opens, serve_seq, asks, serve_call, sure_bind, serve_pure, sure_pure]
    refine (sure_joins t g).mono fun ⟨⟨rid, a, b⟩, m, s⟩ k => ?_
    obtain ⟨x, n, runs⟩ := k.runs
    obtain ⟨h, c, h'⟩ := runs 1 (.inl rfl)
    simp only [serve_seq, serve_call, sure_bind, serve_pure, sure_pure]
    refine sure_open h rfl h' fun _ => ⟨_, rfl, ?_⟩
    rw [k.sum]
    simp only [opened, Extra.without, k.table.1]
    exact (if_neg (by decide)).trans (congrArg some (by simp [Table.mix, Setting.pick, live]))

/-- After the roots of the last tally both honest preparers hold one view, and the list fits. -/
theorem sure_checks {t rid a b} (k : Joined g t ((rid, a, b), m, s)) {Q}
    (h : ∀ x v c₁ c₂ u m' l ρ x₁ x₂, prog.replies v.seen () = sent a + sent b → v.rid = rid → u = (⟨req x, v, .closing, 1,
        ![g (.inr (.inr ((rid, true), 0, default))), digest a, digest b, default]⟩ : Course W) → m'.runs 1 1 = some u → m'.runs 2 1 = some u →
      m'.locks = m.locks → m'.tally.seat (tag true v) 1 = some x₁ → m'.tally.seat (tag true v) 2 = some x₂ →
      (∀ y, y = x₁ ∨ y = x₂ → y.root = some ρ ∧ (¬ y.listed ∧ ¬ y.gone) ∧ Gives g (tag true v) y.frame ρ l) → l 1 = (x₁.m, x₁.salt) →
      l 2 = (x₂.m, x₂.salt) → Q ((sent a + sent b, l), m',
        { s with runs := Setting.put (Setting.put s.runs 1 1 (some (live x v c₁))) 2 1 (some (live x v c₂)) })) :
    Sure g ((checks rid a b).serve (host profile) (m, s)) Q := by
  obtain ⟨x, n, runs⟩ := k.runs
  obtain ⟨h₁, c₁, h₁'⟩ := runs 1 (.inl rfl)
  obtain ⟨h₂, c₂, h₂'⟩ := runs 2 (.inr rfl)
  obtain ⟨⟨s₁, n₁, -⟩, s₂, n₂, -⟩ := k.notes
  have own (j) (y : W.Spot) : prog.owner y ≠ some j := by
    cases y with
    | nbit _ u _ => exact u.2.elim0
    | note _ u => exact u.2.elim0
    | kbit _ u _ => exact u.2.elim0
    | part _ i => exact i.elim0
    | _ => nofun
  have tb := k.table.1
  have mk := k.table.2
  have said (e : W.Str) (d) : prog.replies (View.snoc ⟨rid, []⟩ (prog.keep 1 fun | .prog _ => e.1 | _ => 0) d).seen () = e.1 := by
    simp [Program.replies, Program.reply, Program.when, Program.keep, Program.target, View.snoc, View.seen, Seen.step, Spot.IsBundle]
  dsimp only at h₁ h₂ h₁' h₂' n₁ n₂ tb mk
  simp only [checks, serve_seq, asks, hashes, serve_call, sure_bind, serve_pure, sure_pure]
  refine sure_last h₁ rfl rfl h₁' (by rw [n₁]; rfl) rfl (fun _ => rfl) last_eq.symm rfl (own 1) (fun _ _ => trivial) ?_
  intro d v
  have free := k.free d.1
  refine sure_commits (L := live x v c₁) ⟨one, free 1, singleton_nonempty _⟩ (by dsimp only; exact put_self ..) fun z₁ m₁ a₁ k₁ => ?_
  refine sure_last ((congrFun (a₁.runs 2 (by decide)) 1).trans h₂) rfl rfl (L := live x ⟨rid, []⟩ c₂) (by simp [Setting.put, h₂'])
    (by rw [k₁, n₂]; rfl) rfl (fun _ => rfl) last_eq.symm rfl (own 2) (fun _ _ => trivial)
    (sure_commits (L := live x v c₂) ⟨two, (a₁.seats 2 (by decide)).trans (free 2), singleton_nonempty _⟩
      (by dsimp only; exact put_self ..) fun z₂ m₂ a₂ k₂ => ?_)
  have h₁ := (congrFun (a₂.runs 1 (by decide)) 1).trans a₁.run
  refine sure_roots (b := true) rfl h₁ a₂.run rfl ?_ ((a₂.seats 1 (by decide)).trans a₁.seat) a₂.seat rfl rfl
    fun T ρ l f f' e₁ e₂ l₁ l₂ fit rest => ?_
  · have := entry_sum true t.2 v ((live x v c₂).world (s.table prog)) _ (congrArg (·.src rid) tb) fun _ => (said _ _).trans k.sum
    rwa [← mk] at this
  exact h x v c₁ c₂ _ _ l ρ _ _ (said _ (d.1, prog.coins 1 d.2)) rfl rfl h₁ a₂.run (k₂.trans k₁) e₁ e₂
    (by rintro y (rfl | rfl) <;> exact ⟨rfl, ⟨id, id⟩, fit⟩) l₁ l₂

/-- **An honest batch ends with both honest preparers ready.** They hold one digest and the opened value, and their points of the output
share this value beside the point zero of the corrupt holder. -/
theorem batchPasses : ∀ r ∈ ((more S).real profile passes).support, ∃ a b : W.Result, r.2 = (.result (some a), .result (some b)) ∧
    a.digest = b.digest ∧ a.shown () = r.1 ∧ b.shown () = r.1 ∧ ∃ y, spotsQ.points.Shares (spotsQ.slots.a ()) Set.univ 1 y r.1 ∧ y 0 = 0 ∧
      (a.held () true).map (·.point) = some (y 1) ∧ (b.held () true).map (·.point) = some (y 2) :=
  real_support fun t g => by
    simp only [passes, serve_seq, sure_bind]
    refine (sure_joins t g).mono fun ⟨⟨rid, a, b⟩, m, s⟩ k => ?_
    obtain ⟨⟨s₁, n₁, g₁⟩, s₂, n₂, g₂⟩ := k.notes
    have tb := k.table.1
    simp only [serve_seq, sure_bind]
    refine sure_checks k ?_
    rintro x v c₁ c₂ _ m₂ l ρ x₁ x₂ said rfl rfl h₁ h₂ lk e₁ e₂ fit l₁ l₂
    rw [← lk] at n₁ n₂
    simp only [serve_seq, asks, serve_call, sure_bind, serve_pure, sure_pure]
    obtain ⟨r₁, w₁, f₁⟩ := fit x₁ (.inl rfl)
    obtain ⟨r₂, w₂, f₂⟩ := fit x₂ (.inr rfl)
    refine sure_lock h₁ rfl e₁ r₁ w₁ l₁ f₁ n₁ fun m₃ a₃ k₃ => ?_
    refine sure_lock ((congrFun (a₃.runs 2 (by decide)) 1).trans h₂) rfl ((a₃.seats 2 (by decide)).trans e₂) r₂ w₂ l₂ f₂ (k₃ ▸ n₂)
      fun m₄ a₄ k₄ => ?_
    have pre (j) (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) : g (.inr (.inr ((v.rid, true), j, ![default, s₁, s₂, default] j))) =
        ![g (.inr (.inr ((v.rid, true), 0, default))), digest a, digest b, default] j := by
      fin_cases j
      exacts [rfl, g₁, g₂, absurd hj (by decide)]
    refine sure_ready (L := live x v c₁) ((congrFun (a₄.runs 1 (by decide)) 1).trans a₃.run) rfl (by dsimp only; exact both_live ..) pre ?_
    refine sure_ready (L := live x v c₂) (by simpa [Mem.put, Setting.put] using a₄.run) rfl (by dsimp only; exact put_self ..) pre ?_
    refine ⟨(live x v c₁).result (s.table prog) 1, (live x v c₂).result (s.table prog) 2,
      Prod.ext (congrArg Answer.result (by dsimp only; exact both_live ..)) (congrArg Answer.result (by dsimp only; exact put_self ..)),
      rfl, said, said, spotsQ.points.point (spotsQ.slots.a ()) (Setting.pick (G := W) (t.1.src v.rid W.plus) 0), ?_, point_zero .., ?_, ?_⟩
    · exact (Points.shares_point (spotsQ.slots.slot ()) _ _).congr (fun _ _ => rfl) ((sum_pick _).trans k.sum.symm)
    all_goals exact congrArg some ((wire_eq ..).trans (congrArg (fun u : W.Table => spotsQ.points.point _ (u.src v.rid) _) tb))

/-- With one string, the guess is right. -/
theorem guess_real : ∀ r ∈ ((more Unit).real profile guesses).support, r :=
  real_support fun t g => by
    simp only [guesses, serve_seq, sure_bind]
    refine (sure_joins t g).mono fun ⟨⟨rid, a, b⟩, m, s⟩ k => ?_
    obtain ⟨⟨s₁, n₁, g₁⟩, s₂, -, g₂⟩ := k.notes
    simp only [serve_seq, sure_bind]
    refine sure_checks k ?_
    rintro x v c₁ c₂ _ m₂ l ρ x₁ x₂ - rfl rfl h₁ - lk e₁ - fit l₁ -
    rw [← lk] at n₁
    simp only [serve_seq, asks, serve_call, sure_bind, serve_pure, sure_pure]
    obtain ⟨r₁, w₁, f₁⟩ := fit x₁ (.inl rfl)
    refine sure_lock h₁ rfl e₁ r₁ w₁ l₁ f₁ n₁ fun m₃ a₃ k₃ => ?_
    refine sure_ready (L := live x v c₁) a₃.run rfl (by dsimp only; exact both_live ..) (fun j hj => ?_) ⟨k.round, rfl⟩
    fin_cases j
    exacts [rfl, g₁, g₂, absurd hj (by simp)]

end RobustTools.Witness.Batch
