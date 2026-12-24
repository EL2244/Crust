import KeyMoves.Bytes.Proof.Plan
import KeyMoves.Proof.OpenTrack

/-! # Reads of the state, which call no oracle -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {b : Book F} {s s' : State (On T)} {p n m d d' : ℕ} {r r' : KeyMoves.Run (On T)}

/-- The place sits at line `j` of `K` in both states. -/
structure Sits (X : Case F) (s s' : State (On T)) (p : Place) (K : Com (On T)) (j : ℕ) : Prop where
  lt : p < F.n
  gone : (s.place p).gone = false
  gone' : (s'.place p).gone = false
  seat : (s.place p).seat = some (K, j)
  seat' : (s'.place p).seat = some (X.G.com K, j)
/-- Run `n` of the place is alive in both states. -/
structure Lives (X : Case F) (b : Book F) (s s' : State (On T)) (p n : ℕ) (r r' : KeyMoves.Run (On T)) : Prop where
  sits : ∃ K j, X.Sits s s' p K j
  run : (s.place p).runs n = some r
  run' : (s'.place p).runs n = some r'
  rel : X.Run b p r r'
/-- The fields of two related runs. -/
structure Fields (X : Case F) (b : Book F) (r r' : KeyMoves.Run (On T)) : Prop where
  me : r'.me = r.me
  step : r'.step = r.step
  values : r'.point = r.point ∧ r'.mask = r.mask ∧ r'.share = r.share ∧ r'.row = r.row ∧ r'.coin = r.coin ∧ r'.rows = r.rows ∧ r'.opening = r.opening ∧
    r'.offset = r.offset
  disputed : r'.disputed = r.disputed
  opened : r'.opened = r.opened.map fun y => (X.G.com y.1, y.2)
  task : r'.task = r.task.map X.G.task
  sets : r'.sets = r.sets
  others : r'.others = r.others
  invite : X.Stays b (·.invite X.G r.invite) r'.invite
  side : ∀ β, r'.invite.side β = X.G.com (r.invite.side β)
  invited : r'.invite.invited = r.invite.invited
  peers : ∀ l, r'.invite.peers l = r.invite.peers l
  rid : 2 ≤ r.step → X.Name b r.rid r'.rid
  th : 2 ≤ r.step → X.Name b r.th r'.th
  early : r.step < 2 → r'.rid = X.G.H .none ∧ r'.th = X.G.H .none
  list : X.Stays b (·.heard X.G r.list) r'.list
  seals : X.Stays b (·.seals X.G r.seals) r'.seals
  out : ∀ l, Option.Rel (fun a a' => X.Stays b (·.own X.G a) a') (r.out l) (r'.out l)
  got : ∀ l, Option.Rel (fun a a' => X.Stays b (·.came X.G a) a') (r.got l) (r'.got l)
theorem invite_side (b : Book F) (v : Invite (On T)) :
    (∀ β, (b.invite X.G v).side β = X.G.com (v.side β)) ∧ (b.invite X.G v).invited = v.invited ∧ ∀ l, (b.invite X.G v).peers l = v.peers l := by
  cases v
  · exact ⟨fun _ => rfl, rfl, fun _ => rfl⟩
  · exact ⟨fun β => by cases β <;> rfl, rfl, fun _ => rfl⟩
theorem rel_of_map {α β : Type} {φ : Book F → α → β} {x : Option α} {y : Option β} (f : X.Fine b) (h : X.Stays b (fun c => x.map (φ c)) y) :
    Option.Rel (fun a a' => X.Stays b (φ · a) a') x y := by
  have e := h b le_rfl f
  rcases x with _ | a <;> subst e
  exacts [.none, .some fun c l g => Option.some.inj (h c l g)]
theorem Run.fields (h : X.Run b p r r') (f : X.Fine b) : X.Fields b r r' := by
  have e := (h.all b le_rfl f).symm
  have task : r'.task = r.task.map X.G.task := congrArg (·.task) e
  have sets : r'.sets = r.sets := by
    simp only [KeyMoves.Run.sets, task]
    rcases r.task with _ | _ | _ <;> rfl
  have me : r'.me = r.me := congrArg (·.me) e
  have iv : r'.invite = b.invite X.G r.invite := congrArg (·.invite) e
  exact {
    me, task, sets
    step := congrArg (·.step) e
    values := ⟨congrArg (·.point) e, congrArg (·.mask) e, congrArg (·.share) e, congrArg (·.row) e, congrArg (·.coin) e, congrArg (·.rows) e,
      congrArg (·.opening) e, congrArg (·.offset) e⟩
    disputed := congrArg (·.disputed) e
    opened := congrArg (·.opened) e
    others := by simp only [KeyMoves.Run.others, sets, me]
    invite := fun c l g => congrArg (·.invite) (h.all c l g)
    side := iv ▸ (invite_side b _).1
    invited := iv ▸ (invite_side b _).2.1
    peers := iv ▸ (invite_side b _).2.2
    rid := fun h2 c l g => by simpa [Book.run, Nat.not_lt.2 h2] using congrArg (·.rid) (h.all c l g)
    th := fun h2 c l g => by simpa [Book.run, Nat.not_lt.2 h2] using congrArg (·.th) (h.all c l g)
    early := fun h2 => ⟨by simpa [Book.run, h2] using congrArg (·.rid) e, by simpa [Book.run, h2] using congrArg (·.th) e⟩
    list := fun c l g => congrArg (·.list) (h.all c l g)
    seals := fun c l g => congrArg (·.seals) (h.all c l g)
    out := fun l => rel_of_map f fun c le g => congrFun (congrArg (·.out) (h.all c le g)) l
    got := fun l => rel_of_map f fun c le g => congrFun (congrArg (·.got) (h.all c le g)) l }
/-- A step after the task keeps all but the count of steps, the transcript, the hashes of cells and values. -/
theorem Run.next (h : X.Run b p r r') (f : X.Fine b) (h2 : 2 ≤ r.step) {step th th' seals seals' mask share row coin rows opening offset} (hs : 2 ≤ step)
    (h4 : ∀ K kind I, r.invite = .setup K kind I → step ≠ 4) (ht : X.Name b th th') (hl : X.Stays b (·.seals X.G seals) seals') :
    X.Run b p { r with step, th, seals, mask, share, row, coin, rows, opening, offset }
      { r' with step, th := th', seals := seals', mask, share, row, coin, rows, opening, offset } := by
  refine ⟨fun c l g => ?_, fun K kind I e e' => (h4 K kind I e e').elim, h.out⟩
  have e := h.all c l g
  cases r; cases r'
  simp only [Book.run, KeyMoves.Run.mk.injEq, Nat.not_lt.2 h2, Nat.not_lt.2 hs, if_false, ht c l g, hl c l g] at e h2 ⊢
  simp_all
theorem stays_invite_side {v v' : Invite (On T)} (h : X.Stays b (·.invite X.G v) v') (f : X.Fine b) :
    (∀ β, v'.side β = X.G.com (v.side β)) ∧ v'.invited = v.invited ∧ ∀ l, v'.peers l = v.peers l := h b le_rfl f ▸ invite_side b v
theorem rel_eqs {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) :
    Option.Rel (fun a c => x = some a ∧ y = some c ∧ R a c) x y := by
  cases h
  exacts [.some ⟨rfl, rfl, ‹_›⟩, .none]
theorem run_orElse {α : Type} (c d : Code F α) : X.run (c <|> d) u = (X.run c u).1.elim (X.run d (X.run c u).2) fun a => (some a, (X.run c u).2) := by
  unfold run
  rw [show (c <|> d).run = c.run >>= fun o => o.elim d.run fun a => pure (some a) from congrArg (c.run >>= ·) (funext fun o => by cases o <;> rfl),
    serve_seq, solve_bind]
  generalize solve X.ω (Prog.serve (Store.answer X.G) c.run u) = r
  rcases r with ⟨_ | a, v⟩ <;> rfl
theorem Sim.orElse {α β : Type} {c d : Code F α} {o o' : Option β} {R : Store F → α → β → Prop} (h : X.Sim S u c o R)
    (k : ∀ u', X.Next S u u' → X.Sim S u' d o' R) : X.Sim S u (c <|> d) (o.or o') R := fun w good => by
  rw [run_orElse] at good ⊢
  have g : X.Good (X.run c u).2.book := by
    rcases e : (X.run c u).1 with _ | a <;> rw [e] at good
    exacts [good.down (run_le (run_le w.fit.got c).1 _).2, good]
  obtain ⟨w', gr, m⟩ := h w g
  rcases e : (X.run c u).1 with _ | a <;> rw [e] at m good <;> rcases o with _ | b
  · obtain ⟨w'', gr', m'⟩ := k _ ⟨gr, w', ⟨g, w'.fit⟩, m⟩ w' good
    exact ⟨w'', gr.trans gr', m ▸ m'⟩
  exacts [m.elim, m.elim, ⟨w', gr, m⟩]
section
variable (h : X.Rel b s s') (f : X.Fine b)
include h
theorem seat_sim : X.Sim S u (seat s p) (val X.t (s'.seat X.G.D p)) fun _ a c => c = (X.G.com a.1, a.2) ∧ X.Sits s s' p a.1 a.2 := by
  have l := h.place p
  simp only [seat, State.seat, val_bind, val_guard, val_some?]
  refine (Sim.guard (by simp [l.gone])).bind fun _ _ _ _ _ g => Sim.need ?_
  rw [l.seat]
  rcases e : (s.place p).seat with _ | a
  exacts [.none, .some ⟨rfl, g.1.1, g.1.2, g.2.2, e, by simp [l.seat, e]⟩]
theorem member_sim : X.Sim S u (member s p) (val X.t (s'.member X.G.D p)) fun _ a c => c.1 = X.G.com a.1 ∧ c.2.1 = a.2.1 ∧ X.Sits s s' p a.1 a.2.1 ∧
    (s.place p).gen = some a.2.2 ∧ (s'.place p).gen = some c.2.2 ∧ X.Stays b (·.genesis X.G a.2.2) c.2.2 := by
  simp only [member, State.member, val_bind, val_some?, val_pure]
  refine (seat_sim h).bind fun _ a c _ _ g => ?_
  obtain ⟨rfl, g⟩ := g
  exact (Sim.need (rel_eqs (h.place p).gen)).bind fun _ x y _ _ q => .pure ⟨rfl, rfl, g, q⟩
include f
theorem run_sim : X.Sim S u (Bytes.run s p n m) (val X.t (s'.run X.G.D p n m)) fun _ r r' => X.Lives b s s' p n r r' ∧ r.step = m := by
  simp only [Bytes.run, State.run, val_bind, val_some?, val_pure, val_guard]
  refine (seat_sim h).bind fun _ a c _ _ g => (Sim.need (rel_eqs ((h.place p).runs n))).bind fun _ x y _ _ q => ?_
  exact (Sim.guard (by rw [(q.2.2.fields f).step])).bind fun _ _ _ _ _ e => .pure ⟨⟨⟨_, _, g.2⟩, q.1, q.2.1, q.2.2⟩, e.1⟩
theorem run01_sim : X.Sim S u (Bytes.run s p n 0 <|> Bytes.run s p n 1) (val X.t (s'.run X.G.D p n 0 <|> s'.run X.G.D p n 1)) fun _ r r' =>
    X.Lives b s s' p n r r' ∧ r.step ≤ 1 := by
  rw [val_orElse _ (plain_run ..)]
  exact ((run_sim h f).mono fun _ _ _ _ _ q => ⟨q.1, by omega⟩).orElse fun _ _ => (run_sim h f).mono fun _ _ _ _ _ q => ⟨q.1, by omega⟩
theorem rowsRun_sim : X.Sim S u (rowsRun s p n m) (val X.t (s'.rowsRun X.G.D p n m)) fun _ a c => X.Lives b s s' p n a.1 c.1 ∧ a.1.step = m ∧
    a.1.Rows a.2.1 a.2.2 ∧ c.2.1 = X.G.com a.2.1 ∧ c.2.2 = X.G.com a.2.2 ∧ c.1.Rows c.2.1 c.2.2 := by
  simp only [rowsRun, State.rowsRun, val_bind]
  refine (run_sim h f).bind fun _ x y _ _ q => ?_
  have iv := (q.1.rel.fields f).invite b le_rfl f
  rcases e : x.invite with _ | _ <;> rw [e] at iv <;> rw [← iv]
  exacts [Ends.failure, .pure ⟨q.1, q.2, ⟨_, _, _, _, e⟩, rfl, rfl, ⟨_, _, _, _, iv.symm⟩⟩]
theorem rows23_sim : X.Sim S u (rowsRun s p n 2 <|> rowsRun s p n 3) (val X.t (s'.rowsRun X.G.D p n 2 <|> s'.rowsRun X.G.D p n 3)) fun _ a c =>
    X.Lives b s s' p n a.1 c.1 ∧ (a.1.step = 2 ∨ a.1.step = 3) ∧ a.1.Rows a.2.1 a.2.2 ∧ c.2.1 = X.G.com a.2.1 ∧ c.2.2 = X.G.com a.2.2 ∧ c.1.Rows c.2.1 c.2.2 := by
  rw [val_orElse _ (plain_rowsRun ..)]
  exact ((rowsRun_sim h f).mono fun _ _ _ _ _ q => ⟨q.1, .inl q.2.1, q.2.2⟩).orElse fun _ _ => (rowsRun_sim h f).mono fun _ _ _ _ _ q => ⟨q.1, .inr q.2.1, q.2.2⟩
theorem setupRun_sim : X.Sim S u (setupRun s p n m) (val X.t (s'.setupRun X.G.D p n m)) fun _ a c => X.Lives b s s' p n a.1 c.1 ∧ a.1.step = m ∧
    (∃ I, a.1.invite = .setup a.2.1 a.2.2.1 I ∧ c.1.invite = .setup c.2.1 a.2.2.1 I) ∧ c.2 = (X.G.com a.2.1, a.2.2) ∧
    a.2.2.2 = F.design.forest a.2.1 a.2.2.1 a.1.sets.1 := by
  simp only [setupRun, State.setupRun, val_bind]
  refine (run_sim h f).bind fun _ x y _ _ q => ?_
  have iv := (q.1.rel.fields f).invite b le_rfl f
  rcases e : x.invite with _ | _ <;> rw [e] at iv <;> rw [← iv]
  exacts [.pure ⟨q.1, q.2, ⟨_, e, iv.symm⟩, by simp [(q.1.rel.fields f).sets], rfl⟩, Ends.failure]
theorem admitted_sim (e : X.Name b d d') : X.Sim S u (admitted s p d) (val X.t (s'.admitted X.G.D p d')) fun _ a c => (∃ K, X.Sits s s' p K a.2.1) ∧
    (s.place p).setups d = some a.1 ∧ (s'.place p).setups d' = some c.1 ∧ X.Setup b a.2.1 a.1 c.1 ∧ c.2 = a.2 ∧ a.2.2 = F.design.forest a.1.K a.1.kind a.1.L := by
  simp only [admitted, State.admitted, val_bind, val_some?, val_pure, val_guard]
  refine (seat_sim h).bind fun _ a c _ _ g => ?_
  obtain ⟨rfl, g⟩ := g
  refine (Sim.need (rel_eqs ((h.place p).setups.rel d d' e))).bind fun _ x y _ _ q => ?_
  have z : X.Setup b a.2 x y := by simpa [g.seat] using q.2.2
  exact (Sim.guard (by rw [z.admitted])).bind fun _ _ _ _ _ _ => .pure ⟨⟨_, g⟩, q.1, q.2.1, z, by simp [z.K, z.kind, z.L], rfl⟩
theorem seedAt_sim (e : X.Name b d d') {U} : X.Sim S u (seedAt s p d U) (val X.t (s'.seed X.G.D p d' U)) fun _ a c => ∃ K j, X.Sits s s' p K j ∧
    (s.place p).setups d = some a.1 ∧ (s'.place p).setups d' = some c.1 ∧ X.Setup b j a.1 c.1 ∧ c.2 = a.2 ∧ a.2 = F.design.forest a.1.K a.1.kind a.1.L ∧
    U ∈ a.2.family ∧ j ∉ U := by
  simp only [seedAt, State.seed, val_bind, val_pure, val_guard]
  refine (admitted_sim h f e).bind fun _ a c _ _ q => ?_
  obtain ⟨⟨K, g⟩, q1, q2, q3, q4, q5⟩ := q
  exact (Sim.guard (by rw [show c.2.2 = a.2.2 from congrArg (·.2) q4, show c.2.1 = a.2.1 from congrArg (·.1) q4])).bind fun _ _ _ _ _ z => .pure ⟨K, _, g, q1, q2, q3, congrArg (·.2) q4, q5, z.1⟩
end

end Case

section Veil
variable (s : State (On T)) (D : Design (On T)) (p n : ℕ) (r : Run (On T))
@[simp] theorem veil_logs : s.veil.logs = s.logs := rfl
@[simp] theorem veil_runs : (s.veil.place p).runs n = ((s.place p).runs n).map Run.veil := rfl
@[simp] theorem veil_count : (s.veil.place p).count = (s.place p).count := rfl
@[simp] theorem veil_seat : (s.veil.place p).seat = (s.place p).seat := rfl
@[simp] theorem veil_kept : (s.veil.place p).kept = (s.place p).kept := rfl
@[simp] theorem veil_asked : (s.veil.place p).asked = (s.place p).asked := rfl
@[simp] theorem veil_bound : s.veil.bound = s.bound.map fun y => (y.1, 0) := rfl
theorem veil_seat_val (t) : val 0 (s.veil.seat D p) = val t (s.seat D p) := by
  simp only [State.seat, val_bind, val_guard, val_some?]; rfl
theorem veil_member_val (t) : val 0 (s.veil.member D p) = val t (s.member D p) := by
  simp only [State.member, val_bind, val_some?, val_pure, veil_seat_val s D p t]; rfl
@[simp] theorem heed_veil (i x) : heed r.veil i x = heed r i x := rfl
@[simp] theorem givers_veil : givers D r.veil = givers D r := rfl
theorem parts_veil : parts D r.veil = parts D r := by
  simp only [parts, Run.nodeKey_veil]; rfl
end Veil

end KeyMoves.Bytes
