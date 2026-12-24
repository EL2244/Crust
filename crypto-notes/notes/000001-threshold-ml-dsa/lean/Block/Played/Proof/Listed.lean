import Block.Played.Proof.Cast
import Block.Played.Proof.ListedRuled
/-! # The path in the game of `Block.Listed` -/
noncomputable section
namespace Block.Played.Listed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Middle
open Block.Joined (Params Job Lives enrol handed box)
open Block.Joined.Path (fixed_map' fixed_draws pathString_mem)
open Block.Listed Block.Listed.Path
open Block.Requests (τ' lists model' rounds' note run)
open IdealSigner (Oracle)
open MoulinBlock.Engine.Witness (Used)
open Block.Witness (table mem_pure mem_then mem_unif mem_lazy mem_true party)
set_option linter.unusedSectionVars false
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs rounds
variable [Params] {Q : Caps}

abbrev Sh := (Prep × Pair) × Board rounds'
/-- The calls of a step outside the requests, on the larger board. -/
def host (Q : Caps) (i : ℕ) : (c : PCall) → Sh → PMF (PAns c × Sh)
  | .inl (.inl z), s => .pure (table z, s)
  | .inl (.inr y), s => (fixed table ((protocol Q).ideal bad (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr (.send a x), s => .pure ((), s.1, (s.2.act bad i (.send (place a) (x, 0))).2)
  | .inr (.commit a x), s => .pure ((), s.1, (s.2.act bad i (.commit (place a) x)).2)
  | .inr (.release a), s => .pure ((s.2.act bad i (.release (place a))).1, s.1, (s.2.act bad i (.release (place a))).2)
  | .inr (.passes a), s => .pure ((s.2.act bad i (.passes (place a))).1, s.1, (s.2.act bad i (.passes (place a))).2)
  | .inr (.follow n), s => .pure ((), s.1, (s.2.act bad i (.follow n)).2)
theorem host_eq {i} (hi : ¬ bad i) (c : PCall) (s : Sh) :
    fixed table (((Requests.wide c).via (Requests.protocol' Q).route).serve ((lists Q).link bad i) s) = host Q i c s := by
  rcases c with (y | y) | _ | _ | _ | _ | _
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map' ..))
  all_goals
    refine (fixed_bind' ..).trans ((PMF.bind_pure _).trans ?_)
    show PMF.pure (if bad i then _ else _) = _
    rw [if_neg hi]; rfl
structure Sits (c : Config (lists Q)) (k : List (ℕ × ℕ × Command τ)) (l : List (ℕ × ℕ × Note τ)) (m : ℕ → Machine) (s : Sh) : Prop where
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ ∃ u, (i, n, u) ∈ k ∧ input (.inl u) = .inl t
  mild : ∀ x ∈ k, Mild x.2.2
  noted : ∀ x ∈ l, ∀ y ∈ note x.2.2, c.log.Noted x.1 x.2.1 y
  state : ∀ i, c.state i = (m i, fun _ => none)
  shared : c.shared = s
theorem mem_step {live c i n x o l m' s'} (hb : c.log.Corrupt = bad) (hi : ¬ bad i) (ha : (model' Q).allows c.log i n x)
    (hn : x.isLeft → ∀ t, ¬ c.log.Started i n t) (ho : Open Q live (.step i n x))
    (h : (((o, l), m'), s') ∈ (fixed table (((lists Q).step i n x () (c.state i)).serve ((lists Q).link bad i) c.shared)).support) :
    (some (o, l), ⟨c.log.add (.step i n x o l), update c.state i m', s'⟩) ∈ (fixed table (gate Q live (model' Q).answer (.step i n x) c)).support := by
  rw [show gate Q live (model' Q).answer (.step i n x) c = _ from (if_pos ho).trans (if_pos ⟨hb ▸ hi, ha, hn⟩)]
  refine mem_then () ((PMF.mem_support_bind_iff ..).2 ⟨(), mem_pure _, mem_pure _⟩) (mem_then (((o, l), m'), s') (by rw [hb]; exact h) ?_)
  exact (PMF.mem_support_pure_iff ..).2 (by congr!)
theorem no_request {t : Command τ} (h : Mild t) {r} : input (.inl t) ≠ .inl (.sign r) := by cases t <;> first | exact h.elim | exact nofun
theorem Sits.step {live} {c : Config (lists Q)} {k l₀ m s i n x o l m' s'} (A : Sits c k l₀ m s) (hi : ¬ bad i)
    (hx : ∀ t, x = .inl t → (∀ u, (i, n, u) ∉ k) ∧ Mild t) (h : (((o, l), m'), s') ∈ (lawWith (host Q i) ((m i).step i (run n none) x) s).support) :
    ∃ c', (some (o, l.filterMap note), c') ∈ (fixed table (gate Q live (model' Q).answer (.step i n (input x)) c)).support ∧
      Sits c' (x.getLeft?.toList.map (i, n, ·) ++ k) (l.map (i, n, ·) ++ l₀) (update m i m') s' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩ := A
  have kind : (∃ t u, x = .inl t ∧ input x = .inl u ∧ Requests.plain u = some t ∧ ∀ r, u ≠ .sign r) ∨ ∃ y, x = .inr y := by
    rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact .inr ⟨_, rfl⟩ | exact .inl ⟨_, _, rfl, rfl, rfl, nofun⟩ | exact (hx _ rfl).2.elim
  have ne (r) : input x ≠ .inl (.sign r) := by
    rcases kind with ⟨_, _, -, e, -, q⟩ | ⟨_, rfl⟩
    exacts [fun e' => q r (Sum.inl.inj (e.symm.trans e')), nofun]
  refine ⟨_, mem_step (m' := (m', fun _ => none)) (s' := s') a₁ hi ?_ (fun e t q => ?_) ?_ ?_, corrupt_add.trans a₁, fun j k t => ?_, fun y hy => ?_,
    fun y hy z hz => ?_, fun j => ?_, rfl⟩
  · refine le_of_eq_of_le (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)) zero_le
    rintro y ⟨_, _, _, _, -, e | ⟨_, _, e⟩⟩
    exacts [ne _ e, let ⟨u, m, e⟩ := (a₂ ..).1 e; no_request (a₃ _ m) e]
  · rcases kind with ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩
    exacts [let ⟨u, m, _⟩ := (a₂ ..).1 q; (hx _ rfl).1 u m, nomatch e]
  · rcases x with (_ | _ | _ | _ | _) | _ <;> first | trivial | exact (hx _ rfl).2.elim
  · have : Requests.step i n (c.state i) (input x) = Requests.aside i n (c.state i) x := by
      rcases x with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact (hx _ rfl).2.elim
    show _ ∈ (fixed table (Prog.serve _ (Prog.via _ (Requests.step i n (c.state i) (input x))) _)).support
    rw [this, Requests.aside, via_map, serve_map, fixed_map', serve_via, serve_via, fixed_serve, a₅]
    refine (PMF.mem_support_map_iff ..).2 ⟨(((o, l), m'), s'), ?_, rfl⟩
    convert h using 3
    funext y z
    rw [← host_eq hi, serve_via]
  · rw [started_add, a₂]
    rcases kind with ⟨u, v, rfl, e, -⟩ | ⟨_, rfl⟩
    · simp only [Sum.getLeft?, Option.toList, List.map, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun q => q.elim (fun ⟨u, m, e⟩ => ⟨u, .inr m, e⟩) fun ⟨p, q, r⟩ => ⟨u, .inl ⟨p, q, rfl⟩, r⟩,
        fun ⟨u, m, e⟩ => m.elim (fun ⟨p, q, r⟩ => .inr ⟨p, q, r ▸ e⟩) fun m => .inl ⟨u, m, e⟩⟩
    · simp [input]
  · refine (List.mem_append.1 hy).elim (fun q => ?_) (a₃ y)
    cases x <;> simp at q
    exact q ▸ (hx _ rfl).2
  · refine noted_add.2 ((List.mem_append.1 hy).symm.imp (a₄ y · z hz) fun q => ?_)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 q; exact ⟨rfl, rfl, List.mem_filterMap.2 ⟨v, hv, hz⟩⟩
  · by_cases e : j = i
    · subst e; simp
    · simp [e, a₅]
def desk (Q : Caps) (live : Lives) : Desk Sh (Config (lists Q)) where
  H := host Q
  prep s := s.1.1
  off i y a s := (s.1, (s.2.look bad (.offer i (y.map fun y => (place y.1, y.2)) (place a))).2)
  Fine U ps s := Clear (ρ := rounds') bad (· ∈ U) (ps.map fun x => (x.1, place x.2)) s.2
  Vowed U i a δ s := Sworn (ρ := rounds') (· ∈ U) i (place a) δ s.2
  h x c := (cue x).serve (gate Q live (model' Q).answer) c
  lab n := run n none
  Sits := Sits
  ora _ _ _ := rfl
  less h := ⟨h.1, nofun⟩
  send _ _ _ h := ⟨_, mem_pure _, rfl, h⟩
  passes {_ _ s} i a m h := ⟨(s.1, { s.2 with heads := s.2.heads ++ [.passes (place a)] }), (PMF.mem_support_pure_iff ..).2 (by
    simp only [Board.act, if_pos (show s.2.leave i = some (place a) ∧ _ from h.2 _ (List.mem_map_of_mem m))]), rfl, h⟩
  fetch {_ _ s} i sid t new N f may old h := ⟨((s.1.1.give i sid new f, s.1.2), s.2), (PMF.mem_support_map_iff ..).2 ⟨(_, _), by
    simp only [Prep.answer, may, old, Option.elim]; exact mem_pure _, rfl⟩, rfl, h⟩
  commit _ a _ m n h := ⟨_, mem_pure _, rfl, clear_commit (a := place a) m n h⟩
  release {U s i a δ} one h := let ⟨B, e, q⟩ := sworn_release (a := place a) (U' := fun x : ℕ × ℕ => x ∈ Block.rounds.ctx a.1 :: U) one h (neg_add_cancel δ) (fun _ u => by simp_all [place])
    ⟨(s.1, B), (PMF.mem_support_pure_iff ..).2 (by erw [e]), rfl, q⟩
  watch _ ne h := ⟨rfl, clear_watch ne h⟩
  step A hi hx h := let ⟨c', q, A⟩ := A.step (live := live) hi hx h
    ⟨c', by rw [cue, serve_map, serve_call, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, q, rfl⟩, A⟩
  offer {c _ _ _ s} i y a A := ⟨{ c with shared := (s.1, (s.2.look bad (.offer i (y.map fun y => (place y.1, y.2)) (place a))).2) }, by
    rw [cue, serve_map, serve_call, show gate Q live (model' Q).answer (.ideal none (.inr (.inr (.offer i _ _)))) c = _ from if_pos trivial, ← A.corrupt, ← A.shared]
    simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _, ⟨A.1, A.2, A.3, A.4, A.5, rfl⟩⟩
theorem bare {α : Type} (p : Script α) : (p.via (cue (Q := Q))).Calls isCoin 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> exact .map (.call_zero rfl 0)) (.none _ 0)
theorem leads_later {p : Script Unit} {live g P} (h : (desk Q live).Go p g P) (m w coins) :
    Leads str 4 (((p.via cue).via move : Path.Plays Q four {1, 3} 3 Unit)) (m, w, (g, live), coins) fun _ z => ∃ g', P g' ∧ z = (m, w, (g', live), coins) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨((), m, w, (r.2, live), coins), ?_, _, h, rfl⟩
  rw [serve_move (bare p), fixed_map', serve_via]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩
theorem join {live} {g : Config (lists Q)} {k l M s} (A : Sits g k l M s) (new : ∀ u, (2, 3, u) ∉ k) (st : ((M 2).stored 1).isSome) :
    ∃ y g', (some y, g') ∈ (fixed table (gate Q live (model' Q).answer (.step 2 3 (.inl (.other (.inl (.coin 3 1))))) g)).support ∧ .token () ∈ y.2 ∧
      Sits g' ((2, 3, .other (.coin 3 1)) :: k) ((2, 3, .token ()) :: l) M ((s.1.1.join 3, s.1.2), s.2) := by
  obtain ⟨g', q, A⟩ := A.step (live := live) (i := 2) (n := 3) (x := .inl (.other (.coin 3 1))) (o := none) (l := [.token ()]) (m' := M 2)
    (s' := ((s.1.1.join 3, s.1.2), s.2)) (by simp [bad]) (fun _ e => by cases e; exact ⟨new, trivial⟩) (by
      simp only [Machine.step, Machine.start, if_pos st]
      refine (PMF.mem_support_bind_iff ..).2 ⟨((), (s.1.1.join 3, s.1.2), s.2), (PMF.mem_support_map_iff ..).2 ⟨((), s.1.1.join 3, s.1.2), ?_, rfl⟩, mem_pure _⟩
      simp only [Prep.answer, if_pos (show ∃ j ∈ some 2, ¬ bad j from ⟨2, rfl, by simp [bad]⟩)]
      exact mem_pure _)
  exact ⟨_, g', q, List.mem_singleton_self _, by rwa [update_eq_self] at A⟩
abbrev later (p : Script Unit) : Path.Plays Q four {1, 3} 3 Unit := (p.via cue).via move
theorem free {t : Job four {1, 3} 3} (ht : Joined.Layout.kindOf t ≠ .block) (o live) (J : _ → Prop) : Joins (Q := Q) o t live fun _ => J := fun _ _ _ _ h => by
  obtain ⟨_ | _ | _⟩ := t; exacts [h, (ht rfl).elim, h]
theorem entering {g k l M s U sid t n lv f} {live live' : Lives} (A : Sits g k l M s) (c : (desk Q live).Fine U [] s)
    (e : enrol Q false {1, 3} s.1.1 sid t = { s.1.1 with named := update s.1.1.named sid (some (t, zero)), count := n }) :
    (desk Q live').At (entered Q false {1, 3} (g, live) sid t lv f).1 k l M (filed s.1.1 sid t n f) U [] := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩ := A
  exact ⟨_, ⟨a₁, a₂, a₃, a₄, a₅, rfl⟩, congrArg (fun b : Prep => { b with drawn := update g.shared.1.1.drawn sid (some f) }) e, c⟩
def Made (z : ℕ × Under Q four {1, 3} 3) : Prop := ∃ w g live l M U s f, z = (0, w, (g, live), l) ∧ List.length l ≤ 1 ∧ w.runs.length = 1 ∧
  Used w {made} 1 ∧ Sits g [(0, 0, .keygen old.com (.keygen 0))] [(0, 0, .key key)] M s ∧ s.1.1 = prep₁ f ∧ (desk Q live).Fine U [] s ∧
  (M 0).stored 0 = some ⟨old, false, 0, dqOf 0 0⟩ ∧ M 2 = .init ∧ ∀ x ∈ U, x.1 = 0
def Moved (z : ℕ × Under Q four {1, 3} 3) : Prop := ∃ w g live l M U s f f' ks, z = (0, w, (g, live), l) ∧ List.length l ≤ 2 ∧ w.runs.length = 3 ∧
  Used w {moved, made} 2 ∧ Sits g (ks ++ [(0, 0, .keygen old.com (.keygen 0))]) [(2, 1, .key key), (0, 0, .key key)] M s ∧
  s.1.1.join 3 = prep₂ f f' ∧ (desk Q live).Fine U [] s ∧ (M 2).stored 1 = some ⟨new, true, 0, dqOf 0 0⟩ ∧ (M 2).spent = ∅ ∧
  (∀ x ∈ U, x.1 ≤ 1) ∧ ∀ x ∈ ks, x.2.1 = 1
def Ready (z : ℕ × Under Q four {1, 3} 3) : Prop := ∃ m w g live coins k l M s x, z = (m, w, (g, live), coins) ∧ Sits g k l M s ∧ (∀ a, live 3 a) ∧
  (0, 0, .keygen old.com (.keygen 0)) ∈ k ∧ (∀ u, (2, 5, u) ∉ k) ∧ (0, 0, .key key) ∈ l ∧ (2, 1, .key key) ∈ l ∧ (M 2).loaded 3 = some x ∧
  x.hold = new ∧ x.task.S = {2, 3} ∧ (M 2).spent = ∅
variable {α : Type} {last : Path.Plays Q four {1, 3} 3 α} {P : α → _ → Prop}
theorem makes (h : ∀ z, Made z → Leads str 4 last z P) :
    Leads str 4 (do let _ ← session str 0 made ⟨0, key, 0, 0⟩; later making; last) (0, start Q four {1, 3} 3) P := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := cast_made
  refine (leads_session four_ok a₁ a₂ a₃ (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0) ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => by decide)
    (by rw [a₄]; exact show 1 ≤ 4 by decide) ⟨0, key, 0, 0⟩ (coins := []) (show 0 < 3 by decide) nofun (free (t := made) nofun _ _ (· = (start Q four {1, 3} 3).2.1.1)) rfl
    (by rintro _ k rfl; exact takes rfl (enrol₀ k))).then ?_
  rintro _ _ ⟨-, m, w, _, k, f, lv, l, rfl, rfl, q, -, hl, u, hw⟩
  obtain rfl := q nofun
  have A := entering (Q := Q) (g := (start Q four {1, 3} 3).2.1.1) (k := []) (l := []) (M := fun _ => .init) (U := []) (lv := lv) (f := f)
    (live := fun _ _ => False) (live' := update (fun _ _ => False) 0 lv)
    ⟨funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started], nofun, nofun, fun _ => rfl, rfl⟩
    ⟨fun _ _ _ => ⟨id, rfl⟩, nofun⟩ (enrol₀ k)
  refine (leads_later (Desk.go_making (N := zero) (f := f) A (by simp [filed, task_made]) (by simp [filed]) rfl) ..).then ?_
  rintro _ _ ⟨g, ⟨M, U, m₁, m₂, hU, s, A, e, c⟩, rfl⟩
  exact h _ ⟨w, g, _, _, M, U, s, f, rfl, (List.length_append ..).trans_le hl, by rw [hw, a₄]; rfl, by simpa [MoulinBlock.Engine.Task.to] using u, A,
    e.trans (by rw [task_made]; rfl), c, m₁, m₂, hU⟩
theorem moves (h₁ : 1 ≤ Q.resharings) (h : ∀ z, Moved z → Leads str 4 last z P) (z) (hz : Made z) :
    Leads str 4 (do let _ ← session str 1 moved ⟨1, key, 0, 0⟩; later moving; last) z P := by
  obtain ⟨w, g, live, l, M, U, s, f, rfl, hl, hw, u, A, e, c, m₁, m₂, hU⟩ := hz
  obtain ⟨b₁, b₂, b₃, b₄⟩ := cast_moved
  have p : g.shared.1.1 = prep₁ f := by rw [A.shared, e]
  have := leads_session (Q := Q) (n := 4) four_ok b₁ b₂ b₃ u (by simp) (fun _ => by decide) (by rw [b₄, hw]; exact show 3 ≤ 4 by decide) ⟨1, key, 0, 0⟩
    (m := 0) (coins := l) (by omega) nofun (free (t := moved) nofun _ live (· = g)) rfl
    (by rintro _ k rfl; rw [p]; exact takes rfl (enrol₁ h₁ k))
  rw [hw] at this
  refine this.then ?_
  rintro _ _ ⟨-, m, w', _, k, f', lv', l', rfl, rfl, q, -, hl', u, hw'⟩
  obtain rfl := q nofun
  have A := entering (lv := lv') (f := f') (live' := update live 1 lv') A c (e ▸ enrol₁ h₁ k)
  rw [e] at A
  refine (leads_later (Desk.go_moving (N := zero) (f := f') A (by simp) m₁ m₂ hU (by simp [filed, task_moved]) (by simp [filed])
    (by simp [filed, prep₁, Prep.give, Prep.empty])) ..).then ?_
  rintro _ _ ⟨g, ⟨M, U, ks, m₁, m₂, hU, hk, s, A, e, c⟩, rfl⟩
  exact h _ ⟨w', g, _, _, M, U, s, f, f', ks, rfl, by have : l'.length ≤ 1 := hl'; simp; omega, by rw [hw', b₄]; rfl, u, A,
    (congrArg (·.join 3) e).trans (by rw [task_moved]; rfl), c, m₁, m₂, hU, hk⟩
theorem loads (h₁ : 1 ≤ Q.resharings) (h₂ : 1 ≤ Q.blocks) (h : ∀ z, Ready z → Leads str 4 last z P) (z) (hz : Moved z) :
    Leads str 4 (do let _ ← session str 3 drawn ⟨3, key, 0, 0⟩; later loading; last) z P := by
  obtain ⟨w, g, live, l, M, U, s, f, f', ks, rfl, hl, hw, u, A, e, c, m₁, m₂, hU, hk⟩ := hz
  obtain ⟨c₁, c₂, c₃, c₄⟩ := cast_drawn
  have far (n u) (hn : 1 < n) : (2, n, u) ∉ ks ++ [(0, 0, Command.keygen old.com (.keygen 0))] := fun q =>
    (List.mem_append.1 q).elim (fun q => hn.ne' (hk _ q)) (by simp)
  obtain ⟨y, g', q, tk, A'⟩ := join (live := live) A (far 3 · (by decide)) (by rw [m₁]; rfl)
  have p : g'.shared.1.1 = prep₂ f f' := by rw [A'.shared, e]
  let J : ℕ → _ → Prop | 0, x => x = g | _, x => x = g'
  have := leads_session (Q := Q) (n := 4) four_ok c₁ c₂ c₃ u (by simp) nofun (by rw [c₄, hw]; exact le_rfl) ⟨3, key, 0, 0⟩ (m := 0) (coins := l)
    (by omega) (fun _ => ⟨hw.symm, h₂⟩) (J := J) (g := g) (live := live) (fun i j x hi hx => by
      rw [c₄] at hi
      rcases i with _ | i <;> cases hi
      cases hx; rw [hw]; exact ⟨y, g', tk, rfl, q⟩) rfl
    (by rw [c₄]; intro x k e; rw [show x = g' from e, p]; exact takes rfl (enrol₂ h₁ h₂ k))
  rw [hw, c₄] at this
  refine this.then ?_
  rintro _ _ ⟨-, m, w'', x, k, f'', lv'', l'', rfl, hx, -, all, -⟩
  rw [show x = g' from hx]
  have A := entering (lv := lv'') (f := f'') (live := live) (live' := update live 3 lv'') A' c (by dsimp only; rw [e]; exact enrol₂ h₁ h₂ k)
  dsimp only at A
  rw [e] at A
  refine (leads_later (Desk.go_loading (N := zero) (f := f'') (p := k) A (by simpa using fun u => far 4 u (by decide)) m₁ hU
    (by simp [filed, task_drawn]) (by simp [filed]) (by simp [filed, prep₂, prep₁, Prep.give, Prep.join, Prep.empty])) ..).then ?_
  rintro _ _ ⟨g, ⟨M', U, b, x, x₁, x₂, x₃, x₄, s, A, -⟩, rfl⟩
  exact h _ ⟨_, _, _, _, _, _, _, _, _, x, rfl, A, by rw [update_self]; exact all rfl, by simp, by simpa using fun u => far 5 u (by decide),
    by simp, by simp, x₁, x₂, x₃, x₄.trans m₂⟩
theorem positive {win : Goal (lists Q) Unit} {p : _ → Path.Plays Q four {1, 3} 3 Unit}
    (h : Leads str 4 (p str) (0, start Q four {1, 3} 3) fun a t => True ∈ (fixed table (win a t.2.2.1.1)).support) :
    0 < played Q four {1, 3} 3 win 4 fun i => p i.2 := by
  obtain ⟨r, hr, w⟩ := h
  rw [played, chance_judged 4 win _ _ (play_real 4 win _)]
  refine ENNReal.toReal_pos (mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _)
    (mem_then str ?_ (mem_then (r.1, r.2.2) ?_ ?_)) _ nofun) (PMF.apply_ne_top _ _)
  · erw [fixed_draws]; exact pathString_mem (G := box four {1, 3} 3)
  · refine mem_tag (s := str) (n := 4) (y := (r.1, r.2.1)) Prod.fst ?_
    erw [serve_serve_pair, fixed_map']
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)
theorem opens {m : Machine} {x a} (n msg) (x₁ : m.loaded 3 = some x) (x₂ : x.hold = new) (x₃ : x.task.S = {2, 3}) (h : (3, a) ∉ m.spent) :
    ∃ (p : At) (v : _ → Val) (m' : Machine), m'.loaded 3 = some x ∧ m'.spent = insert (3, a) m.spent ∧
      Requests.caught (m.step 2 n (.inl (.sign ⟨new, {2, 3}, msg, .attempt 3 a⟩))) =
        call (Oracle.expandA x.hold.key.1) >>= fun A => pure ([.follow x.run, .send p (v A)], m') := by
  rw [show m.step 2 n (.inl (.sign ⟨new, {2, 3}, msg, .attempt 3 a⟩)) = _ from if_pos ⟨⟨x, x₁, x₂, x₃⟩, h⟩, Machine.online]
  erw [x₁]
  exact ⟨_, _, _, by exact x₁, by rfl, rfl⟩
theorem plays : Plays := fun msg a b ne => positive (makes (moves le_rfl (loads le_rfl le_rfl (by
  rintro _ ⟨m, w, g, live, coins, k, l, M, s, x, rfl, A, lv, k₀, k₅, n₀, n₁, x₁, x₂, x₃, x₄⟩
  obtain ⟨m', s', q, sp⟩ : ∃ m' s', (((none, [.release []]), m'), s') ∈ (fixed table (((lists ⟨1, 1, 2, 1⟩).step 2 5 (.inl (.sign (request msg a b))) ()
      (g.state 2)).serve ((lists _).link bad 2) g.shared)).support ∧ (3, a) ∈ m'.1.spent ∧ (3, b) ∈ m'.1.spent := by
    obtain ⟨p₁, v₁, m₁, l₁, s₁, e₁⟩ := opens (a := a) (run 5 a) msg x₁ x₂ x₃ (by simp [x₄])
    obtain ⟨p₂, v₂, m₂, -, s₂, e₂⟩ := opens (a := b) (run 5 b) msg l₁ x₂ x₃ (by simp [s₁, x₄, ne.symm])
    have hi : ¬ bad 2 := by simp [bad]
    rw [A.state]
    dsimp only
    rw [show Requests.step 2 5 (M 2, fun _ => none) (.inl (.sign (request msg a b))) = _ from dif_pos ⟨by simpa using ne, by simp [x₄]⟩, Requests.round]
    simp only [Requests.turns]
    erw [e₁]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    erw [e₂]
    have ask {α : Type} {y r s s'} {k : _ → Requests.Party' α} {z} (h : (r, s') ∈ (fixed table (((.ask y .ret : Requests.Party' _).via
        (Requests.protocol' ⟨1, 1, 2, 1⟩).route).serve ((lists _).link bad 2) s)).support) (h' : z ∈ (fixed table (((k r).via
        (Requests.protocol' ⟨1, 1, 2, 1⟩).route).serve ((lists _).link bad 2) s')).support) : z ∈ (fixed table (((.ask y k : Requests.Party' _).via
        (Requests.protocol' ⟨1, 1, 2, 1⟩).route).serve ((lists _).link bad 2) s)).support := by
      rw [show (.ask y k : Requests.Party' α) = (.ask y .ret : Requests.Party' _) >>= k from rfl, via_bind, serve_seq]; exact mem_then _ h h'
    have act (y s) : ((s.2.act bad 2 y).1, s.1, (s.2.act bad 2 y).2) ∈ (fixed table (((.ask (.inr y) .ret : Requests.Party' _).via
        (Requests.protocol' ⟨1, 1, 2, 1⟩).route).serve ((lists _).link bad 2) s)).support := by
      erw [fixed_bind', PMF.bind_pure]
      show _ ∈ (PMF.pure (if bad 2 then _ else _)).support
      rw [if_neg hi]; exact mem_pure _
    exact ⟨(m₂, _), _, ask (mem_pure _) (ask (mem_pure _) (ask (act _ _) (ask (act _ _) (mem_pure _)))), by simp [s₂, s₁]⟩
  have q := mem_step (live := live) (x := .inl (.sign (request msg a b))) A.corrupt (by simp [bad]) ((Set.encard_le_encard (t := {(3, a), (3, b)}) (by
    rintro ⟨_, _⟩ ⟨_, _, _, _, m, e | ⟨_, _, e⟩⟩
    · cases e; simpa using m
    · obtain ⟨u, m, e⟩ := (A.started ..).1 e; exact (no_request (A.mild _ m) e).elim)).trans ((Set.encard_insert_le ..).trans (by simp; rfl)))
    (fun _ t e => let ⟨u, m, _⟩ := (A.started ..).1 e; k₅ u m) (fun c _ => lv c) q
  refine Leads.then (P := fun _ z => z = (m, w, (⟨g.log.add (.step 2 5 (.inl (.sign (request msg a b))) none [.release []]), update g.state 2 m', s'⟩, live), coins)) ⟨(_, m, w, (_, live), coins), by
    have := serve_move (s := str) (n := 4) (p := call (Move.step (S := lists ⟨1, 1, 2, 1⟩) 2 5 (.inl (.sign (request msg a b))))) (.call_zero rfl 0) m w live coins g
    rw [via_call] at this
    rw [this, fixed_map', serve_call]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, q, rfl⟩, rfl⟩ ?_
  rintro _ _ rfl
  exact .pure (mem_true ⟨.inr ⟨0, by simp [old, hold, com], 0, rfl, 0, _,
    started_add.2 (.inl ((A.started ..).2 ⟨_, k₀, rfl⟩)), noted_add.2 (.inl (A.noted _ n₀ _ rfl))⟩, ⟨[], 2, rfl, 5,
    started_add.2 (.inr ⟨rfl, rfl, rfl⟩), noted_add.2 (.inr ⟨rfl, rfl, List.mem_singleton_self _⟩)⟩, by simpa using sp⟩)))))
end Block.Played.Listed
