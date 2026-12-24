import Block.Played.Proof.Cast
import Block.Played.Proof.Ruled
/-! # The path in the game of `Block.Joined` -/
noncomputable section
namespace Block.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Middle Block.Joined Block.Joined.Path
open IdealSigner (Oracle)
open MoulinBlock.Engine.Witness (Used)
open Block.Witness (table mem_pure mem_then mem_unif mem_lazy mem_true party)
set_option linter.unusedSectionVars false
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs rounds
variable [Params] {Q : Caps}

structure Sits (c : Config (scheme Q)) (k : List (ℕ × ℕ × Command τ)) (l : List (ℕ × ℕ × Note τ)) (m : ℕ → Machine) (s : (Prep × Pair) × Board Block.rounds) : Prop where
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ (i, n, t) ∈ k
  mild : ∀ x ∈ k, Mild x.2.2
  noted : ∀ x ∈ l, c.log.Noted x.1 x.2.1 x.2.2
  state : c.state = m
  shared : c.shared = s
theorem mem_step {live c i n x o l m' s'} (hb : c.log.Corrupt = bad) (hi : ¬ bad i) (ha : (model Q).allows c.log i n x)
    (hn : x.isLeft → ∀ t, ¬ c.log.Started i n t) (ho : Open Q live (.step i n x))
    (h : (((o, l), m'), s') ∈ (lawWith (Middle.real table Q bad i) ((c.state i).step i n x) c.shared).support) :
    (some (o, l), ⟨c.log.add (.step i n x o l), update c.state i m', s'⟩) ∈ (fixed table (gate Q live (model Q).answer (.step i n x) c)).support := by
  rw [show gate Q live (model Q).answer (.step i n x) c = _ from (if_pos ho).trans (if_pos ⟨hb ▸ hi, ha, hn⟩)]
  refine mem_then () ((PMF.mem_support_bind_iff ..).2 ⟨(), mem_pure _, mem_pure _⟩) (mem_then (((o, l), m'), s') (by rw [hb, real_step table Q hi]; exact h) ?_)
  exact (PMF.mem_support_pure_iff ..).2 (by congr!)
theorem Sits.step {live} {c : Config (scheme Q)} {k l₀ m s i n x o l m' s'} (A : Sits c k l₀ m s) (hi : ¬ bad i)
    (hx : ∀ t, x = .inl t → (∀ u, (i, n, u) ∉ k) ∧ Mild t) (h : (((o, l), m'), s') ∈ (lawWith (Middle.real table Q bad i) ((m i).step i n x) s).support) :
    ∃ c', (some (o, l), c') ∈ (fixed table (gate Q live (model Q).answer (.step i n x) c)).support ∧
      Sits c' (x.getLeft?.toList.map (i, n, ·) ++ k) (l.map (i, n, ·) ++ l₀) (update m i m') s' := by
  obtain ⟨a₁, a₂, a₃, a₄, rfl, rfl⟩ := A
  refine ⟨_, mem_step a₁ hi ?_ (fun e t q => ?_) ?_ h, corrupt_add.trans a₁, fun j k t => ?_, fun y hy => ?_, fun y hy => ?_, rfl, rfl⟩
  · refine le_of_eq_of_le (Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)) zero_le
    rintro y ⟨_, _, _, e | ⟨_, _, e⟩⟩
    exacts [(hx _ e).2, a₃ _ ((a₂ ..).1 e)]
  · obtain ⟨u, rfl⟩ := Sum.isLeft_iff.1 e
    exact (hx _ rfl).1 _ ((a₂ ..).1 q)
  · rcases x with (_ | _ | _ | _ | _) | _ <;> first | trivial | exact (hx _ rfl).2.elim
  · rw [started_add, a₂]; cases x <;> simp [or_comm, eq_comm]
  · refine (List.mem_append.1 hy).elim (fun q => ?_) (a₃ y)
    cases x <;> simp at q
    exact q ▸ (hx _ rfl).2
  · refine noted_add.2 ((List.mem_append.1 hy).symm.imp (a₄ y) fun q => ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 q; exact ⟨rfl, rfl, hz⟩
def desk (Q : Caps) (live : Lives) : Desk ((Prep × Pair) × Board Block.rounds) (Config (scheme Q)) where
  H := Middle.real table Q bad
  prep s := s.1.1
  off i y a s := (s.1, (s.2.look bad (.offer i y a)).2)
  Fine U ps s := Clear (ρ := Block.rounds) bad (· ∈ U) ps s.2
  Vowed U i a δ s := Sworn (ρ := Block.rounds) (· ∈ U) i a δ s.2
  h x c := (cue x).serve (gate Q live (model Q).answer) c
  lab := id
  Sits := Sits
  ora _ _ _ := rfl
  less h := ⟨h.1, nofun⟩
  send _ _ _ h := ⟨_, mem_pure _, rfl, h⟩
  passes {_ _ s} i a m h := ⟨(s.1, { s.2 with heads := s.2.heads ++ [.passes a] }), (PMF.mem_support_pure_iff ..).2 (by simp only [Board.act, if_pos (show s.2.leave i = some a ∧ _ from h.2 _ m)]), rfl, h⟩
  fetch {_ _ s} i sid t new N f may old h := ⟨((s.1.1.give i sid new f, s.1.2), s.2), (PMF.mem_support_map_iff ..).2 ⟨(_, _), by
    simp only [Prep.answer, may, old, Option.elim]; exact mem_pure _, rfl⟩, rfl, h⟩
  commit _ _ _ m n h := ⟨_, mem_pure _, rfl, clear_commit m n h⟩
  release {U s i a δ} one h := let ⟨B, e, q⟩ := sworn_release (U' := fun x : ℕ × ℕ => x ∈ Block.rounds.ctx a.1 :: U) one h (neg_add_cancel δ) fun _ u => by simp_all
    ⟨(s.1, B), (PMF.mem_support_pure_iff ..).2 (by rw [e]), rfl, q⟩
  watch _ ne h := ⟨rfl, clear_watch ne h⟩
  step A hi hx h := let ⟨c', q, A⟩ := A.step (live := live) hi hx h
    ⟨c', by rw [cue, serve_map, serve_call, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, q, rfl⟩, A⟩
  offer {c _ _ _ s} i y a A := ⟨{ c with shared := (s.1, (s.2.look bad (.offer i y a)).2) }, by
    rw [cue, serve_map, serve_call, show gate Q live (model Q).answer (.ideal none (.inr (.inr (.offer i y a)))) c = _ from if_pos trivial, ← A.corrupt, ← A.shared]
    simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _, ⟨A.1, A.2, A.3, A.4, A.5, rfl⟩⟩
theorem bare {α : Type} (p : Script α) : (p.via (cue (Q := Q))).Calls isCoin 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> exact .map (.call_zero rfl 0)) (.none _ 0)
theorem leads_later {p : Script Unit} {live g P} (h : (desk Q live).Go p g P) (m w coins) :
    Leads str 4 (((p.via cue).via move : Path.Plays Q four {1, 3} 3 Unit)) (m, w, (g, live), coins) fun _ z => ∃ g', P g' ∧ z = (m, w, (g', live), coins) := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨((), m, w, (r.2, live), coins), ?_, _, h, rfl⟩
  rw [serve_move (bare p), fixed_map', serve_via]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩
theorem join {live} {g : Config (scheme Q)} {k l M s} (A : Sits g k l M s) (new : ∀ u, (2, 3, u) ∉ k) (st : ((M 2).stored 1).isSome) :
    ∃ y g', (some y, g') ∈ (fixed table (gate Q live (model Q).answer (.step 2 3 (.inl (.other (.coin 3 1)))) g)).support ∧ .token () ∈ y.2 ∧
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
    ⟨funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started], nofun, nofun, rfl, rfl⟩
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
theorem positive {win : Goal (scheme Q) Unit} {p : _ → Path.Plays Q four {1, 3} 3 Unit}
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
theorem plays : Plays := fun msg a => positive (makes (moves le_rfl (loads le_rfl le_rfl (by
  rintro _ ⟨m, w, g, live, coins, k, l, M, s, x, rfl, A, lv, k₀, k₅, n₀, n₁, x₁, x₂, x₃, x₄⟩
  obtain ⟨m', s', q⟩ : ∃ m' s', (((none, [.release []]), m'), s') ∈
      (lawWith (Middle.real table ⟨1, 1, 1, 1⟩ bad 2) ((g.state 2).step 2 5 (.inl (.sign (request msg a)))) g.shared).support := by
    rw [A.state, show (M 2).step 2 5 (.inl (.sign (request msg a))) = _ from if_pos ⟨⟨x, x₁, x₂, x₃⟩, by rw [x₄]; exact id⟩, Machine.online]
    erw [x₁]
    exact ⟨_, _, Desk.mem_ask (D := desk _ live) (mem_pure _) (Desk.mem_ask (D := desk _ live) (mem_pure _) (Desk.mem_ask (D := desk _ live) (mem_pure _) (mem_pure _)))⟩
  have q := mem_step (live := live) (x := .inl (.sign (request msg a))) A.corrupt (by simp [bad]) ((Set.encard_le_encard (t := {(3, a)}) (by
    rintro ⟨_, _⟩ ⟨_, _, _, e | ⟨_, _, e⟩⟩
    exacts [by cases e; rfl, (A.mild _ ((A.started ..).1 e)).elim])).trans (by simp)) (fun _ t e => k₅ t ((A.started ..).1 e)) (lv a) q
  refine ⟨((), m, w, (_, live), coins), by
    rw [serve_move (bare _), fixed_map']
    exact (PMF.mem_support_map_iff ..).2 ⟨((), _), by
      rw [serve_via, serve_call, cue, serve_map, serve_call, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, q, rfl⟩, rfl⟩, mem_true ⟨.inr ⟨0, by simp [old], 0, rfl, 0, _,
    started_add.2 (.inl ((A.started ..).2 k₀)), noted_add.2 (.inl (A.noted _ n₀))⟩, noted_add.2 (.inl (A.noted _ n₁)), [], 2, rfl, 5,
    started_add.2 (.inr ⟨rfl, rfl, rfl⟩), noted_add.2 (.inr ⟨rfl, rfl, List.mem_singleton_self _⟩)⟩⟩))))
end Block.Played
