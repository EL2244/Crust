import MoulinUnaided.Carries.Proof.Active.ResharedLater
import MoulinUnaided.Carries.Proof.Played.EngineRelayed
import MoulinUnaided.Carries.Proof.Played.Whole
import MoulinUnaided.Proof.Active.ResharedWhole
/-! # The whole path of the resharing in the open game -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Middle (fetched)
open Moulin.Engine (Crs Piece)
open EngineWire.Played (PlaysC EndsC top sessionC nonces)
open IdealSigner (Oracle)
open MoulinUnaided.Active.Reshared
open MoulinUnaided.OneKey.Played (On On.pure On.bind On.map On.draw bad level com walk_baseC walk_draws)
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each sessionC
variable {T : Tools G₅} {σ : Streams T} {α β : Type}

theorem can_sessionC {p : EngineWire.Played.Player (rest caps quad {2} 256).face T.engine α} {ok} (le : ∀ h, ok h → σ.ok h) {s w a w' v e}
    (h : Walk (top σ.g ok ()) (p.serve (EngineWire.linesC T.wider (rules 5) limits s) w) [] (a, w') [(v, e)]) {c : CfgC T} {b live coins f}
    (hc : c.shared.1 = ((s, w), (b, live), coins)) (tk : Takes caps {2} b v.sid (taskOf v.key e.t)) (hf : f ∈ (handed v (Engine.honestPart e)).support) :
    CanC σ (p.via inEngineC) c fun r c' => r = a ∧ c' = { c with shared := (((s, w'), ({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t)
      ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) }, update live v.sid (Live e.t (Layout.unlisted e.told))), coins), c.shared.2) } := by
  generalize e₁ : (({ b.name caps (· ∈ ({2} : Finset ℕ)) v.sid (taskOf v.key e.t) ⟨0, 0, 0, 0, 0, 0, 0⟩ with drawn := update b.drawn v.sid (some f) },
    update live v.sid (Live e.t (Layout.unlisted e.told))), coins) = st₁
  let J (log : List (Entry × Engine.Outputs G₅)) (st : Store quad {2} 256) := (log = [] → st = ((b, live), coins)) ∧ (log = [(v, e)] → st = st₁)
  have inner' {γ : Type} {q : EngineWire.Lines (rest caps quad {2} 256).face T.engine γ} {log x log'} (m : Walk (top σ.g ok ()) q log x log') (st) (j : J log st) :
      ∃ st', J log' st' ∧ Goes σ ((q.serve (onStore caps) st).via fun x => .ask (.inl x) .ret) (x, st') := by
    refine (m.sim (h' := atop (rel σ) fun x st => (onStore caps x st).via fun x => .ask (.inl x) .ret) (I := fun log u => J log u.1)
      (fun y log r log₁ u j m => ?_) (st, ()) j).elim fun u ⟨m', j'⟩ => ⟨u.1, j', by rw [via_serve]; exact m'.serve⟩
    rcases y with (x | ⟨exact, l⟩ | ⟨v', e'⟩) | y
    · exact m.elim
    · obtain ⟨m, rfl⟩ := m
      exact ⟨u, on_goes (On.draw.2 ⟨r, m, .pure _⟩), j⟩
    · obtain ⟨rfl, rfl⟩ := m
      by_cases q : (v', e') :: log = [(v, e)]
      · obtain ⟨q₁, q₂⟩ := List.cons.inj q
        cases q₁
        refine ⟨(st₁, ()), on_goes ?_, nofun, fun _ => rfl⟩
        rw [j.1 q₂, ← e₁]
        exact (congrArg (On σ.tab · _) (if_pos tk)).mpr (On.draw.2 ⟨f, hf, .pure _⟩)
      · obtain ⟨y, hy⟩ : ∃ st', On σ.tab (around caps quad {2} 256 (.enter v' e') u.1) (some (), st') := by
          show ∃ st', On σ.tab (ite _ _ _) _
          split_ifs
          exacts [⟨_, On.draw.2 ⟨_, (PMF.support_nonempty _).some_mem, .pure _⟩⟩, ⟨_, .pure _⟩]
        exact ⟨(y, ()), on_goes hy, nofun, (absurd · q)⟩
    · obtain ⟨m, rfl, rfl⟩ := m
      exact ⟨u, .ask _ () ⟨le _ m, rfl⟩ (.ret _ _), j⟩
  obtain ⟨u, m, st, j, e'⟩ := h.unserve.sim (h' := atop (rel σ) fun y c => (inEngineC y).serve hostC c)
    (I := fun t u => ∃ st, J t.2 st ∧ u.1 = { c with shared := (((s, t.1), st), c.shared.2) }) (fun y t r t₁ u ⟨st, j, e⟩ m => by
      suffices CanC σ (inEngineC y) u.1 fun a c' => a = r ∧ ∃ st, J t₁.2 st ∧ c' = { c with shared := (((s, t₁.1), st), c.shared.2) } by
        obtain ⟨_, c', m', rfl, q⟩ := this; exact ⟨(c', ()), m', q⟩
      rw [e]
      by_cases q : JoinedWhole.isBase caps T.engine y
      · obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases q
        obtain ⟨q₁, q₂⟩ := walk_baseC m
        obtain ⟨rfl, q₃⟩ := Prod.mk.inj q₁
        refine (can_resourceC (r := none) (z' := (((s, t.1), st), c.shared.2)) (.ret _ _)).then ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact ⟨none, _, .draw none (Witness.mem_pure _) (.ret _ _), rfl, st, q₂ ▸ j, by rw [q₃]⟩
      · obtain ⟨st', j', o⟩ := inner' m st j
        refine (can_resourceC (r := some r) (z' := (((s, t₁.1), st'), c.shared.2)) ?_).then ?_
        · show Goes σ (_ <$> Prog.via _ (ite _ _ _)) _
          rw [if_neg q, via_map]
          exact (o.map _).map _
        · rintro _ _ ⟨rfl, rfl⟩
          exact .pure ⟨rfl, st', j', rfl⟩) (c, ()) ⟨_, ⟨fun _ => rfl, nofun⟩, by rw [← hc]⟩
  exact ⟨a, u.1, by rw [serve_via]; exact m.serve, rfl, by rw [e', j.2 rfl]⟩

def startC (T : Tools G₅) (str : Crs G₅) : CfgC T := ⟨⟨(), ({2} : Finset ℕ).toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _),
  ((str, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
theorem game_walkC {str : Crs G₅} (O : str ∈ (Engine.distM 0 Engine.crs).support) (O' : str.W = 0) {p : MovesC T Prop}
    (h : CanC σ p (startC T str) fun a _ => a) : Goes σ (openGame (τ := τ) (boardC caps T limits 5) {2}
      (loggedC fun r _ => pure r) (liftedC fun _ => p)) True := by
  obtain ⟨a, c, m, y⟩ := h
  obtain rfl := eq_true y
  have inn {γ δ : Type} {p : Prog (Ora G₅) (Ora.Ans _) γ} {f : γ → Prog (Ora G₅) (Ora.Ans _) δ} {a b}
      (h : Goes σ (p.via fun x => .ask (.inl x) .ret) a) (h' : Goes σ ((f a).via fun x => .ask (.inl x) .ret) b) :
      Goes σ ((p >>= f).via fun x => .ask (.inl x) .ret) b := by rw [via_bind]; exact Goes.bind h h'
  refine Goes.bind (a := (True, c)) (Goes.bind (a := ((), (startC T str).state, (startC T str).shared)) ?_ ?_) (.ret _ _)
  · refine Walk.map (a := ((), fun _ => (Machine.init, ∅), (startC T str).shared.1)) _ (inn (a := str) (inn (a := str) ?_
      (inn (a := 0) (.draw 0 EngineWire.Witness.matrices_zero (.ret _ _)) ?_)) (.ret _ _))
    · exact Walk.via (walk_draws _ _ O)
    · rw [show (fun j => Engine.nth (0 : EngineWire.Matrices) (G₅.point j - 1)) = str.W by
        rw [O']; funext j; unfold Engine.nth; split_ifs <;> rfl]
      exact .ret _ _
  · show Goes σ (Prog.serve _ (Prog.via _ (Prog.via _ p)) _) _
    rw [via_via, serve_via]; exact m
theorem can_wordC {p : NetC T α} {c v} (h : GetsC σ p c fun a _ => a = v) : CanC σ ((· = some v) <$> p.run) c fun a _ => a :=
  CanC.then (p := p.run) h fun r _ ⟨_, q, q'⟩ => .pure (a := r = some v) (P := fun a _ => a) (q' ▸ q)
theorem TwoC.moved {u c k M l b} (A : TwoC (T := T) u c k M l b) (u' : Rest T) (b') :
    TwoC u' { c with shared := ((u'.1, (b', u'.2.1), u'.2.2), c.shared.2) } k M l b' :=
  let ⟨_, _, _, A, S⟩ := A; ⟨_, _, _, ⟨A.corrupt, A.started, A.state, rfl, A.tame⟩, S⟩
theorem TwoC.shared {u c k M l b} (A : TwoC (T := T) u c k M l b) : c.shared.1 = (u.1, (b, u.2.1), u.2.2) := let ⟨_, _, _, A, _⟩ := A; A.shared
theorem reachesC (hP : PlaysC) {old sid} (N : Names T old sid) (ok₁ : σ.ok (.inr (T.name old), 0, 1)) (ok₂ : σ.ok (.inl (0, old), 0, 1))
    (ok₃ : σ.ok (.inr (T.name sid), 0, 4)) (ok₄ : σ.ok (.inr (T.name sid), 1, 4)) (ok' : ∀ k h, keyFor T k = .inl h → σ.ok h → σ.ok' k) :
    Goes σ (openGame (τ := τ) (boardC caps T limits 5) {2} (loggedC fun r _ => pure r) (liftedC fun _ => relayC T old sid)) True := by
  obtain ⟨str, O, O', ends⟩ : ∃ str : Crs G₅, str ∈ (Engine.distM 0 Engine.crs).support ∧ str.W = 0 ∧
      ∀ t : Job quad {2} 256, t.Ok → EndsC (Engine.scene (rules 5) str t) fun _ _ => True := by
    refine ⟨_, ?_, ?_, fun t ht => EngineWire.Played.ends_laidC 5 quad_ok ht⟩
    exacts [by rw [Engine.lawM_string]; exact Engine.Witness.Small.lone_mem _, rfl]
  obtain ⟨n₀, n₁, odd⟩ := N
  have ne : sid ≠ old := by rintro rfl; cases n₀.symm.trans n₁
  obtain ⟨Idle', i₀, plays⟩ := hP G₅ (rest caps quad {2} 256).face T.engine T.wider (rules 5) limits str
  obtain ⟨a, out, e, w, d, _, -, -, -, hold₁, i₁, len, seed, walk⟩ := plays σ.g σ.ok .init ∅ 0 made 14 _ (setup_ok quad_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 5 by rw [made_set]; decide) rfl (rules_ok 5 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by
      rw [made_set] at hi hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
      rw [n₀] at ok₁; exact ok₁) (ends _ made_ok)
  replace len : w.2.2.1.runs.length = 2 := len.trans (show 0 + _ = 2 by rw [made_set]; decide)
  obtain ⟨a', out', e', w', d', _, -, -, -, hold₂, -, -, -, walk'⟩ := plays σ.g σ.ok w _ _ (moved old) 2 _ (setup_ok quad_ok) (moved_ok old) i₁
    (by rintro (c | c) <;> cases c) (fun _ => ⟨by decide, by decide⟩) (by rw [len, moved_set]; decide) (by
      show Option.map _ (w.2.1.seeded (0, old % 3)) = _
      rw [odd, seed 0 rfl, O']
      exact congrArg some (funext fun j => by unfold Engine.nth; dsimp only; split_ifs <;> rfl)) (rules_ok 5 _ (moved_ok old))
    (Joined.Witness.programs (moved_ok old)).1 (fun i hi j hj l => by
      rw [moved_set] at hi hj
      rw [len]; rw [n₁] at ok₃ ok₄
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 4 ∨ i = 1 ∧ j = 4 := by revert i j; decide
      all_goals simp only [EngineWire.keyOf]
      exacts [by rwa [if_pos (by decide)], by rwa [if_neg (by decide)], by rwa [if_neg (by decide)]]) (ends _ (moved_ok old))
  rw [len] at walk'
  clear plays ends i₀ i₁ seed
  obtain ⟨f, hf⟩ := (handed ⟨old, key, 0, 0⟩ (Engine.honestPart e)).support_nonempty
  obtain ⟨g, hg⟩ := (handed ⟨sid, key, 0, 0⟩ (Engine.honestPart e')).support_nonempty
  have et : e.t = made := hold₁.1
  have et' : e'.t = moved old := hold₂.1
  have A₀ : TwoC ((str, .init), fun _ _ => False, []) (startC T str) 0 (fun _ => .init) (fun _ => .init _) .empty :=
    ⟨fun _ => 0, fun _ => .init, fun _ => .init _, ⟨funext fun i => by simp [Log.Corrupt, startC], fun _ _ _ => by simp [Log.Started, startC],
      fun _ => ⟨rfl, rfl, nofun⟩, rfl, nofun, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  refine game_walkC O O' ?_
  rw [relayC]
  refine can_wordC ?_
  refine GetsC.then (P := fun a c => str = a ∧ startC T str = c)
    ((can_resourceC (r := str) (z' := (startC T str).shared) (.ret _ _)).mono fun _ _ q => ⟨_, q.1, rfl, q.2.symm⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) old (.keygen com) N₀ =
      { Prep.empty with named := update Prep.empty.named old (some (.keygen com, N₀)), count := (1, 0, 0) } := if_pos ⟨rfl, fit_zero, by decide⟩
  refine (can_sessionC (σ := σ) (fun _ => id) (walk (fun _ => ⟨old, key, 0, 0⟩) () []) (c := startC T str) rfl
    (by rw [et, task_made]; exact ⟨rfl, by rw [nm]; simp⟩) hf).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl ?_
  simp only [et, task_made, nm]
  generalize eb : Prep.mk (update Prep.empty.named old (some (.keygen com, N₀))) (1, 0, 0) (update Prep.empty.drawn old (some f)) Prep.empty.fetched = b
  refine (can_dealingC (old := old) (j := 0) (H := fun _ => []) (B := fun | 0 => b | 1 => b.give 0 old false f | _ => (b.give 0 old false f).give 1 old false f)
    (M₁ := fun i => fetched .init old false (f i)) (M₂ := fun i => (fetched .init old false (f i)).store 0 old ⟨⟨key, com⟩, false, 0, dqOf 0 0⟩)
    (A₀.moved ((str, w), _, []) b) (s := .keygen com (.keygen old)) (fun _ h => by cases h) (fun L => ⟨rfl, .inl rfl, ok' _ _ rfl ok₁⟩) (fun L => by simp [OneKey.Played.level])
    (fun _ _ => ⟨rfl, fun _ _ => ⟨id, rfl, rfl, id, fun _ => id⟩⟩) rfl (fun i hi => ?_) fun i ok e y he => ?_).then ?_
  · simp only [Machine.step, Machine.start]
    rcases hi with rfl | rfl <;> exact ⟨_, run_fetch (N := N₀) (g := f) (by subst eb; simp [Prep.may, Prep.give, Prep.empty, Task.S, OneKey.Played.com])
      (by subst eb; simp [Prep.give]) (.of_eq rfl rfl)⟩
  · refine ⟨[.key key], run_passes y he (.of_eq (congrArg (fun p => fixed σ.tab (Prog.serve (own i ok e) p _))
      (if_pos ⟨⟨rfl, rfl, fun _ => by simp⟩, conforms _ _⟩)) ?_)⟩
    simp only [km, Machine.store, Witness.set_set]; rfl
  rintro - c ⟨l, H, A, U, keep, -⟩
  dsimp only at A
  generalize eb' : (b.give 0 old false f).give 1 old false f = b' at A
  replace A : TwoC _ c 1 _ l b' := A
  have nm' : b'.name caps (· ∈ ({2} : Finset ℕ)) sid (mov old) N₀ = { b' with named := update b'.named sid (some (mov old, N₀)), count := (1, 1, 0) } := by
    subst eb' eb
    exact if_pos ⟨by simp [Prep.give, Prep.empty, ne], ⟨fit_zero, Subset.rfl, by decide, fit_one⟩,
      show ((1, 1, 0) : ℕ × ℕ × ℕ) ≤ (1, 1, 0) from le_rfl⟩
  refine (can_sessionC (σ := σ) (fun _ => id) (walk' (fun _ => ⟨sid, key, 0, 0⟩) () []) A.shared
    (by rw [et', task_moved]; exact ⟨by subst eb' eb; simp [Prep.give, Prep.empty, ne], by rw [nm']; simp⟩) hg).lift.then ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .need rfl ?_
  simp only [et', task_moved, nm']
  generalize ed : Prep.mk (update b'.named sid (some (mov old, N₀))) (1, 1, 0) (update b'.drawn sid (some g)) b'.fetched = d
  have fits (L) : Fits σ ⟨sid, mov old, none, L⟩ := ⟨rfl, .inr ⟨rfl, ok' _ _ rfl ok₃, ok' _ _ rfl ok₄⟩, ok' _ _ rfl ok₂⟩
  let held (i : ℕ) := (fetched .init old false (f i)).store 0 old ⟨⟨key, com⟩, false, 0, dqOf 0 0⟩
  refine (can_dealingC (old := old) (j := 16) (B := fun | 0 => d | 1 => d.give 0 sid false g | _ => (d.give 0 sid false g).give 1 sid false g)
    (M₁ := fun i => fetched (held i) sid false (g i)) (M₂ := fun i => (fetched (held i) sid false (g i)).set 1 none)
    (A.moved ((str, w'), _, []) d) (s := .reshare ⟨key, com⟩ next (.reshare sid old {0, 1, 2} false)) (fun _ h => by cases h) fits (fun L => by simp [OneKey.Played.level, ne])
    (fun i hi => ⟨(U i hi).1, (U i hi).2.mono (by decide)⟩) (keep 1 one_ne_zero) (fun i hi => ?_) fun i ok e y he => ?_).then ?_
  · simp only [Machine.step, Machine.start]
    rw [if_pos ⟨_, update_self .., rfl⟩]
    rcases hi with rfl | rfl <;> exact ⟨_, run_fetch (N := N₀) (g := g) (by subst ed eb' eb; simp [Prep.may, Prep.give, Prep.empty, Task.S, ne])
      (by subst ed; simp [Prep.give]) (.of_eq rfl rfl)⟩
  · refine ⟨[], run_passes y he (.of_eq rfl ?_)⟩
    simp only [km, Witness.set_set]; rfl
  rintro ⟨m, m'⟩ c ⟨_, _, ⟨k, M, l, A, -, k₃, M₃, l₃⟩, -, -, E, E'⟩
  replace A : AtC _ c k M l ((d.give 0 sid false g).give 1 sid false g) := A
  refine (can_goC (by decide) A (.inl ⟨_, rfl, (fun _ h => by cases h), k₃.symm, rfl⟩) (.ret _ _) (by rw [M₃]; exact .of_eq rfl rfl) (.ret _ _)).then ?_
  rintro _ c ⟨rfl, A⟩
  refine (can_echoC A (by simp [Path.bump, k₃]) (fits _) rfl E (by rw [update_self, l₃]; rfl) fun e he => by
    rw [update_self]
    simp only [Machine.step, Witness.set_runs]
    refine run_passes trivial he (run_fetch (N := N₀) (g := g) ?_ ?_ (.of_eq rfl rfl))
    all_goals subst ed eb' eb; simp [Prep.may, Prep.give, Prep.empty, Task.receivers, next, ne]).then ?_
  rintro _ c ⟨rfl, l, A, live⟩
  refine (can_echoC A (by simp [Path.bump, k₃]) (fits _) rfl E' live fun e he => by
    rw [update_self]
    simp only [Machine.step, Witness.set_runs]
    exact run_passes trivial he (.of_eq (congrArg (fun p => fixed σ.tab (Prog.serve (own 3 True e) p _)) (if_pos (conforms _ _))) rfl)).mono
    fun _ _ q => q.1
end MoulinUnaided.OneKey.Reshared
