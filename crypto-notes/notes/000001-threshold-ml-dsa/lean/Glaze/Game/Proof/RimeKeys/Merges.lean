import Glaze.Game.Proof.RimeKeys.MergesSteps
/-! # All processes of a party under one key may share one state -/
noncomputable section
namespace Glaze.Game.RimeKeys.Merging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Plant
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (leaves_bind leaves_all leaves_map leaves_mono leaves_serve)
variable {Γ : Setting} {R : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j i : Party Γ.ρ} {n : Numbers} {Qr run : ℕ} {runs : Party Γ.ρ → ℕ}
  {X : Fin R → Made Γ.ρ} {m : Mach Γ R} {μ : Joint Γ} {g : (z : Hash₃ Γ) → Hashes₃ Γ z} {x : Data Γ.ρ} {id : B32} {P M : (scheme₃ Γ).State}

/-- The machine stopped, or both levels gave one answer and their states fit. -/
def After {α : Type} (a b : α × Mach Γ R) : Prop := a.2.stop ∨ ∃ μ, b = (a.1, up a.2 μ) ∧ Good a.2 μ
variable (test C j n Qr runs X g) in
def Turn (y : Plant.Inner Γ) : Prop := ∀ (m : Mach Γ R) μ, Good m μ → m.Allows C j n Qr runs y →
  Pairs g After (machine test C j n Qr runs 3 X y m) (machine test C j n Qr runs 4 X y (up m μ))
theorem turn_plain {y} (h : Plain y) : Turn test C j n Qr runs X g y := fun m μ G a => by
  rw [machine_of test a, machine_of test ((allows_up y).2 a), before_up, answer_up h, Functor.map_map]
  refine .maps ((answer_keeps h ?_).mono fun r k => k.imp (after_stop ..).mpr fun k =>
    ⟨μ, congrArg _ (after_up ..), G.keeps ((before_keeps y).trans (k.trans (after_keeps h _)))⟩)
  rintro i run x rfl; exact a.2.2.2.2.2.1 x rfl

/-! ## A load -/
theorem reads_keep {k : ℕ} (f : Fin k → Party Γ.ρ) (salt) (m : Mach Γ R) :
    Leaves (fun r => Keeps m r.2 ∧ ∀ l, r.2.board.keys (salt, min i (f l), max i (f l)) = some (r.1 l))
      ((each (M := Prog (Party Γ.ρ) fun _ => B32) k fun l => call (f l)).serve (fun l m => m.ask C (some i) (.key salt l)) m) := by
  induction k generalizing m with
  | zero => exact ⟨.refl m, fun l => l.elim0⟩
  | succ k ih =>
    simp only [each_succ, serve_seq, serve_call, serve_pure]
    exact leaves_bind (key_keeps i salt (f 0)) fun r a => leaves_bind (ih (fun l => f l.succ) r.2) fun r' b =>
      ⟨a.1.trans b.1, fun l => Fin.cases (b.1.keys _ _ a.2) b.2 l⟩
theorem turn_load : Turn test C j n Qr runs X g (.act i run (.load x)) := fun m μ G a => by
  obtain ⟨s, box⟩ := Option.ne_none_iff_exists'.1 a.2.2.1
  rw [machine_of test a, machine_of test ((allows_up _).2 a)]
  simp only [Plant.answer, Mach.before, Nat.reduceLeDiff, le_refl, if_true, if_false, _root_.map_bind, map_pure]
  rw [← serve_abs (up · μ) (h := fun l m => m.ask C (some i) (.key x.salt l)) fun l m => (ask_up _ (.key x.salt l)).symm, _root_.bind_map_left,
    bind_pure_comp, bind_pure_comp]
  refine .maps ((Sure.of_leaves (reads_keep _root_.id x.salt m)).mono fun r k => .inr ⟨_, rfl, ?_⟩)
  have := (G.keeps k.1).load (p := process run) (k.1.boxes _ _ box) k.2
  simpa only [Mach.after, up, k.1.boxes _ _ box, Option.getD_some] using this

/-! ## A step of a session -/
variable (C i x) in
def hostOn : (y : Hash₃ Γ ⊕ Ask₃ Γ) → Mach Γ R → OnHash Γ (Two (Hashes₃ Γ) (fun y : Ask₃ Γ => y.1.Ans) y × Mach Γ R)
  | .inl y, m => (·, m) <$> call y | .inr y, m => m.ask C (some i) (.coins x y)
theorem stepOn_eq (y z) : m.stepOn C i run x y z = ((scheme₃ Γ).step i run y () z).serve (hostOn C i x) m :=
  congrArg (Prog.serve · _ m) (funext₂ fun y _ => by cases y <;> rfl)
theorem stepOn_up (y z) : (up m μ).stepOn C i run x y z = (fun r => (r.1, up r.2 μ)) <$> m.stepOn C i run x y z := by
  rw [stepOn_eq, stepOn_eq]
  exact (serve_abs (up · μ) (fun y m => by cases y; exacts [Functor.map_map .., (ask_up _ (.coins x _)).symm]) _ m).symm
theorem host_keeps (y) {m' : Mach Γ R} (k : Keeps m m') : Sure g (fun r => Keeps m r.2) (hostOn C i x y m') := by
  cases y; exacts [.of_leaves (leaves_any _ fun _ => k), (ask_keeps _ (.coins x _)).mono fun _ => k.trans]
theorem take_cases (S B) : Sure g (fun r => r = (none, m) ∨ ¬ Taken m.board i x id ∧ Taken r.2.board i x id ∧ Keeps m r.2)
    (hostOn C i x (.inr ⟨.take id S B, rfl⟩) m) := by
  refine ((host_keeps (.inr ⟨.take id S B, rfl⟩) (.refl m)).and (P' := fun r => r = (none, m) ∨ ¬ Taken m.board i x id ∧ Taken r.2.board i x id) ?_).mono
    fun r a => a.2.imp_right fun b => ⟨b.1, b.2, a.1⟩
  rw [hostOn, ask_coins]; split
  swap; · exact (Sure.sample _).map fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl rfl
  refine (Sure.sample _).map fun r hr => ?_
  simp only [ideal₂] at hr
  rcases e : (m.board.coins x).coins id with _ | c <;> rw [e] at hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl (by simp only [update_eq_self])
  dsimp only at hr; split at hr
  · next t =>
    obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    refine .inr ⟨fun ⟨c', a, b⟩ => ?_, ?_⟩
    · cases e.symm.trans a; exact t.2.2.2 b
    · simp only [Taken, update_self]; exact ⟨_, rfl, mem_insert_self ..⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inl (by simp only [update_eq_self])
/-- A request for a pool changes nothing, or it takes the coins. -/
theorem join_cases (S B os) (s) : Sure g (fun r => r = ((refusal, s), m) ∨ ¬ Taken m.board i x id ∧ Taken r.2.board i x id)
    (m.stepOn C i run x (.inr (.pool1 id S B, os)) s) := by
  rw [stepOn_eq]
  rcases join_split (i := i) (run := run) (id := id) S B os s with e | ⟨k, e, e'⟩ <;> rw [e]
  · exact .pure (.inl rfl)
  rw [serve_seq, serve_call]
  refine (take_cases S B).bind ?_
  rintro r (rfl | ⟨a, b, -⟩)
  · rw [e']; exact .pure (.inl rfl)
  · exact (Sure.serve (J := Keeps r.2) (fun y _ _ k => host_keeps y k) (Sess.Runs.all _) (.refl _)).mono fun _ k => .inr ⟨a, k.2.taken _ _ _ b⟩
theorem quiet_pinned {z os} (h : Still (loc P (poolOf z))) (ne : ¬ IsJoin z) : Sure g (· = ((refusal, P), m)) (m.stepOn C i run x (.inr (z, os)) P) := by
  rw [stepOn_eq]
  refine (Sure.serve (J := (· = m)) (fun y _ ok e => ?_) (step_quiet h ne os) rfl).mono fun r a => Prod.ext a.1 a.2
  cases y; exacts [.of_leaves (leaves_any _ fun _ => e), ok.elim]
theorem step_sure (z os s) : Sure g (fun r => fix r.1.2 = fix s ∧ Keeps m r.2) (m.stepOn C i run x (.inr (z, os)) s) := by
  rw [stepOn_eq]; exact Sure.serve (fun y _ _ k => host_keeps y k) (step_fixed i z os s) (.refl m)
theorem stepOn_graft {z os} (f : fix P = fix M) (a : appr P run = appr M run) (l : loc P (poolOf z) = loc M (poolOf z)) :
    m.stepOn C i run x (.inr (z, os)) P = (fun r => ((r.1.1, graft (poolOf z) run P r.1.2), r.2)) <$> m.stepOn C i run x (.inr (z, os)) M := by
  rw [stepOn_eq, stepOn_eq, ← graft_self f a l, step_graft i z os rfl, serve_map, graft_self f a l]
/-- The holders after a step with the input `y` and the reply `o`. -/
def holderAfter (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) (y) (o : (scheme₃ Γ).Out) := (m.after (.act i run (.session x y)) (some o)).holder
theorem holder_join (S B os o) : holderAfter m i run x (.inr (.pool1 id S B, os)) o = update m.holder (i, x, id) (some (process run)) ∨
    holderAfter m i run x (.inr (.pool1 id S B, os)) o = m.holder ∧ ¬ ∃ l o', o = (.line l, o') := by
  obtain ⟨o, o'⟩ := o
  cases o <;> first | exact .inl rfl | exact .inr ⟨rfl, nofun⟩
theorem holder_other {z os} (ne : ¬ IsJoin z) (o) : holderAfter m i run x (.inr (z, os)) o = m.holder := by
  cases z <;> first | rfl | exact absurd trivial ne
theorem holder_refused (y) : holderAfter m i run x y refusal.1 = m.holder := by
  rcases y with _ | ⟨z, os⟩; · rfl
  cases z <;> rfl
abbrev Stepped (Γ : Setting) (R : ℕ) := (((scheme₃ Γ).Out × List (Note (types Γ))) × (scheme₃ Γ).State) × Mach Γ R
/-- The results of the two levels, from the result of the step. -/
def low (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) (r : Stepped Γ R) : Option (scheme₃ Γ).Out × Mach Γ R :=
  (some r.1.1.1, { r.2 with states := update r.2.states (i, x, process run) (some r.1.2) }.after (.act i run (.session x y)) (some r.1.1.1))
def high (i : Party Γ.ρ) (run : ℕ) (x : Data Γ.ρ) (μ : Joint Γ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) (r : Stepped Γ R) :
    Option (scheme₃ Γ).Out × Mach Γ R :=
  (some r.1.1.1, up (r.2.after (.act i run (.session x y)) (some r.1.1.1)) (update μ (i, x) (some r.1.2)))
section
variable (hP : m.states (i, x, process run) = some P) (hM : μ (i, x) = some M) (G : Good m μ)
include hP hM G
theorem after_refused (y) : After (low i run x y ((refusal, P), m)) (high i run x μ y ((refusal, M), m)) := by
  refine .inr ⟨_, rfl, ?_⟩
  simp only [low, ← hP, ← hM, update_eq_self]
  exact G.keeps { Keeps.refl m with holder := holder_refused y }
theorem after_graft (f : Fit m i x (process run) P M) {y o a} {m' : Mach Γ R} (k : Keeps m m') (fa : fix a = fix M)
    (off : ∀ z, z ≠ (i, x, id) → holderAfter m' i run x y o.1 z = m'.holder z)
    (own : ∀ q ≠ process run, holderAfter m' i run x y o.1 (i, x, id) ≠ some q ∧ m'.holder (i, x, id) ≠ some q)
    (tk : Taken m'.board i x id ∨ loc a id = blank ∧ holderAfter m' i run x y o.1 (i, x, id) = none)
    (st : holderAfter m' i run x y o.1 (i, x, id) ≠ some (process run) → Still (loc a id)) :
    After (low i run x y ((o, graft id run P a), m')) (high i run x μ y ((o, graft id run M a), m')) := by
  refine .inr ⟨_, rfl, (G.keeps k).put (k.states ▸ hP) hM (· = id) fa fa (fun run' => ?_) (fun id' e => ⟨loc_off e, loc_off e, off _ (by simp [e])⟩)
    (by rintro _ rfl; rw [loc_on, loc_on]; exact ⟨rfl, own, tk, st⟩) fun l y id' e => off _ fun c => e (by cases c; rfl)⟩
  by_cases c : run' = run
  · subst c; exact ⟨fun _ => appr_on.trans appr_on.symm, fun e => (e rfl).elim⟩
  · rw [appr_off c, appr_off c]; exact ⟨f.appr run', fun _ => rfl⟩
theorem pass_pairs (f : Fit m i x (process run) P M) {y} (cmd : y.isLeft → y matches .inl (.sign _)) (pass : m.Passes i run x y) :
    Pairs g After (low i run x y <$> m.stepOn C i run x y P) (high i run x μ y <$> m.stepOn C i run x y M) := by
  rcases y with t | ⟨z, os⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = .sign r := by cases t <;> first | exact ⟨_, rfl⟩ | cases cmd rfl
    rw [stepOn_eq, stepOn_eq, step_sign, step_sign, show P.1.1.1 = M.1.1.1 from congrArg (·.1) f.fix]
    refine .pinned (.pure rfl) (.pure rfl) ?_
    split
    swap; · exact after_refused hP hM G _
    refine .inr ⟨_, rfl, G.put hP hM (fun _ => False) f.fix rfl (fun run' => ?_) (fun _ _ => ⟨rfl, rfl, rfl⟩) nofun fun _ _ _ _ => rfl⟩
    simp only [appr, approve, update_apply]
    exact ⟨fun e => by split; exacts [rfl, f.appr run' e], fun e => if_neg fun c : run' = run => e (congrArg process c)⟩
  have both (l : loc P (poolOf z) = loc M (poolOf z)) (h : Sure g (fun r => After (low i run x (.inr (z, os)) ((r.1.1, graft (poolOf z) run P r.1.2), r.2))
      (high i run x μ (.inr (z, os)) ((r.1.1, graft (poolOf z) run M r.1.2), r.2))) (m.stepOn C i run x (.inr (z, os)) M)) :
      Pairs g After (low i run x (.inr (z, os)) <$> m.stepOn C i run x (.inr (z, os)) P) (high i run x μ (.inr (z, os)) <$> m.stepOn C i run x (.inr (z, os)) M) := by
    rw [stepOn_graft f.fix (f.appr run rfl) l, Functor.map_map]
    conv => enter [4]; rw [stepOn_graft (P := M) rfl rfl rfl, Functor.map_map]
    exact .maps h
  by_cases jn : IsJoin z
  swap
  · have e : m.holder (i, x, poolOf z) = some (process run) := by cases z <;> first | exact pass | exact absurd trivial jn
    refine both (f.held _ e) ((step_sure z os M).mono fun r k => after_graft hP hM G f k.2 k.1 ?_ ?_ ?_ ?_) <;> rw [holder_other jn]
    · exact fun _ _ => rfl
    · rw [k.2.holder, e]; exact fun q c => ⟨fun d => c (Option.some.inj d).symm, fun d => c (Option.some.inj d).symm⟩
    · exact .inl (k.2.taken _ _ _ (G.holder _ _ _ _ e).2)
    · exact fun c => (c (k.2.holder ▸ e)).elim
  obtain ⟨id, S, B, rfl⟩ : ∃ id S B, z = .pool1 id S B := by cases z <;> first | exact ⟨_, _, _, rfl⟩ | cases jn
  by_cases tk : Taken m.board i x id
  · exact .pinned ((join_cases S B os P).map fun r e => by rw [e.resolve_right fun c => c.1 tk])
      ((join_cases S B os M).map fun r e => by rw [e.resolve_right fun c => c.1 tk]) (after_refused hP hM G _)
  have e : m.holder (i, x, id) = none := Option.eq_none_iff_forall_ne_some.2 fun q c => tk (G.holder _ _ _ _ c).2
  have lM : loc M id = blank := ((G.base i x M hM).loc id).resolve_left tk
  have runs : Sure g (fun r => (∃ l o, r.1.1.1 = (.line l, o)) ∨ Still (loc r.1.2 id)) (m.stepOn C i run x (.inr (.pool1 id S B, os)) M) := by
    rw [stepOn_eq]
    exact (Sure.serve (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) (join_runs S B os (lM ▸ still_blank : Still (loc M id))) trivial).mono fun _ => And.left
  refine both (((f.free id (by rw [e]; nofun)).2.resolve_left tk).trans lM.symm)
    ((((step_sure _ os M).and runs).and (join_cases S B os M)).mono fun r ⟨⟨k, q⟩, c⟩ => ?_)
  have e' := k.2.holder ▸ e
  refine after_graft (id := id) hP hM G f k.2 k.1 ?_ ?_ ?_ ?_
  · rcases holder_join (m := r.2) S B os r.1.1.1 with h | h
    exacts [fun z c => by rw [h, update_of_ne c], fun _ _ => by rw [h.1]]
  · rcases holder_join (m := r.2) S B os r.1.1.1 with h | h
    · rw [h, update_self, e']; exact fun q c => ⟨fun d => c (Option.some.inj d).symm, nofun⟩
    · rw [h.1, e']; exact fun _ _ => ⟨nofun, nofun⟩
  · rcases c with rfl | c
    exacts [.inr ⟨lM, (congrFun (holder_refused _) _).trans e⟩, .inl c.2]
  · rcases holder_join (m := r.2) S B os r.1.1.1 with h | h
    exacts [fun c => (c (by rw [h, update_self])).elim, fun _ => q.resolve_left h.2]
end
theorem turn_session (y) : Turn test C j n Qr runs X g (.act i run (.session x y)) := fun m μ G a => by
  rw [machine_of test a, machine_of test ((allows_up _).2 a), show (up m μ).before j (.act i run (.session x y)) = up m μ from rfl,
    show m.before j (.act i run (.session x y)) = m from rfl]
  simp only [Plant.answer, Nat.reduceLeDiff, le_refl, if_true, if_false, show (up m μ).loaded = m.loaded from rfl]
  rcases hP : m.states (i, x, process run) with _ | P
  · rw [if_neg fun c => (G.loaded _).1 c hP]
    exact .pinned (.pure rfl) (.pure rfl) (.inr ⟨μ, rfl, G⟩)
  have on' : (i, x, process run) ∈ m.loaded := (G.loaded _).2 (by rw [hP]; nofun)
  obtain ⟨M, hM, f⟩ := G.tie _ _ _ _ hP
  rw [if_pos on', show (up m μ).merged (i, x) = some M from hM, Option.elim_some, Option.elim_some, Functor.map_map]
  by_cases pass : m.Passes i run x y
  · rw [if_pos (show (up m μ).Passes i run x y from by rcases y with _ | ⟨z, _⟩; exacts [trivial, by cases z <;> exact pass]), stepOn_up,
      Functor.map_map, Functor.map_map]
    exact pass_pairs hP hM G f (fun l => ((a.2 on').2 l).2) pass
  · rw [if_neg (show ¬ (up m μ).Passes i run x y from fun c => pass (by rcases y with _ | ⟨z, _⟩; exacts [trivial, by cases z <;> exact c]))]
    rcases y with _ | ⟨z, os⟩; · exact (pass trivial).elim
    have jn : ¬ IsJoin z := fun c => pass (by cases z <;> first | trivial | cases c)
    have e : m.holder (i, x, poolOf z) ≠ some (process run) := fun c => pass (by cases z <;> first | exact c | trivial)
    have := after_refused hP hM G (.inr (z, os))
    simp only [high, ← hM, update_eq_self] at this
    exact .pinned ((quiet_pinned (f.free _ e).1 jn).map fun r c => by rw [c]; rfl) (.pure rfl) this
theorem turn (y) : Turn test C j n Qr runs X g y := by
  by_cases h : Plain y
  · exact turn_plain h
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try exact (h trivial).elim
  cases x <;> first | exact (h trivial).elim | exact turn_load | exact turn_session _

theorem run_le {α : Type} {φ : α × Mach Γ R → ℝ≥0∞} (stop : ∀ r, r.2.stop → φ r = 0) (same : ∀ a m μ, φ (a, up m μ) = φ (a, m))
    (D : Prog (Plant.Inner Γ) Plant.Inner.Ans α) (G : Good m μ) :
    mean (fixed g (D.serve (machine test C j n Qr runs 3 X) m)) φ ≤ mean (fixed g (D.serve (machine test C j n Qr runs 4 X) (up m μ))) φ := by
  induction D using Prog.induction_do generalizing m μ with
  | hp a => simp only [serve_pure, fixed_pure, mean_pure, same]; rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, _root_.bind_map_left, fixed_bind, fixed_sample, mean_bind]; exact mean_mono _ fun b _ => ih b G
  | hc y k ih =>
    simp only [serve_seq, serve_call, fixed_bind, mean_bind]
    have zero (r : y.Ans × Mach Γ R) (s : r.2.stop) : mean (fixed g ((k r.1).serve (machine test C j n Qr runs 3 X) r.2)) φ = 0 :=
      le_zero_iff.1 (mean_le _ fun z hz => (stop z (Sure.of_leaves (run_stop X _ s) z hz)).le)
    by_cases a : m.Allows C j n Qr runs y
    · refine turn y m μ G a _ _ ?_
      rintro r _ (s | ⟨μ', rfl, G'⟩)
      exacts [(zero r s).le.trans zero_le, ih r.1 G']
    · exact (mean_le _ fun r hr => (zero r (Sure.of_leaves (machine_stop X y (.inr a)) r hr)).le).trans zero_le
theorem _root_.Glaze.Game.RimeKeys.Plant.merges : Merges := by
  intro Γ test C j n Qr runs D Q _ _ _
  unfold chance
  refine Argument.Host.random_le _ _ _ le_rfl fun g _ => ?_
  rw [add_zero]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [← mean_ind_true, fixed_bind, fixed_sample, mean_bind]
  refine mean_mono _ fun X _ => run_le (m := {}) (μ := fun _ => none) (fun r s => ?_) (fun _ _ _ => rfl) D ⟨by simp, nofun, nofun, nofun⟩
  simp only [fixed_bind, fixed_pure, mean_bind, mean_pure]
  exact le_zero_iff.1 (mean_le _ fun _ _ => (ind_neg fun w => w.2.1 s).le)

end Glaze.Game.RimeKeys.Merging
