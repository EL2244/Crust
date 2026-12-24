import LedgerRules.SimulationMining
import LedgerRules.PlanUniqueness
import LedgerRules.JoinPlanPost
/-! The simulation proof: every passive, fair play that obeys the world-level conditions follows CoreLeakView.run. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {accts roles}
theorem post_all {m} (h : Pre g w s accts roles τ m v) : Post (symEnv accts roles lt) g w s τ v := by
  have pa := h.pas.1; have st := h.step
  cases m with
  | plan => exact post_plan h
  | join => exact post_join h
  | press => exact post_press h
  | prove => exact post_prove h
  | job => exact post_job h
  | send => exact post_send h
  | agg => exact post_agg h
  | ask => exact post_ask h
  | serve => exact post_serve h
  | mine => exact post_mine h
  | credit => exact post_credit h
  | reveal => exact post_reveal h
  | nop => exact post_nop h
  | part => cases st
  | pressX => obtain ⟨_, _, st⟩ := bind_some st; split at st <;> cases st <;> simp [pasv, World.emit] at pa
  | answer =>
    obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st
    obtain ⟨_, _, st⟩ := bind_some st; cases st; simp [pasv, World.emit] at pa
  | forge =>
    obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st; cases st
    unfold addBlock at pa; split at pa <;> simp [pasv, World.emit] at pa
  | offer => obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st; cases st; simp [pasv, World.emit] at pa
  | deliver => obtain ⟨_, _, st⟩ := bind_some st; cases st; simp [pasv, World.emit] at pa
theorem sim_start : Sim E g (World.start (cD lt P two Kc)) {} [] := by
  refine ⟨⟨⟨rfl, rfl⟩, nofun, fun r _ => by simp [Tab.plan], fun i => by cases i <;> simp [CoreLeakView.ref, Tab.plan, Tab.ref, noteAt, World.plan?, World.start], ⟨.nil, fun _ _ _ _ _ _ a => by simp at a, fun _ m => absurd m List.not_mem_nil⟩, rfl,
    PassiveNames.ok_start, nofun, ⟨.nil, nofun⟩, nofun⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, .nil, nofun⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl, nofun, fun _ _ => by simp [Tab.pack], fun a n e => ?_, [], .nil, .nil⟩, rfl, .nil⟩
  cases a with
  | succ => cases e
  | zero =>
    cases e
    refine ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun j y e => ?_, fun d a e => ?_⟩, Nat.one_pos, rfl⟩
    · cases j <;> cases e; rfl
    · cases d <;> cases e; exact ⟨Nat.one_pos, rfl⟩
theorem back (l : Le w v) (p : pasv v.ev = true ∧ fair .any v = true) : pasv w.ev = true ∧ fair .any w = true := by
  simp only [pasv, fair, fair0, Bool.and_eq_true, List.all_eq_true] at p ⊢
  exact ⟨fun e m => p.1 e (l.ev.subset m), ⟨fun e m => p.2.1.1 e (l.ev.subset m), rfl⟩, fun n m => p.2.2 n (l.nodes.subset m)⟩
theorem fair_any {mde} (f : fair mde v = true) : fair .any v = true := by
  simp only [fair, fair0, Bool.and_eq_true] at f ⊢; exact ⟨⟨f.1.1, rfl⟩, f.2⟩
theorem out_len (x : List Ev) : (CoreLeakView.run g x).t.out.length = x.length := by
  have p : ∀ (s : CoreLeakView.S) k x n e o, (CoreLeakView.put? s k x n e o).t.out.length = s.t.out.length + 1 := fun s k x n e o => by unfold CoreLeakView.put?; split <;> rfl
  have st : ∀ s e, (CoreLeakView.lowerEv g s e).t.out.length = s.t.out.length + 1 := fun s e => by
    cases e <;> simp only [CoreLeakView.lowerEv] <;> (repeat' split) <;> first | rfl | exact p ..
  have : ∀ s : CoreLeakView.S, (x.foldl (CoreLeakView.lowerEv g) s).t.out.length = s.t.out.length + x.length := by
    induction x with | nil => intro; rfl | cons e r ih => intro s; rw [List.foldl_cons, ih, st, List.length_cons]; omega
  simpa [CoreLeakView.run] using this {}
/-- the step that made each pack, from the events (newest first) -/
def tauOf (g : CoreLeakView.Dial) : List Ev → List Nat
  | [] => [] | e :: l => if (CoreLeakView.run g (e :: l).reverse).t.packs.length = (CoreLeakView.run g l.reverse).t.packs.length then tauOf g l else tauOf g l ++ [l.length + 1]
structure Fol (accts : List Acct) (roles : List LedgerRules.Role) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) : Prop where
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  pas : pasv w.ev = true
  agr : CoreLeakView.agrees g w.ev.reverse = true
  sim : Sim (symEnv accts roles lt) g w (CoreLeakView.run g w.ev.reverse) (tauOf g w.ev)
  t : w.t = w.ev.length + 1
/-- The one-world invariant, with any further invariant I that yields Obey and agrees step by step (for example the premise of Obeys). -/
theorem sim_ind (d : DialOk g P) {I : List (Move (cD lt P two Kc)) → World (cD lt P two Kc) → Prop} (i0 : I [] (World.start _))
    (is : ∀ a u τ m v, I a u → run (symEnv accts roles lt) (World.start _) a = some u → Sim (symEnv accts roles lt) g u (CoreLeakView.run g u.ev.reverse) τ →
      Uq (symEnv accts roles lt) u (CoreLeakView.run g u.ev.reverse) → step (symEnv accts roles lt) u m = some v → pasv v.ev = true ∧ fair .any v = true → Le v w →
      (∃ b, ms = a ++ m :: b) → (Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true) ∧ I (a ++ [m]) v)
    (r : run (symEnv accts roles lt) (World.start _) ms = some w) (p : pasv w.ev = true ∧ fair .any w = true) : Fol accts roles g w := by
  have : ∀ b a u, ms = a ++ b → run (symEnv accts roles lt) (World.start _) a = some u → run (symEnv accts roles lt) u b = some w → I a u →
      Fol accts roles g u → Fol accts roles g w := fun b => by
    induction b with
    | nil => intro a u _ _ e _ o; cases e; exact o
    | cons m b ih =>
      intro a u e ra rb i o; obtain ⟨v, st, rb⟩ := LedgerRules.run_cons rb; have sm := o.sim
      have rv : run (symEnv accts roles lt) (World.start _) (a ++ [m]) = some v := by
        unfold run at ra ⊢; rw [List.foldlM_append, ra]; simpa using st
      have le := (run_ok (run_inv rv) rb).1.le; have pv := back le p
      have uq := uq sm.p d ⟨a, ra⟩ o.pas; have k := is a u _ m v i ra sm uq st pv le ⟨b, e⟩
      have po := post_all ⟨d, ⟨a, ra⟩, rfl, sm, uq, st, pv, k.1⟩; have sv := sim_of_post sm po
      obtain ⟨z, ev⟩ : ∃ z, v.ev = z :: u.ev ∧ v.t = u.t + 1 := by
        obtain ⟨_, _, _, _, _, _, _, o1, _⟩ := po; have l := congrArg List.length o1
        have t : v.t = u.t + 1 := by rw [sv.k.t.1, sm.k.t.1, l]; rfl
        rw [List.length_cons, out_len, out_len, List.length_reverse, List.length_reverse] at l
        obtain ⟨y, q⟩ := (step_ok (run_inv ra) st).le.ev; rw [← q] at l ⊢
        rcases y with _ | ⟨z, _ | _⟩ <;> simp at l; exact ⟨z, rfl, t⟩; omega
      refine ih (a ++ [m]) v (by simp [e]) rv rb k.2 ⟨⟨_, rv⟩, pv.1, k.1.2, ?_, by rw [ev.2, ev.1, o.t]; rfl⟩
      have : tauOf g v.ev = if v.packs.length = u.packs.length then tauOf g u.ev else tauOf g u.ev ++ [u.t] := by
        rw [← sv.k.len.1, ← sm.k.len.1, o.t, ev.1]; rfl
      exact this ▸ sv
  exact this ms [] _ rfl rfl r i0 ⟨⟨[], rfl⟩, rfl, rfl, sim_start, rfl⟩
theorem sim_run (d : DialOk g P) {ms mde} (r : run (symEnv accts roles lt) (World.start _) ms = some w)
    (p : pasv w.ev = true) (f : fair mde w = true) (o : Obeys (symEnv accts roles lt) g ms) : Fol accts roles g w :=
  sim_ind (I := fun _ _ => True) d trivial (fun a u _ m v _ ra _ _ st _ _ ⟨b, e⟩ => ⟨o a m b u v e ra st, trivial⟩) r ⟨p, fair_any f⟩
#print axioms sim_run
end LedgerRules.Priv.DeliverySim
