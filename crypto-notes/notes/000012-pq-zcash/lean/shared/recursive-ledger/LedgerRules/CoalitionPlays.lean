import LedgerRules.PassiveAssembly
import LedgerRules.HostileObjects
/-! Plays with objects of the coalition. Names (ShN, KX) from PostAnswers.Sim; heights with forged blocks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def hso (l : List Nat) : Option Nat → List Nat | some p => l ++ [l.getD p 0 + 1] | none => l
/-- the parent of the block that a move adds -/
def parBlock (h : Option (Nat × Bool)) (z : LEv) : Option Nat := match h with | some (p, ok) => if ok then some p else none | none => par z
theorem run_h2 (g : CoreLeakView.Dial) : ∀ l : List Ev, let s := CoreLeakView.run g l.reverse; CoreLeakView.agrees g l.reverse = true →
    s.t.nodes.map (·.path.length) = (List.zipWith parBlock (l.map DeliverySim.PostAnswers.hbit) s.t.out).reverse.foldl hso [1]
  | [], _ => rfl
  | e :: l, ag => by
    have p := (run_h g l).1; have q := run_h2 g l
    obtain ⟨z, k, x, a, b, _, c⟩ := step_h g (CoreLeakView.run g l.reverse) e
    have r : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    unfold CoreLeakView.agrees at ag q
    rw [r, b, List.reverse_cons, List.reverse_cons, List.zip_append (by simp [p]), List.all_append, Bool.and_eq_true] at ag
    rw [r, a, List.map_cons, List.zipWith_cons_cons, List.reverse_cons, List.foldl_append, ← q ag.1]
    cases h : honB e
    · obtain ⟨_, p, _, _, _, ok, rfl⟩ : ∃ b p n u v ok, e = .block b p n u v false ok := by
        unfold honB at h; split at h <;> cases h; exact ⟨_, _, _, _, _, _, rfl⟩
      generalize CoreLeakView.run g l.reverse = s
      have : (s.t.node p).path.length = (s.t.nodes.map (·.path.length)).getD p 0 := by
        simp only [Tab.node, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s.t.nodes[p]? <;> rfl
      cases ok
      · rfl
      · show List.map _ (s.t.nodes ++ [_]) = _ ++ [_]
        rw [List.map_append, ← this]; rfl
    · have : DeliverySim.PostAnswers.hbit e = none := by unfold DeliverySim.PostAnswers.hbit; split; cases h; rfl
      rw [this]; exact c h fun _ _ _ _ _ _ e => by subst e; simpa using ag.2
/-- l, l': the events, newest first -/
theorem ht_of2 {g : CoreLeakView.Dial} {l l' : List Ev} (a : CoreLeakView.agrees g l.reverse = true) (b : CoreLeakView.agrees g l'.reverse = true) (h : l.map DeliverySim.PostAnswers.hbit = l'.map DeliverySim.PostAnswers.hbit)
    (p : All2 (fun z z' => par z = par z') (CoreLeakView.run g l.reverse).t.out (CoreLeakView.run g l'.reverse).t.out) :
    (CoreLeakView.run g l.reverse).t.nodes.length = (CoreLeakView.run g l'.reverse).t.nodes.length ∧ ∀ n, CoreLeakView.ht (CoreLeakView.run g l.reverse) n = CoreLeakView.ht (CoreLeakView.run g l'.reverse) n := by
  have u := run_h2 g l a; have v := run_h2 g l' b
  generalize CoreLeakView.run g l.reverse = s at *; generalize CoreLeakView.run g l'.reverse = s' at *
  have : s.t.nodes.map (·.path.length) = s'.t.nodes.map (·.path.length) := by
    rw [u, v, h]; congr 2; generalize l'.map DeliverySim.PostAnswers.hbit = m; generalize s.t.out = x at p; generalize s'.t.out = y at p
    induction p generalizing m with | nil => rfl | cons q _ ih => cases m <;> simp [parBlock, q, ih]
  refine ⟨by simpa using congrArg List.length this, fun n => ?_⟩
  have := congrArg (·[n]?) this; simp only [List.getElem?_map] at this
  unfold CoreLeakView.ht Tab.node; cases p : s.t.nodes[n]? <;> cases q : s'.t.nodes[n]? <;> simp [p, q] at this ⊢; rw [this]
theorem ht_eq2 {g : CoreLeakView.Dial} {l l' : List Ev} {c π0} (k : KK g (CoreLeakView.run g l.reverse) (CoreLeakView.run g l'.reverse) c π0) (ch : .chain ∈ c.C)
    (a : CoreLeakView.agrees g l.reverse = true) (b : CoreLeakView.agrees g l'.reverse = true) (h : l.map DeliverySim.PostAnswers.hbit = l'.map DeliverySim.PostAnswers.hbit) :
    (CoreLeakView.run g l.reverse).t.nodes.length = (CoreLeakView.run g l'.reverse).t.nodes.length ∧ ∀ n, CoreLeakView.ht (CoreLeakView.run g l.reverse) n = CoreLeakView.ht (CoreLeakView.run g l'.reverse) n := by
  have pa : c.on .parent = true := k.x.on.1 ▸ (std_K k.D).2.2.2
  have p : All2 (fun z z' => par z = par z') ((zs _).map (·.1)).reverse ((zs _).map (·.1)).reverse := DeliverySim.all2_rev (MoveVerdicts.map (MoveVerdicts.imp (MoveVerdicts.and (posK k).1 (MoveVerdicts.flip (posK k.symm).1))
    fun _ _ _ _ h => Option.ext fun _ => ⟨par_half (stdK k) pa ch h.1.1, par_half (stdK k) pa ch h.2.1⟩))
  rw [zs_fst k.x, zs_fst k.y, List.reverse_reverse, List.reverse_reverse] at p
  exact ht_of2 a b h p
end LedgerRules.Priv.TallyMatch
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial}
  {w : World (cD lt P two Kc)} {s : CoreLeakView.S}
theorem shn (h : SimP (symEnv accts roles lt) w s) {τ z e d} (a : Show (symEnv accts roles lt) g w s τ z e d) : ShN g s z e := by
  have nb {ns ms} (k : NB w s ns ms) : LfN g s (.notes ns) := (DeliverySim.shn h (.seed (τ := τ) 0 k)).1 _ (.tail _ (.head _))
  have hf {fs} (k : HF w s fs) : LfN g s (.held fs) := held_iff.2 fun f m => let ⟨r, _, c, q⟩ := k f m; ⟨r, cln h c, q⟩
  cases a <;> (try exact DeliverySim.shn h ‹_›) <;>
    simp only [ShN, flat, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, opens, not_false_eq_true]
  case pressX => exact ⟨trivial, _, rfl, rfl⟩
  case answer => trivial
  case credit => trivial
  case offer => exact ⟨nofun, hf ‹_›⟩
  case forgeNo => exact ⟨trivial, rfl, nofun⟩
  case forge => exact ⟨trivial, hf ‹_›, nb ‹_›⟩
  case mixed =>
    refine ⟨fun st m => ?_, hf ‹_›, nb ‹_›⟩
    obtain ⟨a, n, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, k | ⟨_, _, _, rfl, _⟩⟩ := MoveVerdicts.mem ‹All2 (SA w s τ) _ _› a n
    · exact (DeliverySim.shn h (.send [] k ⟨[], .nil, .refl _⟩)).1 _ (.head _)
    · nofun
theorem kx {X τ} {c : Cx} (hP : P.Ok) (wi : P.win.toNat = g.win) (W : Wk w s X) (v : Sim (symEnv accts roles lt) g w s τ)
    (e : c.X = X ∧ c.ix = ixK s ∧ c.rx = rxK τ ∧ c.on = CoreLeakView.on g ∧ c.T = CoreLeakView.lower g s c.C) : KX g s c := by
  obtain ⟨rfl, hi, hr, on⟩ := e; have h := v.p
  refine ⟨on, h.ok, v.ex, fun z m => ?_, W.wf, ⟨W.sk.1, W.sk.2.1, W.sk.2.2.1, W.sk.2.2.2.1, W.sk.2.2.2.2.1, hi⟩,
    fun r => ⟨(W.so r).1, (W.so r).2.1, (W.so r).2.2.1, (W.so r).2.2.2.1⟩, fun _ _ e => rxK_inj v.k.tau.2.1 (hr ▸ e), fun k u => ?_,
    fun y m => let ⟨a, b, _, d⟩ := W.seeds y m; ⟨a, b, fun j e => by rw [d, e]; rfl⟩, fun k r t e => ?_⟩
  · obtain ⟨_, _, a⟩ := MoveVerdicts.mem v.view z (List.mem_reverse.1 m); exact shn h a
  · obtain ⟨x, e⟩ := has_plan hP h u.1; obtain ⟨l, _, _, tf, gd, net⟩ := W.plan k x e
    obtain ⟨_, d, _, f, _⟩ := (h.more.plan k x e).frm; have M := (h.yes k x e).hd
    rw [(h.more.plan k x e).x1, wi, M.2.2.2.2.2.2.2.1, ← M.2.2.2.2.1, f.hd.2.2, show ({ d.hd with As := x.plan.q.hd.As } : Hd Term).vbal = _ from f.run.D.hd.1, ← M.2.2.1] at l
    exact ⟨tf, gd, fun t p => (l.own t p).1, net, (W.so _).2.2.2.2, l.nums⟩
  · rcases W.sd k r t e with ⟨i, b, m⟩ | ⟨i, j, b⟩ <;> injection b with b1 b2
    · exact .inr ⟨i, Prod.ext b1 b2, m⟩
    · exact .inl (by omega)
end LedgerRules.Priv.DeliverySim.PostAnswers
