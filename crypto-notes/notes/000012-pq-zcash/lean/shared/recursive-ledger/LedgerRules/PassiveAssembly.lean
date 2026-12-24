import LedgerRules.PlanUniqueness
import LedgerRules.ShowMatchedEntries
import LedgerRules.LeakAlignmentHeights
/-! Passive plays, assembly: two passive plays of the recursive design that follow CoreLeakView.run and have equal leaks under the recursive design's leak show matched views. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial}
section
variable {w : World (cD lt P two Kc)} {s : CoreLeakView.S} (h : SimP (symEnv accts roles lt) w s)
include h in
theorem cln {k x} (a : DeliverySim.Cl w k x) : ClN s k := ⟨(h.yes k x a.1).st.1, (h.yes k x a.1).st.2.2.1.trans a.2⟩
include h in
theorem shn {τ z e d} (a : Show (symEnv accts roles lt) g w s τ z e d) : ShN g s z e := by
  have nb {ns ms} (k : NB w s ns ms) : LfN g s (.notes ns) := fun n m => by
    obtain ⟨_, p, _⟩ := k; obtain ⟨_, _, _, q, _⟩ := MoveVerdicts.mem p n m; exact ref_sc h.ok q
  have sm {a b} (k : SM w s τ a b) : ∀ f ∈ (tagS g a).forms, FoN g s f := fun f m => by
    obtain ⟨y, n, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, _, _, _, p, _⟩ := k
    obtain ⟨_, _, r, x, _, cl, _, q, ⟨_, _, _, _, _, _, b, u⟩, _⟩ := MoveVerdicts.mem p y n
    exact ⟨r, _, _, y.2, cln h cl, by rw [← q], b, Nat.le_trans u (h.yes r x cl.1).hd.2.2.2.1⟩
  cases a <;> simp only [ShN, flat, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, opens, not_false_eq_true]
  case press => exact ⟨⟨.inl rfl, _, cln h ‹_›, rfl⟩, cln h ‹_›, .inr ⟨.inl trivial, _, _, rfl⟩⟩
  case plan => exact ⟨⟨.inr rfl, _, cln h ‹_›, rfl⟩, cln h ‹_›, .inr ⟨.inr trivial, _, _, rfl⟩⟩
  case job => exact ⟨⟨_, _, cln h ‹_›, rfl⟩, cln h ‹_›, .inl ⟨trivial, _, _, _, rfl⟩⟩
  case send => exact ⟨sm ‹_›, nb ‹_›⟩
  case block =>
    refine ⟨fun st m => ?_, rfl, nb ‹_›⟩
    obtain ⟨a, n, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, k⟩ := MoveVerdicts.mem ‹All2 (SM w s τ) _ _› a n; exact sm k
  case ask k => exact fun q m n u => let ⟨_, e⟩ := k q m n u; ref_sc h.ok e
  case host => exact ⟨trivial, _, rfl, rfl⟩
  case seed => exact ⟨trivial, nb ‹_›⟩
  case note k => exact nb ⟨_, .cons k .nil, .refl _⟩
  case nseed => exact ⟨_, rfl⟩
  all_goals trivial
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
theorem anc_ht {τ a y} (k : SimK w s τ) (e : anc w a = some y) : y.1 = CoreLeakView.ht s a := by
  obtain ⟨n, p, q⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨u, o, _⟩ := k.node a n p; rw [CoreLeakView.ht, u, o.len.2.2]; rfl
end
theorem all2_rev {R : α → β → Prop} {l m} (h : All2 R l m) : All2 R l.reverse m.reverse := by
  induction h with | nil => exact .nil | cons p _ ih => simp only [List.reverse_cons]; exact all2_snoc ih p
theorem cl_mono {S S' : Term → Term → Prop} (k : ∀ a b, S a b → S' a b) {b x y} (h : Criterion.Cl S b x y) : Criterion.Cl S' b x y := by
  induction h with
  | base p => exact .base (k _ _ p) | num k => exact .num k | adv i => exact .adv i | nil => exact .nil
  | cons _ _ p q => exact .cons p q | h t _ p => exact .h t p
/-- a word that the coalition builds from its own constants -/
def Gnd (k : Term) : Prop := C2 (fun _ _ => False) k k
/-- the anchor words at one block number -/
def AncP (w : World (cD lt P two Kc)) (w' : World (cD lt' P two Kc)) (a b : Term) : Prop := ∃ n h, anc w n = some (h, a) ∧ anc w' n = some (h, b)
/-- one side: a reachable passive world that follows the ledger (sim_run) -/
structure One (accts : List Acct) (roles : List LedgerRules.Role) (g : CoreLeakView.Dial) (w : World (cD lt P two Kc)) : Prop where
  reach : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w
  pas : pasv w.ev = true
  agr : CoreLeakView.agrees g w.ev.reverse = true
  sim : ∃ τ, Sim (symEnv accts roles lt) g w (CoreLeakView.run g w.ev.reverse) τ
theorem pasv_hon {x : List Ev} (p : pasv x = true) : x.all honB = true := List.all_eq_true.2 fun e m => by
  have := List.all_eq_true.1 p e m; unfold honB; split
  · cases this
  · rfl
/-- the same plans, as terms -/
def Same {l} (u : World (cD l P two Kc)) (w : World (cD lt P two Kc)) : Prop := ∀ r y, u.plan? r = some y → ∃ x, w.plan? r = some x ∧
  x.p = y.p ∧ x.closed = y.closed ∧ (x.plan : Plan Term) = y.plan ∧ (x.outs : List (Option (Note Term))) = y.outs
theorem own_lt {l p} (hv : P.vt = .empty) (h : Own P lt p) : Own P l p := by
  have : Act.a (symOps lt) P = Act.a (symOps l) P := by funext h a; unfold Act.a; rw [hv]; cases a.vr <;> rfl
  unfold Own lks Cell.link Cell.as at h ⊢; rw [this] at h; exact h
theorem br_same {l c s τ} {u : World (cD l P two Kc)} {w : World (cD lt P two Kc)} (hv : P.vt = .empty) (B : Br c w s τ) (e : Same u w) (gt : (u.got : List (Note Term)) = w.got) : Br c u s τ := by
  refine ⟨fun n m ⟨i, a, b⟩ => B.nm n m ⟨i, a, ?_⟩, fun r y cl => ?_, B.rx⟩
  · cases i with
    | got k => unfold noteAt at b ⊢; rw [← gt]; exact b
    | out r j => obtain ⟨y, p, b⟩ := Option.bind_eq_some_iff.1 b; obtain ⟨x, q, _, _, _, o⟩ := e r y p; exact Option.bind_eq_some_iff.2 ⟨x, q, by rw [o]; exact b⟩
    | chg r f => obtain ⟨y, p, b⟩ := Option.bind_eq_some_iff.1 b; obtain ⟨x, q, _, k, o, _⟩ := e r y p; exact Option.bind_eq_some_iff.2 ⟨x, q, by rw [o, k]; exact b⟩
  · obtain ⟨x, q, p, k, o, _⟩ := e r y cl.1; obtain ⟨a, b, c, d, f, g, h⟩ := B.cl r x ⟨q, k.trans cl.2⟩
    rw [p] at a; rw [o] at b c d f g
    exact ⟨a, ⟨b.C, b.own, b.nums, b.n, b.w, b.rng, b.dr, b.sup, b.eq⟩, ⟨own_lt hv c.own, c.lo, c.n⟩, d, f, g, h⟩
/-- an entry is matched as soon as its anchor words are -/
def Ent (S : Term → Term → Prop) (w : World (cD lt P two Kc)) (w' : World (cD lt' P two Kc)) (d d' : Doc Term) : Prop :=
  ∀ Q : Term → Term → Prop, (∀ a b, C2 S a b → Q a b) → (∀ a h x x', anc w a = some (h, x) → anc w' a = some (h, x') → InB d (h, x) → Q x x') → DP Q d d'
abbrev SimE (accts roles g) (w : World (cD lt P two Kc)) (τ) := Sim (symEnv accts roles lt) g w (CoreLeakView.run g w.ev.reverse) τ
/-- S depends on the plans and the ledgers only: it serves every pair of worlds with the same events and plans, under any orders. -/
theorem pasU {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P)
    (a : One accts roles g w) (b : One accts roles g w') {τ τ'} (v : SimE accts roles g w τ) (v' : SimE accts roles g w' τ')
    (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k) (L : HK g roles w.ev.reverse w'.ev.reverse) :
    ∃ S, BiU S ∧ ∀ l l' (u : World (cD l P two Kc)) (u' : World (cD l' P two Kc)), u.ev = w.ev → u'.ev = w'.ev → Same u w → Same u' w' →
      SimE accts roles g u τ → SimE accts roles g u' τ' → u.nodes.length = u'.nodes.length ∧ All2 (Ent S u u') u.view u'.view := by
  obtain ⟨⟨_, r⟩, p, ag, _⟩ := a; obtain ⟨⟨_, r'⟩, p', ag', _⟩ := b
  obtain ⟨X, W⟩ := wk_of D.ok D.lay.1 v.p (run_inv r) p; obtain ⟨Y, W'⟩ := wk_of D.ok D.lay.1 v'.p (run_inv r') p'
  have d : DOk g := ⟨D.dial.2.1, D.dial.2.2.1, D.dial.2.2.2.2.2⟩
  obtain ⟨R, π, π0, k⟩ := L
  have k := k X Y τ τ' (kx D.ok D.lay.2.1 W v ⟨rfl, rfl, rfl, rfl, rfl⟩) (kx D.ok D.lay.2.1 W' v' ⟨rfl, rfl, rfl, rfl, rfl⟩) (W.sk.2.2.2.2.2.1.trans W'.sk.2.2.2.2.2.1.symm)
  have gk : ∀ i, X.hk i = Y.hk i ∧ Gnd (X.hk i) := fun i => by
    rw [W.sk.2.2.2.2.2.2, W'.sk.2.2.2.2.2.2, hkW, hkW, ← hk.1, List.getD_eq_getElem?_getD]
    refine ⟨rfl, ?_⟩
    cases e : w.hkeys[i - 1]? with | none => exact .adv 0 | some x => exact hk.2 x (List.mem_of_getElem? e)
  have z : ∀ {t} {l : List Term}, .coin (3 * t) 0 ∈ l → ∃ x : Nat × Nat, .coin x.1 x.2 ∈ l ∧ x.1 % 3 = 0 := fun m => ⟨(_, _), m, Nat.mul_mod_right ..⟩
  obtain ⟨_, _, hy, al⟩ := lk_privacy k (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2)) (fun i => (gk i).1 ▸ rel_cl (cl_mono nofun (gk i).2))
    (fun r => z (W.z r).choose_spec) (fun r => z (W'.z r).choose_spec) (by rw [(got_nil v.p rfl p).2, (got_nil v'.p rfl p').2]; exact .nil)
  obtain ⟨n, ht⟩ := ht_eq k (.head _) ((run_h g _).2.2 (pasv_hon p) ag) ((run_h g _).2.2 (pasv_hon p') ag')
  have rx : ∀ (τ : List Nat) (v t : Nat), τ[v]? = some t → rxK τ v = t := fun τ v t e => by simp [rxK, List.getD_eq_getElem?_getD, e]
  have al := all2_rev al; simp only [zs, List.reverse_reverse] at al
  refine ⟨_, biu_rel (simK hy), fun l l' u u' e e' m m' x x' => ?_⟩
  unfold SimE at x x'; rw [e] at x; rw [e'] at x'
  refine ⟨x.k.len.2.2.symm.trans (n.trans x'.k.len.2.2), all2_three al x.view x'.view fun _ _ _ _ _ t i j Q hQ an =>
    show_dp D.ok hy (stdK k) d.has (br_same D.lay.2.2 (br_of D.ok D.lay.1 v.p W rfl rfl (rx τ)) m ((got_nil x.p (by rw [e]) (e ▸ p)).1.trans (got_nil v.p rfl p).1.symm))
      (br_same D.lay.2.2 (br_of D.ok D.lay.1 v'.p W' rfl rfl (rx τ')) m' ((got_nil x'.p (by rw [e']) (e' ▸ p')).1.trans (got_nil v'.p rfl p').1.symm))
      (fun _ _ e => hQ _ _ (.base e)) ⟨rfl, rfl, rfl⟩ rfl ht i j (fun a y y' e e' ib _ _ => ?_) t.1 t.2.1 t.2.2⟩
  have : y.1 = y'.1 := by rw [anc_ht x.k e, anc_ht x'.k e', ht]
  exact ⟨this, an a y.1 _ _ e (this ▸ e') ib⟩
theorem Ent.anc {S} {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} {d d'} (h : Ent S w w' d d') : DP (fun x y => C2 S x y ∨ AncP w w' x y) d d' :=
  h _ (fun _ _ => .inl) fun a h _ _ e e' _ => .inr ⟨a, h, e, e'⟩
theorem pas_hk {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P)
    (a : One accts roles g w) (b : One accts roles g w') (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k) (L : HK g roles w.ev.reverse w'.ev.reverse) :
    ∃ S, BiU S ∧ w.nodes.length = w'.nodes.length ∧ All2 (DP fun x y => C2 S x y ∨ AncP w w' x y) w.view w'.view :=
  let ⟨_, v⟩ := a.sim; let ⟨_, v'⟩ := b.sim; let ⟨S, u, k⟩ := pasU D a b v v' hk L
  let z := k _ _ w w' rfl rfl (fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩) (fun _ y e => ⟨y, e, rfl, rfl, rfl, rfl⟩) v v'
  ⟨S, u, z.1, MoveVerdicts.imp z.2 fun _ _ _ _ => Ent.anc⟩
theorem pas {w : World (cD lt P two Kc)} {w' : World (cD lt' P two Kc)} (D : DialOk g P)
    (a : One accts roles g w) (b : One accts roles g w') (hk : w.hkeys = w'.hkeys ∧ ∀ k ∈ w.hkeys, Gnd k)
    (L : LeakEq (leakK g roles w.ev.reverse) (leakK g roles w'.ev.reverse)) :
    ∃ S, BiU S ∧ w.nodes.length = w'.nodes.length ∧ All2 (DP fun x y => C2 S x y ∨ AncP w w' x y) w.view w'.view :=
  pas_hk D a b hk (kk_of_iso ⟨D.dial.2.1, D.dial.2.2.1, D.dial.2.2.2.2.2⟩ L)
#print axioms pasU
#print axioms pas
end LedgerRules.Priv.DeliverySim
