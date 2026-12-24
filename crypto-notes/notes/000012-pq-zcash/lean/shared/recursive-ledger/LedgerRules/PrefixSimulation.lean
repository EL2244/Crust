import LedgerRules.PrivacyAlignmentCut
import LedgerRules.KeyAndPartyNames
import LedgerRules.DeliveryMatching
import LedgerRules.PassiveCoalition
import LedgerRules.HostileRunInvariant
/-! The simulation proof by prefixes: one S for each pair of prefixes, growing with them; it asks only for the hostile keys written so far. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Priv.PassiveNames LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial} {s t : CoreLeakView.S}
theorem le_step (h : SOk s) (e : Ev) : let u := CoreLeakView.lowerEv g s e; s.t.plans.length ≤ u.t.plans.length ∧ ∀ k, k < s.t.plans.length →
    let x := s.t.plan k; let y := u.t.plan k; y.no = x.no ∧ y.part = x.part ∧ y.p = x.p ∧ ax u k = ax s k ∧ y.q = { x.q with ord := y.q.ord } := by
  have : let u := CoreLeakView.lowerEv g s e; (u.t.plans = s.t.plans ∧ u.aux = s.aux) ∨ (∃ x a, u.t.plans = s.t.plans ++ [x] ∧ u.aux = s.aux ++ [a]) ∨
      ∃ r x, u.t.plans = s.t.plans.set r x ∧ u.aux = s.aux ∧ let y := s.t.plan r; x.no = y.no ∧ x.part = y.part ∧ x.p = y.p ∧ x.q = { y.q with ord := x.q.ord } := by
    by_cases i : idle e = true
    · exact .inl ⟨(fr_idle i).1, (fr_idle i).2.1⟩
    cases e <;> first | exact absurd rfl i | skip
    case plan => exact .inr (.inl ⟨_, _, rfl, rfl⟩)
    case join => exact .inr (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    case press => simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> exact .inr (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    all_goals (left; simp only [CoreLeakView.lowerEv]; (repeat' split) <;> exact ⟨rfl, rfl⟩)
  generalize CoreLeakView.lowerEv g s e = u at this
  rcases this with ⟨a, b⟩ | ⟨x, y, a, b⟩ | ⟨r, x, a, b, z⟩
  · exact ⟨Nat.le_of_eq (by rw [a]), fun k l => let z := le_of_eq a b k l; ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1⟩⟩
  · refine ⟨by simp [a], fun k l => ?_⟩
    have := plan_app h a b k; rw [if_neg (Nat.ne_of_lt l)] at this; injection this with p q; dsimp only; rw [p, q]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨by simp [a], fun k l => ?_⟩
    have ax' : ax u k = ax s k := by simp only [ax, b]
    dsimp only; rw [plan_set r k x a]; split
    · rename_i q; rw [← q.1] at ax' ⊢; exact ⟨z.1, z.2.1, z.2.2.1, ax', z.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, ax', rfl⟩
abbrev led (g : CoreLeakView.Dial) (x : List Ev) := CoreLeakView.run g x.reverse
theorem suf (l : List Ev) : ∀ k : List Ev, (∃ z, (led g (k ++ l)).t.out.zip (led g (k ++ l)).ex = z ++ (led g l).t.out.zip (led g l).ex) ∧ tauOf g l <+: tauOf g (k ++ l) ∧
    (led g l).t.got <+: (led g (k ++ l)).t.got
  | [] => ⟨⟨[], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩
  | e :: k => by
    obtain ⟨⟨z, p⟩, q, y⟩ := suf l k; obtain ⟨a, _, b, u, _, v, _⟩ := step_h g (led g (k ++ l)) e
    have r : led g (e :: k ++ l) = CoreLeakView.lowerEv g (led g (k ++ l)) e := by simp [led, CoreLeakView.run]
    refine ⟨⟨(a, b) :: z, by rw [r, u, v, List.zip_cons_cons, p]; rfl⟩, ?_, ?_⟩
    · rw [List.cons_append, tauOf]; split; exact q; exact q.trans (List.prefix_append ..)
    · obtain ⟨_, _, x⟩ := step_got g (led g (k ++ l)) e; rw [r]; split at x
      · obtain ⟨_, _, x⟩ := x; rw [x]; exact y.trans (List.prefix_append ..)
      · rwa [x]
/-- u is an earlier world of the play that leads to w -/
structure Pf (g : CoreLeakView.Dial) (u w : World (cD lt P two Kc)) : Prop where
  ev : u.ev <:+ w.ev
  nm : ∀ n m, NM u (led g u.ev) n m → NM w (led g w.ev) n m
  cl : ∀ r x, DeliverySim.Cl u r x → ∃ y, DeliverySim.Cl w r y ∧ y.plan = x.plan ∧ y.p = x.p
  le : SLe (led g u.ev) (led g w.ev) ∧ (led g u.ev).t.plans.length ≤ (led g w.ev).t.plans.length
variable {u v w : World (cD lt P two Kc)}
theorem Pf.refl : Pf g u u := ⟨List.suffix_refl _, fun _ _ => id, fun _ x c => ⟨x, c, rfl, rfl⟩, le_of_eq rfl rfl, Nat.le_refl _⟩
theorem Pf.got (p : Pf g u w) : (led g u.ev).t.got <+: (led g w.ev).t.got := let ⟨k, q⟩ := p.ev; q ▸ (suf u.ev k).2.2
theorem Pf.trans (a : Pf g u v) (b : Pf g v w) : Pf g u w :=
  ⟨a.ev.trans b.ev, fun _ _ k => b.nm _ _ (a.nm _ _ k), fun r x c => let ⟨y, c, p⟩ := a.cl r x c; let ⟨z, c, q⟩ := b.cl r y c; ⟨z, c, q.1.trans p.1, q.2.trans p.2⟩,
   fun k l => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a.le.1 k l; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b.le.1 k (Nat.lt_of_lt_of_le l a.le.2)
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, by rw [b5, a5], fun n c => let x := a6 n c; let y := b6 (a1.trans n) x.1; ⟨y.1, y.2.trans x.2⟩⟩,
   Nat.le_trans a.le.2 b.le.2⟩
theorem pf_ofD (D : DialOk g P) (p : actd g w.ev = true ∧ fair .any w = true) : ∀ {b a u}, Obeys (symEnv accts roles lt) g (a ++ b) → Mores (symEnv accts roles lt) g (a ++ b) →
    run (symEnv accts roles lt) (World.start _) a = some u → run (symEnv accts roles lt) u b = some w → FolD accts roles g u ∧ Pf g u w
  | b, a, u, o, mo, ra, rb => by
    have pu := backD (run_ok (run_inv ra) rb).1.le p
    have f := sim_runD D ra pu.1 pu.2 (fun a m c x y e => o a m (c ++ b) x y (by simp [e])) fun a m c x y e => mo a m (c ++ b) x y (by simp [e])
    refine ⟨f, ?_⟩
    cases b with
    | nil => cases rb; exact .refl
    | cons m b =>
      obtain ⟨v, st, rb⟩ := LedgerRules.run_cons rb
      have rv : run (symEnv accts roles lt) (World.start _) (a ++ [m]) = some v := by unfold run at ra ⊢; rw [List.foldlM_append, ra]; simpa using st
      obtain ⟨fv, pv⟩ := pf_ofD D p (a := a ++ [m]) (by simpa using o) (by simpa using mo) rv rb
      obtain ⟨_, _, _, _, h', _, x, o1, _⟩ := post_all ⟨D, ⟨a, ra⟩, rfl, f.sim, uqU f.sim.p D ⟨a, ra⟩ (actd_tape f.pas), st,
        backD (run_ok (run_inv rv) rb).1.le p, o a m b u v rfl ra st, mo a m b u v rfl ra st⟩
      have le := (LedgerRules.step_ok (run_inv ra) st).le.ev
      obtain ⟨z, ev⟩ : ∃ z, v.ev = z :: u.ev := by
        have l := congrArg List.length o1; rw [List.length_cons, out_len, out_len, List.length_reverse, List.length_reverse] at l
        obtain ⟨y, q⟩ := le; rw [← q] at l ⊢; rcases y with _ | ⟨z, _ | _⟩ <;> simp at l; exact ⟨z, rfl⟩; omega
      have ls := le_step (g := g) f.sim.p.ok z; rw [← DeliverySim.run_cons ev] at ls
      refine Pf.trans ⟨le, x.nm, fun r y c => let ⟨z, c, q⟩ := x.cl r y c; ⟨z, c, q.1, q.2.1⟩, fun k l => ?_, ls.1⟩ pv
      obtain ⟨a1, a2, a3, a4, a5⟩ := ls.2 k l
      refine ⟨a1, a2, a3, a4, a5, fun n c => ?_⟩
      obtain ⟨y, e⟩ := has_plan D.ok f.sim.p n; obtain ⟨y', c', q⟩ := x.cl k y ⟨e, (f.sim.p.yes k y e).st.2.2.1.symm.trans c⟩
      exact ⟨(cln h' c').2, q.2.2.2.2⟩
theorem pf_of (D : DialOk g P) (p : actv g w.ev = true ∧ fair .any w = true) {b a u} (o : Obeys (symEnv accts roles lt) g (a ++ b))
    (ra : run (symEnv accts roles lt) (World.start _) a = some u) (rb : run (symEnv accts roles lt) u b = some w) : Fol accts roles g u ∧ Pf g u w := by
  have f : ∀ {a' b' x}, a ++ b = a' ++ b' → run (symEnv accts roles lt) (World.start _) a' = some x → Fol accts roles g x := fun {a' b' x} e r => by
    have : run (symEnv accts roles lt) x b' = some w := by
      have : run (symEnv accts roles lt) (World.start _) (a ++ b) = some w := by unfold run at ra rb ⊢; rw [List.foldlM_append, ra]; exact rb
      unfold run at r this ⊢; rwa [e, List.foldlM_append, r] at this
    have pu := back (run_ok (run_inv r) this).1.le p
    exact sim_run D r pu.1 pu.2 fun a m c x y k => o a m (c ++ b') x y (by simp [e, k])
  refine ⟨f rfl ra, (pf_ofD D ⟨actv_d g p.1, p.2⟩ o (fun a' m b' x y e r st => more_nil (f e r).sim.p rfl st (f (a' := a' ++ [m]) (by simpa using e) ?_).pas) ra rb).2⟩
  unfold run at r ⊢; rw [List.foldlM_append, r]; simpa using st
def clsK (t : CoreLeakView.S) (c : Nat) : Prop := ∃ m, scK t m ∧ m.cls = c
theorem run_up (l : SLe t s) {r} (a : runK t r) : runK s r ∧ (s.t.plan (r / 2)).q.acts = (t.t.plan (r / 2)).q.acts ∧ (s.t.plan (r / 2)).q.chg = (t.t.plan (r / 2)).q.chg := by
  obtain ⟨a1, _, _, _, a5, _⟩ := l _ (no_lt a.2); exact ⟨⟨a.1, a1.trans a.2⟩, by rw [a5], by rw [a5]⟩
theorem cut_K {X} (W : Wk w s X) (ht : SOk t) (hs : SOk s) (l : SLe t s) : Cut X (runK t) (clsK t) := by
  refine ⟨fun r i _ e b => ?_, fun r _ e => ⟨cfK t r 0, .inr ⟨r, 0, e, rfl⟩, by rw [W.sk.1]; exact congrArg (·.cls) (run_up l e).2.2.symm⟩, ?_, fun r => (W.so r).2.1⟩
  · have p := List.getElem?_eq_getElem (x_n W.sk.1 r ▸ b : i < (wireK s r).length)
    obtain ⟨_, q⟩ := wire_has ht e.2 ((run_up l e).2.1 ▸ (wire_inv hs p).2.2)
    rw [x_at W.sk.1 p]; exact ⟨_, (wire_r ht q).2.1, rfl⟩
  · rintro _ r ⟨m, c, rfl⟩ e; rw [W.sk.2.2.1] at e
    rcases sc_src ht c with ⟨r1, _, a, p, o, rfl, _⟩ | ⟨r1, _, n, _, k, _⟩ | ⟨y, n, rfl, _⟩
    · obtain ⟨n, _, q⟩ := wire_inv ht p; obtain ⟨i, q⟩ := wire_has hs (run_up l n).1.2 ((run_up l n).2.1.symm ▸ q)
      rw [show 2 * (r1 / 2) = r1 by have := n.1; omega] at q
      rw [(src_out hs).2 ⟨a, q, o, rfl⟩] at e; rcases e with ⟨_, e⟩ | e <;> cases e; exact n
    · rw [(src_fee hs).2 ⟨(run_up l n).1, k⟩] at e; rcases e with ⟨_, e⟩ | e <;> cases e; exact n
    · rw [src_adv hs (got_cls ht n)] at e; rcases e with ⟨_, e⟩ | e <;> cases e
theorem adv_got {X} (W : Wk w s X) (hs : SOk s) {n} (c : X.sc n) (e : X.src n.cls = .adv) : n.cls % 4 = 3 ∧ n.key ≠ none := by
  rw [W.sk.2.2.2.1] at c; rw [W.sk.2.2.1] at e
  rcases sc_src hs c with ⟨_, _, _, _, _, _, z⟩ | ⟨_, _, _, _, _, z⟩ | ⟨y, m, rfl, _⟩ <;> try cases z.symm.trans e
  obtain ⟨_, _, _, _, q, _⟩ := (hs.got y m).1; exact ⟨got_cls hs m, by rw [q]; nofun⟩
theorem key_m (hP : P.Ok) (h : SimP (symEnv accts roles lt) w s) {m} (c : scK s m) : ∃ y, KeyM (symEnv accts roles lt) w m y := by
  rcases c with ⟨i, e⟩ | ⟨r, f, n, rfl⟩
  · exact ⟨_, (nm_kn hP h ⟨_, e, nm_of hP h e⟩).2⟩
  · obtain ⟨x, e⟩ := has_plan hP h n.2; exact ⟨_, (h.more.plan _ x e).chg⟩
theorem hk_bound (hP : P.Ok) (h : SimP (symEnv accts roles lt) w s) {m} (c : scK s m) (k : m.key = none) : m.hk - 1 < w.hkeys.length := by
  obtain ⟨_, e⟩ := key_m hP h c; rw [(e.2 k).2]; exact List.idxOf_lt_length_of_mem (e.2 k).1
/-- the key of an early note was written early -/
theorem hk_early {X} (hP : P.Ok) (W : Wk w s X) (h : SimP (symEnv accts roles lt) w s) (ht : SimP (symEnv accts roles lt) u t) (l : SLe t s) (gt : t.t.got <+: s.t.got)
    {m} (c : X.sc m) (n : clsK t m.cls) (k : m.key = none) : m.hk - 1 < u.hkeys.length ∧ w.hkeys[m.hk - 1]? = some (X.hk m.hk) := by
  obtain ⟨d, a, e⟩ := n
  have q := (same_src W.wf c (W.sk.2.2.2.1 ▸ sc_mono ht.ok l gt a) (fun z => (adv_got W h.ok c z).2 k) (by rw [e])).2.1
  have kd : d.key = none := (pkn_inj X q).1 ▸ k
  have : m.hk = d.hk := by simp [AllowedLeakage.SymbolicName.pkn, k, kd] at q; omega
  refine ⟨this ▸ hk_bound hP ht a kd, ?_⟩
  rw [W.sk.2.2.2.2.2.2, hkW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hk_bound hP h (W.sk.2.2.2.1 ▸ c) k)]; rfl
theorem cln_run (h : SOk t) {k} (c : ClN t k) : runK t (qK t k).f ∧ runK t (qK t k).me := by
  have p := (h.plan k c.1).f; have : runK t (2 * k) := ⟨by omega, by rw [half]; exact c.1⟩
  exact ⟨p.1 ▸ this, p.2 ▸ this⟩
theorem erl (h : SOk t) {x} (l : LfN g t x) : Erl (runK t) x := by
  have fo : ∀ f, FoN g t f → runK t f.p.f ∧ runK t f.p.me := by rintro _ ⟨k, _, _, _, c, rfl, _⟩; exact cln_run h c
  intro p m; cases x <;> simp only [plans, forms, List.mem_map, List.mem_flatMap, List.mem_singleton, List.map_nil, List.not_mem_nil] at m
  case send => obtain ⟨f, m, rfl⟩ := m; exact fo f (l f m)
  case block => obtain ⟨f, ⟨st, a, m⟩, rfl⟩ := m; exact fo f (l st a f m)
  case job => obtain ⟨f, rfl, rfl⟩ := m; obtain ⟨_, _, c, rfl⟩ := l; exact cln_run h c
  case plan => subst m; obtain ⟨_, _, c, rfl⟩ := l; exact cln_run h c
  case held => obtain ⟨f, m, rfl⟩ := m; obtain ⟨_, c, ⟨e, _⟩ | e⟩ := held_iff.1 l f m <;> rw [e] <;> exact cln_run h c
theorem br_cut {c d : Cx} (f : FolD accts roles g u) (p : Pf g u w) (B : Br c w (led g w.ev) (tauOf g w.ev))
    (e : d.X = c.X.cut (runK (led g u.ev)) (clsK (led g u.ev)) ∧ d.ix = c.ix ∧ d.rx = c.rx) : Br d u (led g u.ev) (tauOf g u.ev) := by
  cases d; obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨fun n m a => let z := B.nm n m (p.nm n m a); ⟨⟨z.1, n, ref_sc f.sim.p.ok a.choose_spec.1, rfl⟩, z.2⟩, fun r x cl => ?_, fun i t e => B.rx i t ?_⟩
  · obtain ⟨y, c', e1, e2⟩ := p.cl r x cl; have n := cln f.sim.p cl
    obtain ⟨a, b, c, d, i, j, k⟩ := B.cl r y c'
    rw [((p.le.1 r (no_lt n.1)).2.2.2.2.2 n.1 n.2).2] at a b c i j k; rw [e2] at a; rw [e1] at b c d i j
    exact ⟨⟨⟨a.1, (cln_run f.sim.p.ok n).2⟩, a.2⟩, ⟨b.C, b.own, b.nums, b.n, b.w, b.rng, b.dr, b.sup, b.eq⟩, ⟨c.own, c.lo, c.n⟩, d, i, j, k⟩
  · obtain ⟨k, q⟩ := p.ev; obtain ⟨z, q'⟩ := (suf (g := g) u.ev k).2.1
    rw [← q, ← q', List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem par_eq {c : Cx} {z z'} (ch : .chain ∈ c.C) (pa : c.on .parent = true) (a : EvC c z z') (b : seen c.C z' = true → seen c.C z = true) : par z = par z' := by
  have sn : ∀ {z p}, par z = some p → seen c.C z = true := fun e => by
    unfold par at e; split at e <;> cases e; rw [seen_head ‹_›]; simpa [seen] using ch
  by_cases v : seen c.C z = true
  · have k := (a v).2; have q := tgs_eq k (fun _ => leaf_flat) fun _ => leaf_flat
    have l := fun x => leaf_flat (z := z) (x := x)
    unfold par; generalize flat z = i at k q l; generalize flat z' = j at k q
    cases k with
    | nil => rfl
    | @cons x y _ _ p _ =>
      replace q := (List.cons.inj q).1; replace l := l x (.head _)
      cases x <;> first | (obtain ⟨_, _, _, _, _, rfl, e, _⟩ := p; rw [e pa]; rfl) | exact l.elim | (cases y <;> first | rfl | cases q)
  · cases e : par z <;> cases e' : par z' <;> first | rfl | exact absurd (sn e) v | exact absurd (b (sn e')) v
theorem ht_pre {l l' : List Ev} (p : All2 (fun z z' => par z = par z') (led g l).t.out (led g l').t.out) (a : CoreLeakView.agrees g l.reverse = true)
    (b : CoreLeakView.agrees g l'.reverse = true) (h : l.map hbit = l'.map hbit) :
    (led g l).t.nodes.length = (led g l').t.nodes.length ∧ ∀ n, CoreLeakView.ht (led g l) n = CoreLeakView.ht (led g l') n := by
  have u := run_h2 g l a; have v := run_h2 g l' b
  unfold led at *; generalize CoreLeakView.run g l.reverse = s at *; generalize CoreLeakView.run g l'.reverse = s' at *
  have : s.t.nodes.map (·.path.length) = s'.t.nodes.map (·.path.length) := by
    rw [u, v, h]; congr 2; generalize l'.map hbit = m; generalize s.t.out = x at p; generalize s'.t.out = y at p
    induction p generalizing m with | nil => rfl | cons q _ ih => cases m <;> simp [parBlock, q, ih]
  refine ⟨by simpa using congrArg List.length this, fun n => ?_⟩
  have := congrArg (·[n]?) this; simp only [List.getElem?_map] at this
  unfold CoreLeakView.ht Tab.node; cases p : s.t.nodes[n]? <;> cases q : s'.t.nodes[n]? <;> simp [p, q] at this ⊢; rw [this]
/-- a shown seed spans every key index in use -/
def Rect (accts : List Acct) (x : List Ev) : Prop := ∀ p, .reveal (.seed p) ∈ x → ∀ a ∈ accts, (p, a.2) ∈ accts
theorem show_key {τ z e d a} (h : Show (symEnv accts roles lt) g w s τ z e d) (m : .pk a ∈ flat z ∨ .pak a ∈ flat z) : a ∈ accts := by
  cases h <;> (try cases ‹DeliverySim.Show ..›) <;> simp [flat] at m <;> exact m ▸ ‹_›
theorem vis_ok {c : Cx} (hP : P.Ok) (f : FolD accts roles g w) (k : KX g (led g w.ev) c) {x} (m : x ∈ vis c.on c.C c.T) :
    okN (· ∈ accts) (fun p => .reveal (.seed p) ∈ w.ev) x := aw_vis (fun z a y b => by
  refine ⟨⟨fun n m a' e => ?_, ?_⟩, by
    rw [T_eq k] at a; rcases List.mem_append.1 a with a | a
    · obtain ⟨x, a0, rfl⟩ := List.mem_map.1 a; exact no_use g (List.of_mem_zip (List.mem_reverse.1 a0)).1 y b
    · cases List.mem_singleton.1 a; cases List.mem_singleton.1 b; trivial⟩
  · obtain ⟨_, q⟩ := key_m hP f.sim.p (notesK k (by simp only [notes, List.mem_eraseDups, List.mem_flatMap]; exact ⟨y, ⟨z, a, b⟩, m⟩))
    exact List.mem_of_find?_eq_some (q.1.trans e)
  rw [T_eq k] at a; rcases List.mem_append.1 a with a | a
  · obtain ⟨x, a0, rfl⟩ := List.mem_map.1 a; have a := List.mem_reverse.1 a0; obtain ⟨_, _, q⟩ := TallyMatch.MoveVerdicts.mem f.sim.view x a
    exact ⟨fun _ e => show_key q (by rcases e with rfl | rfl; exact .inl b; exact .inr b), fun p e => party_seed g (List.of_mem_zip a).1 (e ▸ b)⟩
  · cases List.mem_singleton.1 a; cases List.mem_singleton.1 b; exact ⟨fun _ => nofun, nofun⟩) m
theorem acc_half {c : Cx} {π0 X Y A} {w' : World (cD lt' P two Kc)} (hP : P.Ok) (f : FolD accts roles g w') (k : KK g s (led g w'.ev) c π0) (re : Rect accts w'.ev)
    (h : Hy X Y A) (e : A.ky = c.al.ky ∧ A.pa = c.al.pa) {x y} (r : RK X Y A x y) (a0 : (acctOf (cD lt P two Kc) (symEnv accts roles lt) x).isSome = true) :
    (acctOf (cD lt' P two Kc) (symEnv accts roles lt') y).isSome = true := by
  obtain ⟨a, m, q⟩ := List.find?_isSome.1 a0; rw [pk_eq hP] at q; cases beq_iff_eq.1 q
  have v := fun x => vis_ok (x := x) hP f k.y
  suffices ∃ b ∈ accts, y = pkT b.1 b.2 from let ⟨b, m, q⟩ := this; List.find?_isSome.2 ⟨b, m, by rw [pk_eq hP, q]; exact beq_self_eq_true _⟩
  rcases pk_partner h r with ⟨b, p, rfl⟩ | ⟨p, q, rfl⟩
  · refine ⟨b, ?_, rfl⟩; rw [e.1] at p
    have := p.2.2.2.2.2 rfl; simp only [TallyMatch.pak, Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with z | z | z
    · exact v _ z
    · exact v _ (paks_vis (stdK k.symm) z)
    · obtain ⟨_, u, q⟩ := k.d.k.2 _ (knoAcct (stdK k.symm) k.d.symm z (k.d.pi _ _ p.1.2.1 (by simp) (by simp)))
      rcases mem_kno.1 u with n | ⟨l, d, _, rfl, _⟩
      · obtain ⟨_, _, _, _, rfl⟩ := mem_l1.1 n; simp [Doc.tup, Doc.list, e37] at q
      · simp [Doc.tup, Doc.list, e37, Int.natCast_inj] at q
        have := k_37 (l := 0) (j := b.2) (a' := a) (stdK k.symm) k.d.symm (k.d.pi _ _ q.2.1 (by simp) (by simp)) z (k.d.pi _ _ p.1.2.1 (by simp) (by simp))
        have y := re b.1 (v _ z) a m; rwa [this] at y
  · rw [e.2] at q; exact ⟨(p, a.2), re p (v _ q.1.2.2) a m, rfl⟩
theorem pasD {w' : World (cD lt' P two Kc)} (D : DialOk g P) (a : FolD accts roles g w) (b : FolD accts roles g w') (H : HK g roles w.ev.reverse w'.ev.reverse)
    (dv : w.ev.length = w'.ev.length → w.ev.map isD = w'.ev.map isD) : ∃ S : List Ev → List Ev → Term → Term → Prop,
      (∀ (u v : World (cD lt P two Kc)) (u' v' : World (cD lt' P two Kc)), FolD accts roles g u → FolD accts roles g u' → Pf g u v → Pf g u' v' →
        ∀ x y, S u.ev u'.ev x y → S v.ev v'.ev x y) ∧
      ∀ u u', FolD accts roles g u → FolD accts roles g u' → Pf g u w → Pf g u' w' → u.ev.length = u'.ev.length →
        (∀ (i : Nat) x y, i < u.hkeys.length → i < u'.hkeys.length → w.hkeys[i]? = some x → w'.hkeys[i]? = some y → C2 (S u.ev u'.ev) x y) →
        (∀ (i : Nat) (m m' : Note Term), u.got[i]? = some m → u'.got[i]? = some m' → C2 (S u.ev u'.ev) m.psi m'.psi ∧ C2 (S u.ev u'.ev) m.rcm m'.rcm) →
        BiU (S u.ev u'.ev) ∧ (Rect accts w.ev → Rect accts w'.ev → ∀ x y, C2 (S u.ev u'.ev) x y →
          (acctOf (cD lt P two Kc) (symEnv accts roles lt) x).isSome = (acctOf (cD lt' P two Kc) (symEnv accts roles lt') y).isSome) ∧ (u.ev.map hbit = u'.ev.map hbit → u.nodes.length = u'.nodes.length ∧ All2 (Ent accts roles (S u.ev u'.ev) u u') (zv g u) (zv g u')) := by
  obtain ⟨⟨_, r⟩, p, ag, v, _⟩ := id a; obtain ⟨⟨_, r'⟩, p', ag', v', _⟩ := id b
  obtain ⟨X, W⟩ := wk_ofU D.ok D.lay.1 v.p (run_inv r) (actd_tape p); obtain ⟨Y, W'⟩ := wk_ofU D.ok D.lay.1 v'.p (run_inv r') (actd_tape p')
  obtain ⟨R, π, π0, k⟩ := H
  have k := k X Y _ _ (kx D.ok D.lay.2.1 W v ⟨rfl, rfl, rfl, rfl, rfl⟩) (kx D.ok D.lay.2.1 W' v' ⟨rfl, rfl, rfl, rfl, rfl⟩) (W.sk.2.2.2.2.2.1.trans W'.sk.2.2.2.2.2.1.symm)
  have z : ∀ {t} {l : List Term}, .coin (3 * t) 0 ∈ l → ∃ x : Nat × Nat, .coin x.1 x.2 ∈ l ∧ x.1 % 3 = 0 := fun m => ⟨(_, _), m, Nat.mul_mod_right ..⟩
  replace dv := dv (by have := TallyMatch.MoveVerdicts.len (posK k).1; simpa [zs, v.ex, v'.ex, out_len] using this)
  have ad := got_match k dv
  obtain ⟨G, G', st, al⟩ := lk_privacy_free k (fun r => z (W.z r).choose_spec) (fun r => z (W'.z r).choose_spec) ad
  have rx : ∀ (τ : List Nat) (v t : Nat), τ[v]? = some t → rxK τ v = t := fun τ v t e => by simp [rxK, List.getD_eq_getElem?_getD, e]
  have B := br_of D.ok D.lay.1 v.p W (c := mkCx g _ (CoreLeakView.run g w'.ev.reverse) (.chain :: roles) X Y _ (tauOf g w'.ev) R π π0) rfl rfl (rx (tauOf g w.ev))
  have B' := br_of D.ok D.lay.1 v'.p W' (c := (mkCx g (CoreLeakView.run g w.ev.reverse) _ (.chain :: roles) X Y (tauOf g w.ev) _ R π π0).symm) rfl rfl (rx (tauOf g w'.ev))
  have S := stdK k; have hs := k.D.has; rw [← Cx.al_symm] at G'
  have al := all2_rev al; simp only [zs, List.reverse_reverse] at al
  generalize ec : mkCx .. = c at *
  obtain ⟨rfl, rfl, hC, oc, o⟩ : X = c.X ∧ Y = c.Y ∧ c.C = .chain :: roles ∧ c.on .credit = true ∧ c.on .recv = true ∧ c.on .parent = true ∧ c.on .rel = true :=
    ec ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun x x' => RKc c.X c.Y c.al (runK (led g x)) (clsK (led g x)) (runK (led g x')) (clsK (led g x')), fun u v u' v' f f' p p' x y => rk_up
    ⟨fun _ a => (run_up p.le.1 a).1, fun _ ⟨m, a, e⟩ => ⟨m, sc_mono f.sim.p.ok p.le.1 p.got a, e⟩, fun _ a => (run_up p'.le.1 a).1,
      fun _ ⟨m, a, e⟩ => ⟨m, sc_mono f'.sim.p.ok p'.le.1 p'.got a, e⟩⟩, fun u u' f f' q q' ln hk gk => ?_⟩
  have x := f.sim; have x' := f'.sim
  obtain ⟨k1, e1⟩ := q.ev; obtain ⟨k2, e2⟩ := q'.ev; obtain ⟨z1, s1⟩ := (suf (g := g) u.ev k1).1; obtain ⟨z2, s2⟩ := (suf (g := g) u'.ev k2).1
  rw [e1] at s1; rw [e2] at s2; rw [s1, s2] at al
  have lz : z1.length = z2.length := by
    have := TallyMatch.MoveVerdicts.len al; simp only [List.length_append, List.length_zip, led, x.ex, x'.ex, out_len, List.length_reverse] at this; omega
  replace al := (all2_take al z1.length).2; rw [List.drop_left, lz, List.drop_left] at al
  have ao : All2 (fun z z' => par z = par z') (led g u.ev).t.out (led g u'.ev).t.out := by
    rw [← List.map_fst_zip (Nat.le_of_eq x.ex.symm), ← List.map_fst_zip (Nat.le_of_eq x'.ex.symm)]
    exact all2_maps (TallyMatch.MoveVerdicts.imp al fun _ _ _ _ t => par_eq (hC ▸ .head _) o.2.1 t.1 t.2.1)
  have lg := TallyMatch.MoveVerdicts.len (got_all2 (l := u.ev) (l' := u'.ev) (by
    rw [← e1, ← e2, List.map_append, List.map_append] at dv; exact (List.append_inj' dv (by simp [ln])).2) ao)
  have K : ∀ i, (a : i < (led g u.ev).t.got.length) → (b : i < (led g u'.ev).t.got.length) → let y := (led g u.ev).t.got[i].2; let y' := (led g u'.ev).t.got[i].2
      c.al.nt y y' ∧ (clsK (led g u.ev) y.cls ∧ clsK (led g u'.ev) y'.cls) ∧ RKc c.X c.Y c.al _ _ _ _ (c.X.psi y.cls) (c.Y.psi y'.cls) ∧ RKc c.X c.Y c.al _ _ _ _ (c.X.rcm y.cls) (c.Y.rcm y'.cls) := fun i a b => by
    have e := ref_got.2 ⟨_, List.getElem?_eq_getElem a, rfl⟩; have e' := ref_got.2 ⟨_, List.getElem?_eq_getElem b, rfl⟩
    have z := gk i _ _ (nm_of D.ok x.p e) (nm_of D.ok x'.p e')
    rw [← (B.nm _ _ (q.nm _ _ ⟨_, e, nm_of D.ok x.p e⟩)).2, ← (B'.nm _ _ (q'.nm _ _ ⟨_, e', nm_of D.ok x'.p e'⟩)).2] at z
    refine ⟨?_, ⟨⟨_, .inl ⟨_, e⟩, rfl⟩, _, .inl ⟨_, e'⟩, rfl⟩, rel_cl z.1, rel_cl z.2⟩
    obtain ⟨_, g1⟩ := q.got; obtain ⟨_, g2⟩ := q'.got
    have := TallyMatch.MoveVerdicts.get ad (led g u.ev).t.got[i] (led g u'.ev).t.got[i] i (by rw [← g1, List.length_append]; omega)
    rwa [← g1, ← g2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left a, List.getElem?_append_left b,
      List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at this
  have hy := hy_cut W.wf W'.wf G G' st (cut_K W x.p.ok v.p.ok q.le.1) (cut_K W' x'.p.ok v'.p.ok q'.le.1) (fun m m' a n n' e => by
    have z := (G.nt _ _ a).2.2; cases e' : m'.key <;> simp only [e, e'] at z
    have i := hk_early D.ok W v.p x.p q.le.1 q.got (G.nt _ _ a).1 n e; have j := hk_early D.ok W' v'.p x'.p q'.le.1 q'.got (G'.nt _ _ a).1 n' e'
    exact rel_cl (hk _ _ _ i.1 (z.1 ▸ j.1) i.2 (z.1 ▸ j.2))) fun d d' a e => by
    rcases e with ⟨⟨m, n, e⟩, z⟩ | ⟨⟨m, n, e⟩, z⟩
    · obtain ⟨y, j, rfl⟩ := sc_adv x.p.ok n (e ▸ (adv_got W v.p.ok (G.nt _ _ a).1 z).1); obtain ⟨i, l, rfl⟩ := List.getElem_of_mem j
      have := K i l (lg ▸ l); rw [← e, ← nt_cls0 st this.1 a e]; exact this.2
    · obtain ⟨y, j, rfl⟩ := sc_adv x'.p.ok n (e ▸ (adv_got W' v'.p.ok (G'.nt _ _ a).1 z).1); obtain ⟨i, l, rfl⟩ := List.getElem_of_mem j
      have := K i (lg ▸ l) l; rw [← e, ← nt_cls0 (set_symm st) this.1 a e]; exact this.2
  refine ⟨biu_rel (simK hy), fun e e' _ _ r => Bool.eq_iff_iff.2 ⟨acc_half D.ok b k e' hy ⟨rfl, rfl⟩ (rel_cl r),
    acc_half D.ok a k.symm e hy.symm (Cx.al_symm c ▸ ⟨rfl, rfl⟩) (rk_flip hy.wx hy.g (rel_cl r))⟩, fun hb => ?_⟩
  obtain ⟨n, ht⟩ := ht_pre ao f.agr f'.agr hb
  refine ⟨x.k.len.2.2.symm.trans (n.trans x'.k.len.2.2), all2_three al (all2_zip x.view) (all2_zip x'.view) ?_⟩
  rintro ⟨z, e⟩ ⟨z', e'⟩ ⟨_, _⟩ ⟨_, _⟩ _ t ⟨i, rfl⟩ ⟨j, rfl⟩
  have a := shn x.p i; have b := shn x'.p j
  have op : ∀ {s t z e}, SOk t → SLe t s → ShN g t z e → ∀ k r, e = .opened k r → (t.t.plan r).q = (s.t.plan r).q ∧ runK t (s.t.plan r).q.me := fun h l a k r e => by
    subst e; have q := ((l r (no_lt a.2.1.1)).2.2.2.2.2 a.2.1.1 a.2.1.2).2; exact ⟨q.symm, q ▸ (cln_run h a.2.1).2⟩
  exact ⟨hC ▸ ⟨Bool.eq_iff_iff.2 ⟨fun s => (t.1 s).1, t.2.1⟩, fun s => tgs_eq (t.1 s).2 (fun _ => leaf_flat) fun _ => leaf_flat⟩, fun Q hQ ho =>
    show_dpA (c := c.cut _ _ _ _) D.ok (al_cut ▸ hy :) S hs (br_cut f q B ⟨rfl, rfl, rfl⟩) (br_cut f' q' B' ⟨rfl, rfl, rfl⟩)
      (fun _ _ e => hQ _ _ (.base (by unfold RC at e; rw [al_cut] at e; exact e))) o oc hC ht
      (fun a y y' e e' => by rw [anc_ht x.k e, anc_ht x'.k e', ht]) i j ho
      (fun s => ⟨(t.1 s).1, TallyMatch.MoveVerdicts.imp (t.1 s).2 fun y m y' m' k => cov_cut k (erl x.p.ok (a.1 y m)) (erl x'.p.ok (b.1 y' m'))⟩) t.2.1
      fun s => xm_cut (t.2.2 s) (op x.p.ok q.le.1 a) (op x'.p.ok q'.le.1 b)⟩
/-- the same without deliveries -/
theorem pasC {w' : World (cD lt' P two Kc)} (D : DialOk g P) (a : Fol accts roles g w) (b : Fol accts roles g w') (H : HK g roles w.ev.reverse w'.ev.reverse) :
    ∃ S : List Ev → List Ev → Term → Term → Prop,
      (∀ (u v : World (cD lt P two Kc)) (u' v' : World (cD lt' P two Kc)), Fol accts roles g u → Fol accts roles g u' → Pf g u v → Pf g u' v' →
        ∀ x y, S u.ev u'.ev x y → S v.ev v'.ev x y) ∧
      ∀ u u', Fol accts roles g u → Fol accts roles g u' → Pf g u w → Pf g u' w' → u.ev.length = u'.ev.length →
        (∀ (i : Nat) x y, i < u.hkeys.length → i < u'.hkeys.length → w.hkeys[i]? = some x → w'.hkeys[i]? = some y → C2 (S u.ev u'.ev) x y) →
        BiU (S u.ev u'.ev) ∧ (Rect accts w.ev → Rect accts w'.ev → ∀ x y, C2 (S u.ev u'.ev) x y →
          (acctOf (cD lt P two Kc) (symEnv accts roles lt) x).isSome = (acctOf (cD lt' P two Kc) (symEnv accts roles lt') y).isSome) ∧ (u.ev.map hbit = u'.ev.map hbit → u.nodes.length = u'.nodes.length ∧ All2 (Ent accts roles (S u.ev u'.ev) u u') (zv g u) (zv g u')) := by
  have nd : ∀ {x : List Ev}, actv g x = true → x.map isD = .replicate x.length false := fun p => List.map_eq_replicate_iff.2 fun e m => by
    cases e <;> first | rfl | exact absurd m (act_nodlv p _ _ _)
  obtain ⟨S, m, k⟩ := pasD D a.toD b.toD H fun e => by rw [nd a.pas, nd b.pas, e]
  exact ⟨S, fun u v u' v' f f' => m u v u' v' f.toD f'.toD, fun u u' f f' p p' l h => k u u' f.toD f'.toD p p' l h fun _ _ _ e => by rw [f.got.1] at e; cases e⟩
#print axioms pasD
#print axioms pasC
#print axioms pf_of
end LedgerRules.Priv.DeliverySim.PostAnswers
