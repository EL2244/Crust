import LedgerRules.HostileShowMoves
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
/-! The simulation proof with hostile objects: frames, moves that only show something. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
open LedgerRules.BuiltQuadSlot LedgerRules.Priv.DeliverySim.PostAnswers
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts : List Acct} {roles : List LedgerRules.Role}
def Gr (w v : World (cD lt P two Kc)) : Prop := w.ev ⊆ v.ev ∧ ∀ u k, w.pack? u = some k → v.pack? u = some k
theorem Off.mono (y : Gr w v) {u k} (h : Off w u k) : Off v u k := ⟨h.1.imp fun _ m => y.1 m, y.2 _ _ h.2⟩
theorem HF.mono (x : Ext w s τ v s' τ') {fs} (h : HF w s fs) : HF v s' fs := fun f m => by
  obtain ⟨r, z, c, k⟩ := h f m; obtain ⟨z', c', _, _, _, _, q⟩ := x.cl r z c
  exact ⟨r, z', c', by simp only [CoreLeakView.formOf, q]; exact k⟩
theorem Show.mono (x : Ext w s τ v s' τ') (y : Gr w v) (p : SimP E w s) {z e d} (h : Show E g w s τ z e d) : Show E g v s' τ' z e d := by
  cases h with
  | carryOver h => exact .carryOver (h.mono x p)
  | pressX p q a => exact .pressX p q a
  | answer => exact .answer _
  | credit b => exact .credit b
  | offer a b c => exact .offer (a.mono y) (x.tau _ _ b) (c.mono x)
  | forgeNo => exact .forgeNo _ _
  | forge t b a c => exact .forge t b (a.mono x) (c.mono x)
  | mixed t b a c d bp => exact .mixed t b (all2_imp a fun _ _ k => k.imp (SM.mono x) fun ⟨u, k, o, p, q, r⟩ => ⟨u, k, o.mono y, p, q, x.tau _ _ r⟩) (c.mono x) (d.mono x) bp
theorem act_head {e} (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (a : actv g v.ev = true) : actE s e = true := by
  rw [ev, actv, Bool.and_eq_true] at a; exact q ▸ a.1
theorem act_headD {e} (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (a : actd g v.ev = true) : actD s e = true := by
  rw [ev, actd, Bool.and_eq_true] at a; exact q ▸ a.1
theorem pre_apart {m} (h : Pre g w s accts roles τ m v) (e : v.got = w.got) : Apart v := h.more.1
theorem gr_same {e} (ev : v.ev = e :: w.ev) (a : v.packs = w.packs) : Gr w v := ⟨ev ▸ List.subset_cons_self .., fun u k => by simp only [World.pack?, a]; exact id⟩
theorem sim_of_post (h : Sim E g w s τ) (y : Gr w v) (p : Post E g w s τ v) :
    Sim E g v (CoreLeakView.run g v.ev.reverse) (if v.packs.length = w.packs.length then τ else τ ++ [w.t]) := by
  obtain ⟨τ', z, e, d, a, b, x, o1, o2, o3, k, u⟩ := p
  obtain rfl : τ' = if v.packs.length = w.packs.length then τ else τ ++ [w.t] := by
    split
    · have l : τ'.length = τ.length := by rw [b.tau.1, h.k.tau.1]; assumption
      exact List.ext_getElem l fun i p q => (List.getElem?_eq_some_iff.1 (x.tau i _ (List.getElem?_eq_getElem q))).2
    · exact u ‹_›
  exact ⟨a, b, by rw [o1, o2]; simp [h.ex], by rw [o1, o2, o3]; exact .cons k (all2_imp h.view fun _ _ => Show.mono x y h.p)⟩

theorem simK_frame (k : SimK w s τ) (x : Ext w s τ v s' τ) {ev} (y : v.ev = ev :: w.ev) (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox)
    (b : s'.t.out.length = s.t.out.length + 1 ∧ s'.t.packs = s.t.packs ∧ s'.anc = s.anc ∧ s'.t.nodes = s.t.nodes ∧ s'.t.inbox = s.t.inbox) : SimK v s' τ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a; obtain ⟨b1, b2, b3, b4, b5⟩ := b
  have e1 : s'.t.pack = s.t.pack := by funext i; simp only [Tab.pack, b2]
  have e2 : v.pack? = w.pack? := by funext i; simp only [World.pack?, a3]
  have e3 : s'.t.node = s.t.node := by funext i; simp only [Tab.node, b4]
  have e4 : anc v = anc w := by funext i; simp only [anc, a4]
  refine ⟨⟨by rw [a1, b1, k.t.1], by rw [a2, e1]; exact k.t.2⟩, ⟨a3 ▸ k.tau.1, k.tau.2.1, fun t m => by have := k.tau.2.2 t m; omega⟩, by rw [b2, b3, b4, a3, a4]; exact k.len,
    fun u m => ?_, fun u y e o => ?_, fun u e => e1 ▸ k.no u (e2 ▸ e), fun i n e => ?_, ?_⟩
  · obtain ⟨z, p, q⟩ := k.off u (a2 ▸ m); unfold CoreLeakView.ents at q ⊢; rw [e1, b3]; exact ⟨z, p.mono (gr_same y a3), q⟩
  · rw [e2] at e; have := k.yes u y e (e1 ▸ o); unfold CoreLeakView.ents at this ⊢; rw [e1, b3]; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · rw [a4] at e; have := k.node i n e; unfold CoreLeakView.cls at this ⊢; rw [e3, e4, a4]; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · obtain ⟨l, p, q⟩ := k.box; rw [b5, a5]; exact ⟨l, all2_imp p fun _ _ z => ⟨z.1, x.nm _ _ z.2⟩, q⟩
theorem post_showA {e z ex d} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (hs : s' = CoreLeakView.lowerEv g s e) (p : SameP w v s s')
    (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) (vw : v.view = d :: w.view)
    (b : s'.t.out = z :: s.t.out ∧ s'.t.packs = s.t.packs ∧ s'.anc = s.anc ∧ s'.t.nodes = s.t.nodes ∧ s'.t.inbox = s.t.inbox) (bx : s'.ex = ex :: s.ex)
    (bad : s'.t.bad = v.bad) (c : ∀ y ∈ s'.t.credits, y ∈ s.t.credits ∨ ∃ m, PassiveNames.scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1)
    (k : Show E g w s τ z ex d) : Post E g w s τ v := by
  have x : Ext w s τ v s' τ := p.ext (fun i n e => ⟨a.2.2.2.1 ▸ e, by simp only [CoreLeakView.ht, Tab.node, b.2.2.2.1]⟩) fun _ _ => id
  unfold Post; rw [run_cons ev, ← q, ← hs]
  exact ⟨τ, z, ex, d, p.sim h.p bad (by simp [b.1]) c, simK_frame h.k x ev a ⟨by simp [b.1], b.2⟩, x, b.1, bx, vw, k.mono x (gr_same ev a.2.2.1) h.p, fun n => absurd (congrArg _ a.2.2.1) n⟩
theorem post_show {e z ex d} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (hs : s' = CoreLeakView.lowerEv g s e) (p : SameP w v s s')
    (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) (vw : v.view = d :: w.view)
    (b : s'.t.out = z :: s.t.out ∧ s'.t.packs = s.t.packs ∧ s'.anc = s.anc ∧ s'.t.nodes = s.t.nodes ∧ s'.t.inbox = s.t.inbox) (bx : s'.ex = ex :: s.ex)
    (bad : s'.t.bad = v.bad) (c : ∀ y ∈ s'.t.credits, y ∈ s.t.credits ∨ ∃ m, PassiveNames.scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1)
    (k : DeliverySim.QuadFileSlot.Show E g w s τ z ex d) : Post E g w s τ v := post_showA h q ev hs p a vw b bx bad c (.carryOver k)
macro "showsAc " h:ident : tactic => `(tactic| refine post_show ($h).sim ($h).eq rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
  ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by first | exact ($h).sim.p.bad | exact congrArg _ ($h).sim.p.bad) (fun _ => .inl) ?_)
theorem post_put {e k z no ex ok d} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (hs : CoreLeakView.lowerEv g s e = CoreLeakView.put? s k z no ex ok)
    (p : v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox)
    (vw : v.view = d :: w.view) (k : if no = 0 then DeliverySim.QuadFileSlot.Show E g w s τ z ex d else DeliverySim.QuadFileSlot.Show E g w s τ (.no z.to) (.why k) d) : Post E g w s τ v := by
  unfold CoreLeakView.put? at hs; split at hs <;> rename_i n <;> simp only [n, if_true, if_false] at k <;>
    exact post_show h q ev hs.symm ⟨⟨p.1, p.2.1⟩, ⟨rfl, rfl, rfl⟩, p.2.2.2, rfl⟩ a vw ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (h.p.bad.trans p.2.2.1.symm) (fun _ => .inl) k
theorem post_nop (h : Pre g w s accts roles τ .nop v) : Post (symEnv accts roles lt) g w s τ v := by
  cases h.step; showsAc h; exact .hid
theorem post_reveal {x} (h : Pre g w s accts roles τ (.reveal x) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; split at st; · cases st
  rename_i ok; rw [Bool.not_eq_true', Bool.not_eq_false] at ok
  cases x <;> simp only [Option.some.injEq] at st
  case pk a => cases st; showsAc h; exact .pk (by simpa [revOk] using ok)
  case pak a => cases st; showsAc h; exact .pak (by simpa [revOk] using ok)
  case host a => cases st; showsAc h; exact .host (by simpa [revOk] using ok)
  case nseed k => cases st; showsAc h; exact .nseed k
  case disk p d => cases st; have := h.pas.1; simp [actd, actD, actE, World.emit] at this
  case seed p =>
    cases st; showsAc h
    obtain ⟨l, a, q⟩ := h.sim.k.box
    have me : ∀ (l : List (cD lt P two Kc).Note) a, a ∈ l.eraseDups ↔ a ∈ l := fun _ _ => List.mem_eraseDups
    refine .seed p (nb_of_mem h.uq (nodup_erase _) (nodup_erase (α := (cD lt P two Kc).Note) _) (fun n m => ?_) fun n m => ?_) <;>
      simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at m ⊢
    · obtain ⟨y, ⟨m, e⟩, rfl⟩ := m; obtain ⟨z, u, k⟩ := all2_l a y m
      exact ⟨z.2.1, (me _ _).2 (List.mem_filterMap.2 ⟨z, q.mem_iff.1 u, by simp [← k.1, e]⟩), k.2⟩
    · obtain ⟨z, m, e⟩ := List.mem_filterMap.1 ((me _ _).1 m); obtain ⟨y, u, k⟩ := all2_r a z (q.mem_iff.2 m)
      split at e <;> cases e; exact ⟨y.2.1, ⟨y, ⟨u, by simpa [k.1] using ‹(z.1.1 == p) = true›⟩, rfl⟩, k.2⟩
  case note i =>
    cases st; refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    have := h.sim.p.ref i
    cases e : noteAt w i <;> simp only [e, Option.isSome] at this <;> simp only [why_zero, this] <;> simp
    · exact .no4
    · exact .note ⟨i, Prod.ext rfl this, e⟩
  case plan r =>
    split at st <;> rename_i e <;> cases st <;> refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    · rw [if_neg fun z => by obtain ⟨x, c⟩ := (cl_iff h.sim.p r).1 z; rw [cl_filter.2 c] at e; cases e]; exact .no4
    · rename_i y; have c := cl_filter.1 e; have m := h.sim.p.yes r y c.1
      rw [if_pos ((cl_iff h.sim.p r).2 ⟨_, c⟩), show decide ((s.t.plan r).signed > 0) = y.txid.isSome by simp [m.st.2.2.2.1]]
      refine .plan c ?_
      have := m.sg; cases t : y.txid <;> simp only [t] at this ⊢
      · exact this
      · exact this.2.2
theorem post_credit {a i d tip} (h : Pre g w s accts roles τ (.credit a i d tip) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, hn, st⟩ := bind_some st
  generalize hk : Option.getD _ _ = k at st; obtain ⟨ok, dk⟩ := k; simp only [pure, Option.some.injEq] at st
  have ev : v.ev = .credit a i tip ok :: w.ev := by cases st; cases ok <;> rfl
  obtain ⟨b, lo, hb⟩ := low_credit (g := g) (s := s) a i tip ok
  obtain rfl : b = ok := Option.some.inj (agree_last (r := s.ok) ev h.ob.2 rfl (by rw [← h.eq, lo]; cases b <;> rfl))
  refine post_showA (d := v.view.headD .nil) (z := crZ s a tip b i) (ex := .nil) h.sim h.eq ev lo.symm ⟨by cases st; cases b <;> exact ⟨rfl, rfl⟩, by cases b <;> exact ⟨rfl, rfl, rfl⟩, by cases st; cases b <;> exact ⟨rfl, rfl⟩⟩
    (by cases st; cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (by cases st; cases b <;> rfl) (by cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by cases b <;> rfl) (by cases st; cases b <;> exact h.sim.p.bad) (fun y m => ?_) ?_
  · cases b; exact .inl m
    rcases List.mem_cons.1 m with rfl | m
    · exact .inr ⟨_, PassiveNames.ref_sc h.sim.p.ok (i := i) (Prod.ext rfl (hb rfl).1), rfl, (hb rfl).2⟩
    · exact .inl m
  · cases i with
    | got k =>
      have := h.more.2 a k d tip n rfl hn; cases st; dsimp only [World.emit, List.headD, crZ]; rw [← this]
      cases s.t.credited tip a (CoreLeakView.ref s (.got k)); exact .credit b; exact .carryOver .hid
    | _ => cases st; exact .carryOver .hid
theorem anc_hgt (k : SimK w s τ) {a y} (e : anc w a = some y) : y.1 = CoreLeakView.ht s a := by
  obtain ⟨n, p, q⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q
  have := k.node a n p; simp [CoreLeakView.ht, this.1, this.2.1.len.2.2]
theorem anc_at (k : SimK w s τ) {tip d a : Nat} {n an} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) (e : (ar n).ancs[n.chain.length - d]? = some an) :
    anc w (CoreLeakView.cls s a) = some (an.n, an.word (symOps lt) P) ∧ anc w a = anc w (CoreLeakView.cls s a) ∧ CoreLeakView.cls s a < w.nodes.length ∧ an.n = n.chain.length - d := by
  have o := (k.node tip n t).2.1; have u := o.up d a p; have c := (k.node a _ (List.getElem?_eq_getElem u.1)).2.2
  exact ⟨by rw [c.2, u.2, e, o.idx _ _ e]; rfl, c.2.symm, c.1, o.idx _ _ e⟩
theorem prove_out (k : SimK w s τ) {tip d a : Nat} {n} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) (sm : ∀ j ≤ n.chain.length, P.x j + 1 < 2 ^ 64)
    {x : PlanRec (cD lt P two Kc)} {fee pk st} (c : fee ≤ x.req.cap)
    (e : prove (symOps lt) P (hx P two Kc) (ar n) (keyT x.p 2) x.plan [] fee (n.chain.length - d) = some (pk, st)) :
    ∃ b y, pk = [(b, y)] ∧ anc w (CoreLeakView.cls s a) = some y ∧ anc w a = some y ∧ CoreLeakView.cls s a < w.nodes.length ∧ Prv x (P.x y.1) fee b st := by
  obtain ⟨an, u, e⟩ := Option.bind_eq_some_iff.1 e; have q := anc_at k t p u
  obtain ⟨_, b, rfl, _⟩ := with_shape e
  exact ⟨b, _, rfl, q.1, q.2.1.trans q.1, q.2.2.1, an, _, _, _, e, rfl, sm _ (by have := q.2.2.2; dsimp only; omega), c⟩
theorem post_send {u to_} (h : Pre g w s accts roles τ (.send u to_) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; split at st; · cases st
  simp only [Option.some.injEq] at st; split at st <;> rename_i e
  · cases st; refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
    rw [if_neg (h.sim.k.no u e)]; exact .no2 to_
  · rename_i k; have ow := act_headD (e := .send u to_) h.eq (by generalize sees _ to_ = b at st; cases b <;> cases st <;> rfl) h.pas.1
    obtain ⟨a, b, c⟩ := h.sim.k.yes u k e (by simpa [actD, actE] using ow)
    have o := owed_nb h.sim.p h.uq b.2.2.2.2; rw [← b.1] at o
    rw [c] at st
    split at st <;> cases st <;> refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ <;> rw [if_pos a] <;> exact .send to_ b o
theorem post_job {r tip fee d to_} (h : Pre g w s accts roles τ (.job r tip fee d to_) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨a, p, st⟩ := bind_some st
  generalize hk : Option.getD _ _ = k at st; obtain ⟨D, ss⟩ := k; simp only [pure, Option.some.injEq] at st
  have F : v.ev = .job r tip fee a to_ :: w.ev ∧ (v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) ∧ (v.t = w.t + 1 ∧ v.taint = w.taint ∧
      v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) ∧ v.view = shown (symEnv accts roles lt) to_ (.cons D (docSigs ss)) :: w.view := by
    split at st <;> cases st <;> exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  cases e : (w.plan? r).filter (·.closed) with
  | none =>
    have z : ¬why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] = 0 := fun z => by obtain ⟨x, c⟩ := (cl_iff h.sim.p r).1 z; rw [cl_filter.2 c] at e; cases e
    rw [e] at hk; cases hk
    refine post_put h.sim h.eq F.1 (if_neg fun q => z ?_) F.2.1 F.2.2.1 F.2.2.2 (by rw [if_neg z]; exact .no3 to_)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q; simp [why_zero, q.1]
  | some x =>
    have c := cl_filter.1 e; have m := (h.sim.p.yes r x c.1).st; have ob := h.ob.1 n a x t p c
    rw [e] at hk; have hD := (core_job (lt := lt) (P := P) (Hs := hx P two Kc) (p := x.plan) (fun _ => 0) (keys (cD lt P two Kc) (symEnv accts roles lt) x.p) n.chain x.sigs fee d).symm.trans (congrArg Prod.fst hk)
    obtain rfl : [] = ss := congrArg Prod.snd hk
    cases q : prove (symOps lt) P (hx P two Kc) (ar n) (keyT x.p 2) x.plan [] fee (n.chain.length - d) with
    | none =>
      rw [q] at ob; erw [q] at hD; cases hD
      refine post_put (k := 1) (z := .job to_ default 0) (no := 1) (ex := .nil) (ok := none) h.sim h.eq F.1 (if_pos ?_) F.2.1 F.2.2.1 F.2.2.2 (.no1 to_)
      simpa [m.1, m.2.2.1, c.2] using ob
    | some y =>
      rw [q] at ob; erw [q] at hD; cases hD; have ob := ob.2 rfl
      obtain ⟨b, y', _, a1, _, a3, pv⟩ := prove_out h.sim.k t p (fun _ => x_small h.d.ok h.pas.2 (F.2.2.1.2.2.2.1 ▸ t)) (provable_cap h.sim.p c.1 ob) q
      refine post_put h.sim h.eq F.1 (if_neg (by simp [ob])) F.2.1 F.2.2.1 F.2.2.2 ?_
      rw [if_pos ((cl_iff h.sim.p r).2 ⟨x, c⟩)]; exact .job to_ c a3 (anc_hgt h.sim.k a1 ▸ pv)
theorem post_ask {a i d tip pol to_} (h : Pre g w s accts roles τ (.ask a i d tip pol to_) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨_, md, st⟩ := bind_some st
  simp only [pure, Option.some.injEq] at st; have ag := h.ob.2; have ob := h.ob.1 n
  cases st
  have ag := agree_last (w := w) (k := some (s.t.credited tip a (CoreLeakView.ref s i))) (r := s.ok) rfl ag rfl (by rw [← h.eq]; simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split <;> rfl)
  refine post_put h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  cases e : (noteAt w i).filter (credited w n a) <;> rw [e] at ag <;> injection ag with ag
  · rw [if_neg (by simp [why_zero, ag])]; exact .no2 to_
  · rename_i m; rw [Option.filter_eq_some_iff] at e
    have ag : s.t.credited tip a (CoreLeakView.ref s i) = true := ag
    have rf : (CoreLeakView.ref s i).2 = true := by rw [h.sim.p.ref, e.1]; rfl
    rw [if_pos (by simp [why_zero, ag])]
    suffices q : ∀ D D' z ex, DeliverySim.QuadFileSlot.Show (symEnv accts roles lt) g w s τ z ex (shown _ to_ D) → D = D' → DeliverySim.QuadFileSlot.Show (symEnv accts roles lt) g w s τ z ex (shown _ to_ D') by
      refine q _ _ _ _ (.ask _ _ _ _ _ _ _ _ _ fun y u k z => ⟨i, Prod.ext ?_ rf⟩) ?_
      · simp only [List.mem_append, List.mem_flatMap, List.mem_map] at u
        rcases u with u | ⟨_, u | ⟨_, _, rfl⟩, _, _, rfl⟩
        · split at u; obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; exact (List.mem_singleton.1 z).symm; cases u
        · split at u; cases List.mem_singleton.1 u; exact (List.mem_singleton.1 z).symm; cases u
        · dsimp only at z; split at z; exact (List.mem_singleton.1 z).symm; cases z
      · have d1 : ∀ j, (3 * j + 1) / 3 = j := by omega
        have d2 : ∀ j, (3 * j + 2) / 3 = j := by omega
        refine congrArg (fun l => dl (fun j : Nat => (.n j : Doc Term)) (List.mergeSort l)) ?_
        simp only [wants, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, d1, d2, List.map_id', ← ob m t e.1 e.2]
        congr 1
        · congr 1; cases pol.birth; rfl; cases s.t.born tip (CoreLeakView.ref s i).1 <;> simp
        · by_cases lo : pol.lo < pol.hi
          · rw [if_pos lo]; congr 1; cases pol.real <;> simp [Function.comp_def, List.map_const', List.replicate_succ]
          · have : (hx P two Kc).asks (if pol.birth then pol.lo else pol.lo + 2 - (hx P two Kc).kept) pol.hi = [] := by
              simp only [hx, hQuad, hGap, reads, List.filter_eq_nil_iff, List.mem_range]; intro j l; cases pol.birth <;> cases two <;> simp at l ⊢ <;> omega
            simp [this]
    intro D D' z ex k e; exact e ▸ k
theorem post_pressX {p q} (h : Pre g w s accts roles τ (.pressX p q) v) : Post (symEnv accts roles lt) g w s τ v := by
  obtain ⟨_, ok, st⟩ := bind_some h.step
  have k := Show.pressX (E := symEnv accts roles lt) (g := g) (w := w) (s := s) (τ := τ) p q (by have := guard_some.1 ok; simp at this; simpa using this.2)
  split at st <;> rename_i e <;> cases st <;> erw [e] at k <;>
    exact post_showA h.sim h.eq rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl h.sim.p.bad (fun _ => .inl) k
theorem post_answer {t d tip sp fs} (h : Pre g w s accts roles τ (.answer t d tip sp fs) v) : Post (symEnv accts roles lt) g w s τ v := by
  obtain ⟨_, _, st⟩ := bind_some h.step; obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st
  obtain ⟨_, _, st⟩ := bind_some st; cases st
  exact post_showA h.sim h.eq rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl h.sim.p.bad (fun _ => .inl) (.answer _)
end LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
