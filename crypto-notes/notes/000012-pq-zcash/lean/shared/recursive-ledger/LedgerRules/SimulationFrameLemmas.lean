import LedgerRules.SimulationInterface
/-! The simulation proof: CoreLeakView.run step by step, what later moves keep, frame lemmas. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat}
theorem all2_imp {R S : α → β → Prop} {l m} (h : All2 R l m) (f : ∀ a b, R a b → S a b) : All2 S l m := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons (f _ _ p) ih
theorem all2_app {R : α → β → Prop} {l m l' m'} (h : All2 R l m) (k : All2 R l' m') : All2 R (l ++ l') (m ++ m') := by
  induction h with | nil => exact k | cons p _ ih => exact .cons p ih
theorem all2_len {R : α → β → Prop} {l m} (h : All2 R l m) : l.length = m.length := by induction h <;> simp [*]
theorem run_cons {e} (h : v.ev = e :: w.ev) : CoreLeakView.run g v.ev.reverse = CoreLeakView.lowerEv g (CoreLeakView.run g w.ev.reverse) e := by
  simp [h, CoreLeakView.run, List.foldl_append]
theorem ok_step (s : CoreLeakView.S) (e : Ev) : (CoreLeakView.lowerEv g s e).ok.length = s.ok.length + 1 := by
  have p : ∀ (s : CoreLeakView.S) k x n e o, (CoreLeakView.put? s k x n e o).ok.length = s.ok.length + 1 := fun s k x n e o => by unfold CoreLeakView.put?; split <;> rfl
  cases e <;> simp only [CoreLeakView.lowerEv] <;> (repeat' split) <;> first | rfl | exact p ..
theorem ok_len (x : List Ev) : (CoreLeakView.run g x).ok.length = x.length := by
  have : ∀ s : CoreLeakView.S, (x.foldl (CoreLeakView.lowerEv g) s).ok.length = s.ok.length + x.length := by
    induction x with | nil => intro; rfl | cons e r ih => intro s; rw [List.foldl_cons, ih, ok_step, List.length_cons]; omega
  simpa [CoreLeakView.run] using this {}
def okOf : Ev → Option Bool
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ _ c | .join _ _ _ _ c | .press _ _ c | .prove _ _ _ _ _ _ _ c | .agg _ _ _ _ _ c
  | .ask _ _ _ _ _ _ c | .block _ _ _ _ _ true c | .credit _ _ _ c => some c | _ => none
/-- the verdict of the last event -/
theorem agree_last {e c k r} (h : v.ev = e :: w.ev) (a : CoreLeakView.agrees g v.ev.reverse = true) (o : okOf e = some c)
    (q : (CoreLeakView.lowerEv g (CoreLeakView.run g w.ev.reverse) e).ok = k :: r) : k = some c := by
  have l := ok_len (g := g) v.ev.reverse
  unfold CoreLeakView.agrees at a; rw [run_cons h, q] at a l; rw [h] at a l
  simp only [List.reverse_cons, List.length_cons, List.length_append, List.length_reverse, List.length_nil] at a l
  rw [List.zip_append (by simp; omega), List.all_append, Bool.and_eq_true] at a
  have a := a.2; simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at a
  unfold okOf at o; split at o <;> cases o <;> simpa using a

variable (x : Ext w s τ v s' τ')
include x
theorem NB.mono {ns ms} (h : NB w s ns ms) : NB v s' ns ms := let ⟨l, a, p⟩ := h; ⟨l, all2_imp a x.nm, p⟩
theorem anc_mono {a y} (h : anc w a = some y) : anc v a = some y := by
  unfold anc at h ⊢; obtain ⟨n, e, k⟩ := Option.bind_eq_some_iff.1 h; rw [(x.node a n e).1]; exact k
theorem anc_eq {a} (l : a < w.nodes.length) : anc v a = anc w a := by
  unfold anc; rw [(x.node a _ (List.getElem?_eq_getElem l)).1, List.getElem?_eq_getElem l]
theorem nodes_le {a} (l : a < w.nodes.length) : a < v.nodes.length := (List.getElem?_eq_some_iff.1 (x.node a _ (List.getElem?_eq_getElem l)).1).1
omit x in
theorem Prv.congr {y y' : PlanRec (cD lt P two Kc)} (a : y'.plan = y.plan) (b : y'.p = y.p) (c : y'.req = y.req) {e f t st} (h : Prv y e f t st) :
    Prv y' e f t st := by unfold Prv at h ⊢; rw [a, b, c]; exact h
theorem FM.mono {y e} (h : FM w s y e) : FM v s' y e := by
  obtain ⟨r, z, st, c, t, f, p, a⟩ := h; obtain ⟨z', c', e1, e2, e3, t', q⟩ := x.cl r z c
  exact ⟨r, z', st, c', t' t, by rw [f]; simp only [CoreLeakView.formOf, q], p.congr e1 e2 e3, anc_mono x a⟩
theorem SM.mono {a b} (h : SM w s τ a b) : SM v s' τ' a b :=
  let ⟨p, q, o, t, k, f, m⟩ := h; ⟨p, q, o, x.tau _ _ t, k, all2_imp f fun _ _ => FM.mono x, m⟩
theorem Show.mono (p : SimP E w s) {z e d} (h : Show E g w s τ z e d) : Show E g v s' τ' z e d := by
  cases h with
  | @press r y to c => obtain ⟨z', c', e1, _, _, _, q⟩ := x.cl r y c; rw [← q, ← e1]; exact .press to c'
  | @plan r y b ss c k => obtain ⟨z', c', e1, e2, _, _, q⟩ := x.cl r y c; rw [← e1, ← e2] at k; rw [← q, ← e1]; exact .plan c' k
  | @job r y fee a b st to c l k =>
    obtain ⟨z', c', e1, e2, e3, _, q⟩ := x.cl r y c; rw [← q]
    exact .job to c' (nodes_le x l) (by rw [(x.node a _ (List.getElem?_eq_getElem l)).2]; exact k.congr e1 e2 e3)
  | send to a b => exact .send to (a.mono x) (b.mono x)
  | block par e a b p => exact .block par e (all2_imp a fun _ _ => SM.mono x) (b.mono x) p
  | ask to srv sess xs birth lo hi b cnt k =>
    refine .ask to srv sess xs birth lo hi b cnt fun q m n u => ?_
    obtain ⟨i, e⟩ := k q m n u
    have := p.ref i; rw [e] at this; obtain ⟨m, f⟩ := Option.isSome_iff_exists.1 this.symm
    obtain ⟨j, a, _⟩ := x.nm n m ⟨i, e, f⟩; exact ⟨j, a⟩
  | seed p a => exact .seed p (a.mono x)
  | note a => exact .note (x.nm _ _ a)
  | pk a => exact .pk a
  | pak a => exact .pak a
  | host a => exact .host a
  | _ => constructor
theorem NodeOk.mono {n} (h : NodeOk w n) : NodeOk v n :=
  ⟨h.st, h.len, h.idx, fun d a e => ⟨nodes_le x (h.up d a e).1, (anc_eq x (h.up d a e).1).trans (h.up d a e).2⟩⟩
omit x
theorem sim_of_post (h : Sim E g w s τ) (p : Post E g w s τ v) :
    Sim E g v (CoreLeakView.run g v.ev.reverse) (if v.packs.length = w.packs.length then τ else τ ++ [w.t]) := by
  obtain ⟨τ', z, e, d, a, b, x, o1, o2, o3, k, u⟩ := p
  obtain rfl : τ' = if v.packs.length = w.packs.length then τ else τ ++ [w.t] := by
    split
    · have l : τ'.length = τ.length := by rw [b.tau.1, h.k.tau.1]; assumption
      exact List.ext_getElem l fun i p q => (List.getElem?_eq_some_iff.1 (x.tau i _ (List.getElem?_eq_getElem q))).2
    · exact u ‹_›
  exact ⟨a, b, by rw [o1, o2]; simp [h.ex], by rw [o1, o2, o3]; exact .cons k (all2_imp h.view fun _ _ => Show.mono x h.p)⟩

/-- plans and notes stand still -/
structure SameP (a v : World (cD lt P two Kc)) (b s' : CoreLeakView.S) : Prop where
  w : v.plans = a.plans ∧ v.got = a.got
  s : s'.t.plans = b.t.plans ∧ s'.aux = b.aux ∧ s'.t.got = b.t.got
  n : v.hkeys = a.hkeys ∧ s'.seeds = b.seeds
theorem SameP.plan (h : SameP w v s s') : s'.t.plan = s.t.plan ∧ v.plan? = w.plan? := by
  constructor <;> funext i <;> simp only [Tab.plan, World.plan?, h.s, h.w]
theorem SameP.ref (h : SameP w v s s') : CoreLeakView.ref s' = CoreLeakView.ref s := by
  funext i; cases i
  · unfold CoreLeakView.ref; rw [h.plan.1, h.s.2.1]
  · unfold CoreLeakView.ref; rw [h.plan.1]
  · simp only [CoreLeakView.ref, Tab.ref, h.s]
theorem SameP.note (h : SameP w v s s') : noteAt v = noteAt w := by
  funext i; cases i <;> simp only [noteAt, h.plan.2, h.w]
theorem SameP.ext (h : SameP w v s s') (n : ∀ a n, w.nodes[a]? = some n → v.nodes[a]? = some n ∧ CoreLeakView.ht s' a = CoreLeakView.ht s a)
    (t : ∀ (v t : Nat), τ[v]? = some t → τ'[v]? = some t) : Ext w s τ v s' τ' :=
  ⟨fun _ _ => by unfold NM; rw [h.ref, h.note]; exact id, fun r y c => ⟨y, by unfold Cl; rw [h.plan.2]; exact c, rfl, rfl, rfl, id, by rw [h.plan.1]⟩, n, t⟩
theorem SameP.sc (h : SameP w v s s') : PassiveNames.scK s' = PassiveNames.scK s := by
  funext m; simp only [PassiveNames.scK, h.ref, PassiveNames.runK, PassiveNames.cfK, h.plan.1]
theorem SameP.more (h : SameP w v s s') (p : SimN E w s) : SimN E v s' := by
  have e3 : NM v s' = NM w s := by funext n m; simp only [NM, h.ref, h.note]
  refine ⟨fun k x e => ?_, h.n.1 ▸ p.hk, by rw [h.n.2, h.ref, h.plan.2]; exact p.seeds⟩
  have z := p.plan k x (h.plan.2 ▸ e)
  exact ⟨let ⟨t, d, o, a, b, c⟩ := z.frm; ⟨t, d, o, a, by simp only [PassiveNames.ordK, PassiveNames.ax, h.plan.1, h.s.2.1]; exact b, by simp only [PassiveNames.ax, h.s.2.1]; exact c⟩, by simp only [PassiveNames.ax, h.plan.1, h.s.2.1]; exact z.len, by rw [e3, h.plan.1]; exact z.ins,
    by simp only [KeyM, SeedM, PassiveNames.ax, h.s.2.1, h.plan.1, h.n]; exact z.outs, by simp only [KeyM, h.plan.1, h.n]; exact z.chg,
    by simp only [PassiveNames.x1K, PassiveNames.ax, h.s.2.1]; exact z.x1, h.plan.1 ▸ z.cap⟩
theorem GotM.mono (p : GotM E w s) (a : v.got = w.got) (b : s'.t.got = s.t.got) (c : Apart v) : GotM E v s' := ⟨by rw [a, b]; exact p.m, by rw [a, b]; exact p.cls, c⟩
theorem got_nil0 (p : SimP E w s) {x} (q : s = CoreLeakView.run g x) (n : ∀ a b c, .deliver a b c ∉ x) : w.got = [] ∧ s.t.got = [] :=
  have e : s.t.got = [] := q ▸ (PassiveNames.got_out x).2 n; ⟨List.eq_nil_of_length_eq_zero ((all2_len p.got.m).symm.trans (congrArg _ e)), e⟩
theorem got_nil (p : SimP E w s) (q : s = CoreLeakView.run g w.ev.reverse) (a : pasv w.ev = true) : w.got = [] ∧ s.t.got = [] :=
  got_nil0 p q fun _ _ _ m => by cases List.all_eq_true.1 a _ (List.mem_reverse.1 m)
theorem pre_nil {accts roles m} (h : Pre g w s accts roles τ m v) : w.got = [] ∧ s.t.got = [] :=
  let ⟨_, r⟩ := h.reach; got_nil h.sim.p h.eq (List.all_eq_true.2 fun e k => List.all_eq_true.1 h.pas.1 e ((step_ok (run_inv r) h.step).le.ev.subset k))
theorem pre_apart {accts roles m} (h : Pre g w s accts roles τ m v) (e : v.got = w.got) : Apart v := fun _ k => absurd ((e.trans (pre_nil h).1) ▸ k) List.not_mem_nil
theorem SameP.sim (h : SameP w v s s') (p : SimP E w s) (b : s'.t.bad = v.bad) (o : s.t.out.length ≤ s'.t.out.length)
    (c : ∀ y ∈ s'.t.credits, y ∈ s.t.credits ∨ ∃ m, PassiveNames.scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1) : SimP E v s' := by
  refine ⟨by rw [h.s.1, h.s.2.1, h.w.1]; exact p.len, fun r y e => ?_, fun r e => ?_, by rw [h.ref, h.note]; exact p.ref,
    p.got.mono h.w.2 h.s.2.2 (by unfold Apart; rw [h.w.2, h.plan.2]; exact p.got.apart), b, ⟨by rw [h.s.1, h.s.2.1]; exact p.ok.len, by unfold PassiveNames.GotN; rw [h.s.2.2]; exact p.ok.got, fun y m => ?_, fun k e => ?_, fun y m => ?_⟩, h.more p.more⟩
  · rw [h.plan.2] at e; have := p.yes r y e
    exact ⟨by rw [h.plan.1]; exact this.st, this.sg, this.id, by rw [h.plan.1, h.s.2.1]; exact this.hd⟩
  · rw [h.plan.2] at e; rw [h.plan.1]; exact p.no r e
  · rw [h.s.1] at m; have := p.ok.src y m; omega
  · rw [h.plan.1] at e ⊢; have := p.ok.plan k e; unfold PassiveNames.ax at this ⊢; rw [h.s.2.1]
    exact ⟨this.q, this.f, this.chg, this.cap, this.slot, by rw [h.sc]; exact this.act, this.ord⟩
  · rw [h.sc]; exact (c y m).elim (p.ok.cred y) id
/-- packs, blocks and mail stand still -/
theorem simK_frame (k : SimK w s τ) (x : Ext w s τ v s' τ) (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox)
    (b : s'.t.out.length = s.t.out.length + 1 ∧ s'.t.packs = s.t.packs ∧ s'.anc = s.anc ∧ s'.t.nodes = s.t.nodes ∧ s'.t.inbox = s.t.inbox) : SimK v s' τ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a; obtain ⟨b1, b2, b3, b4, b5⟩ := b
  have e1 : s'.t.pack = s.t.pack := by funext i; simp only [Tab.pack, b2]
  have e2 : v.pack? = w.pack? := by funext i; simp only [World.pack?, a3]
  have e3 : s'.t.node = s.t.node := by funext i; simp only [Tab.node, b4]
  have e4 : anc v = anc w := by funext i; simp only [anc, a4]
  refine ⟨⟨by rw [a1, b1, k.t.1], a2.trans k.t.2⟩, ⟨a3 ▸ k.tau.1, k.tau.2.1, fun t m => by have := k.tau.2.2 t m; omega⟩, by rw [b2, b3, b4, a3, a4]; exact k.len,
    e1 ▸ k.own, fun u y e => ?_, fun u e => e1 ▸ k.no u (e2 ▸ e), fun i n e => ?_, ?_⟩
  · rw [e2] at e; have := k.yes u y e; unfold CoreLeakView.ents at this ⊢; rw [e1, b3]; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · rw [a4] at e; have := k.node i n e; unfold CoreLeakView.cls at this ⊢; rw [e3, e4, a4]; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · obtain ⟨l, p, q⟩ := k.box; rw [b5, a5]; exact ⟨l, all2_imp p fun _ _ z => ⟨z.1, x.nm _ _ z.2⟩, q⟩
/-- a move that only shows something -/
theorem post_show {e z ex d} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev) (hs : s' = CoreLeakView.lowerEv g s e) (p : SameP w v s s')
    (a : v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) (vw : v.view = d :: w.view)
    (b : s'.t.out = z :: s.t.out ∧ s'.t.packs = s.t.packs ∧ s'.anc = s.anc ∧ s'.t.nodes = s.t.nodes ∧ s'.t.inbox = s.t.inbox) (bx : s'.ex = ex :: s.ex)
    (bad : s'.t.bad = v.bad) (c : ∀ y ∈ s'.t.credits, y ∈ s.t.credits ∨ ∃ m, PassiveNames.scK s m ∧ m.id = y.2.1 ∧ m.key = some y.1)
    (k : Show E g w s τ z ex d) : Post E g w s τ v := by
  have x : Ext w s τ v s' τ := p.ext (fun i n e => ⟨a.2.2.2.1 ▸ e, by simp only [CoreLeakView.ht, Tab.node, b.2.2.2.1]⟩) fun _ _ => id
  unfold Post; rw [run_cons ev, ← q, ← hs]
  exact ⟨τ, z, ex, d, p.sim h.p bad (by simp [b.1]) c, simK_frame h.k x a ⟨by simp [b.1], b.2⟩, x, b.1, bx, vw, k.mono x h.p, fun n => absurd (congrArg _ a.2.2.1) n⟩
end LedgerRules.Priv.DeliverySim
