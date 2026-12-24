import LedgerRules.DraftLayoutWorld
import LedgerRules.SafeRun
/-! Join to the machine: every plan of a reachable world is a run of the wallet code; under faithful names
    the world of its words is well formed and each plan is laid out from it. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
variable {P : Par} {lt : Term → Term → Bool} {Hs : Hist} {low : Term → U} {accts : List Acct} {roles : List LedgerRules.Role}
abbrev cK (lt : Term → Term → Bool) (P : Par) (Hs : Hist) (low : Term → U) : Core Term := core (symOps lt) P Hs low
variable {w : World (cK lt P Hs low)} {G : Ghost (cK lt P Hs low)}
/-- the step whose coins a plan used -/
def tick (b : Birth (cK lt P Hs low)) : Nat := if b.tape = 0 then b.t else b.tape - 1
structure From (x : PlanRec (cK lt P Hs low)) (t : Nat) (d : Draft Term) (ord : List Nat) : Prop where
  run : Run P lt (keysOf lt x.p) x.req (.coin (3 * t) 0) none d ord (ordT d ord) ((wire d ord).all fun y => y.1.vr.isNone && !y.1.sp) true
    (low (coC d.ck (ordT d ord) 1) - d.hd.vbal) (d.hd.coin == 0) x.plan
  hd : x.plan.q.lo = 0 ∧ x.plan.nw = true ∧ x.plan.q.hd = { d.hd with As := x.plan.q.hd.As }
  ins : ∀ y ∈ x.req.ins, y.1.1 = x.p ∧ y.2.pk = pkT x.p y.1.2
  seeds : ∀ y ∈ x.req.outs, ∃ a b, y.2.2 = .coin a b ∧ (a % 3 = 2 ∨ a % 3 = 0 ∧ b % 2 = 1)
  shut : x.closed = true → x.plan.dr = { d with hd.memo := [], acts := [], ck := n2 0 0, au := x.plan.au }
  lane : d.hd.lane = n2 0 0
  call : ∃ live e, draft (symOps lt) P live (keysOf lt x.p) e x.req (.coin (3 * t) 0) [] none (n2 0 0) = some d
  outs : x.outs = align (c := cK lt P Hs low) d.outs x.req.outs
  opn : x.closed = false → ord = List.range d.acts.length ∧ x.plan.dr = { d with hd.memo := [] }
theorem plan_from (hP : P.Ok) (i : Inv (symEnv accts roles lt) w G) {r x} (h : w.plan? r = some x) :
    ∃ b ∈ G.B, b.r = r ∧ ∃ d ord, From x (tick b) d ord := by
  obtain ⟨b, mb, e, k⟩ := i.plan r x h
  have bo := i.born b mb
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := bo.made
  obtain ⟨s1, _, s3, _⟩ := k.same
  obtain ⟨_, g, e'⟩ := Option.map_eq_some_iff.1 pt
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 g
  injection e' with e'; subst e'
  have ins : ∀ y ∈ x.req.ins, y.1.1 = x.p ∧ y.2.pk = pkT x.p y.1.2 := fun y m => by
    rw [s3] at m; obtain ⟨q, j, _, c⟩ := fu y m
    obtain ⟨_, n, dk, bx, _, _, k, _⟩ := i.credit _ c
    have k : accept (symOps lt) P Hs (arch (symOps lt) P Hs n.chain) (keysOf lt y.1.1 y.1) y.2 = true := k
    simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, PK.pk, u] at k
    exact ⟨s1 ▸ q, by rw [s1, ← q]; exact k.1.1⟩
  have sd : ∀ y ∈ x.req.outs, ∃ a b, y.2.2 = .coin a b ∧ (a % 3 = 2 ∨ a % 3 = 0 ∧ b % 2 = 1) := fun y m => by
    have := List.mem_map_of_mem (f := (·.2)) m; rw [s3, bo.outs] at this
    obtain ⟨o, _, e⟩ := List.mem_map.1 this
    have e := congrArg Prod.snd e; dsimp only at e; split at e
    · exact ⟨_, _, e.symm, .inr ⟨by omega, by omega⟩⟩
    · exact ⟨_, _, e.symm, .inl (by omega)⟩
  rw [← s1, ← s3] at a
  have ou : b.x.outs = align (c := cK lt P Hs low) d.outs x.req.outs := by
    have D := (draft_ok hP.on a).1; have := (wire_len hP D (.refl _)).2.1
    have ne : d.acts.isEmpty = false := by cases e : d.acts; simp [wire, e] at this; rfl
    rw [bo.align, s3]; show align (c := cK lt P Hs low) (Plan.outs b.x.plan) _ = _
    unfold Plan.outs; rw [(close_lay P lt c).2.1]; simp only [ne]; rfl
  refine ⟨b, mb, e, d, ?_⟩
  cases cl : x.closed
  · have := run_close hP a c; rw [← k.opn cl] at this
    exact ⟨_, this.1 _ (.head _), this.2, ins, sd, by simp [cl], (draft_ok hP.on a).2, ⟨_, _, a⟩, by rw [← ou, k.opn cl], fun _ => ⟨rfl, by rw [k.opn cl]; exact (close_lay P lt c).2.1⟩⟩
  · obtain ⟨ps, hos, ord, j, _⟩ := k.join cl
    obtain ⟨_, e1, e2, _⟩ := close_lay P lt c
    have : ({ b.x.plan.dr with hd.memo := b.x.plan.q.hd.memo } : Draft Term) = d := by rw [e1, e2]
    rcases ite_some j with ⟨_, j⟩ | ⟨_, j⟩
    · rw [this] at j; obtain ⟨p, j, e⟩ := Option.map_eq_some_iff.1 j
      have := run_close hP a j
      exact ⟨ord, e ▸ this.1 _ (.tail _ (.head _)), e ▸ this.2, ins, sd, fun _ => by rw [← e, Plan.shut, (close_lay P lt j).2.1]; rfl, (draft_ok hP.on a).2,
        ⟨_, _, a⟩, by rw [← ou, k.same.2.2.2.2.1 cl]; exact (List.map_congr_left fun o _ => by cases o <;> rfl).trans (List.map_id _), by simp [cl]⟩
    · cases j
theorem from_join (hP : P.Ok) {x y : PlanRec (cK lt P Hs low)} {t d o l ord} (f : From x t d o) (cl : x.closed = false)
    (j : (cK lt P Hs low).join x.plan l ord = some y.plan) (e : y.p = x.p ∧ y.req = x.req ∧ y.outs = x.outs ∧ y.closed = true) : From y t d ord := by
  have : ({ x.plan.dr with hd.memo := x.plan.q.hd.memo } : Draft Term) = d := by rw [(f.opn cl).2, f.hd.2.2]
  rcases ite_some j with ⟨_, j⟩ | ⟨_, j⟩
  · rw [this] at j; obtain ⟨p, j, z⟩ := Option.map_eq_some_iff.1 j
    obtain ⟨_, _, a⟩ := f.call; have := run_close hP a j
    exact ⟨by rw [e.1, e.2.1, ← z]; exact this.1 _ (.tail _ (.head _)), z ▸ this.2, by rw [e.1, e.2.1]; exact f.ins, e.2.1 ▸ f.seeds,
      fun _ => by rw [← z, Plan.shut, (close_lay P lt j).2.1]; rfl, f.lane, by rw [e.1, e.2.1]; exact f.call, by rw [e.2.2.1, e.2.1]; exact f.outs, by simp [e.2.2.2]⟩
  · cases j
theorem From.congr {x y : PlanRec (cK lt P Hs low)} {t d o} (f : From x t d o) (e : y.p = x.p ∧ y.req = x.req ∧ y.outs = x.outs ∧ y.closed = x.closed ∧ y.plan = x.plan) :
    From y t d o := by
  obtain ⟨⟩ := x; obtain ⟨⟩ := y; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; exact ⟨f.run, f.hd, f.ins, f.seeds, f.shut, f.lane, f.call, f.outs, f.opn⟩
theorem cells_acts (co rho x1 f) : ∀ (ls : List (List Itm)) j s ow, (mkCells P co rho x1 f j s ow ls).flatMap (·.acts) = ls.flatten.map (·.1)
  | [], _, _, _ => rfl | l :: r, _, _, _ => by simp [mkCells, cells_acts co rho x1 f r]
theorem cells_fee (co rho x1 f) : ∀ (ls : List (List Itm)) j s ow, ls ≠ [] → (mkCells P co rho x1 f j s ow ls).getLast?.bind (·.fee) = f
  | [_], _, _, _, _ => rfl | _ :: l :: r, _, _, _, _ => by rw [mkCells, mkCells, List.getLast?_cons_cons, ← mkCells]; exact cells_fee co rho x1 f _ _ _ _ (by simp)
theorem flat_chunks {α : Type} (k c) : ∀ l : List α, (chunks k c l).flatten = l.take (c * k) := by
  induction c with
  | zero => simp [chunks]
  | succ c ih => intro l; rw [chunks, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, List.take_add]
/-- B gives names to the notes that plan x shows a device -/
structure Named (B : Base) (r : Nat) (x : PlanRec (cK lt P Hs low)) : Prop where
  own : B.own r = x.p ∧ (B.pl r).ext.coin = x.req.ext.coin
  acts : (x.plan.q.cells.flatMap (·.acts)).map (fun a => (a.sp, a.nt)) = (B.pl r).acts.map fun a => (a.spend, B.tw.kn a.n)
  fee : x.plan.q.fee = some (B.tw.pkw (B.pl r).chg, B.rcm (B.pl r).chg.cls, uu (B.pl r).cap, uu (B.kc r)) ∧
    B.psi (B.pl r).chg.cls = x.plan.prev.cell (val (symOps lt)) P
  w : (B.pl r).chg.v = (B.pl r).cap ∧ ∀ f, (B.cf r f).v = (B.pl r).cap - f
def argsOf : Term → List Term | .h _ a => a.args | _ => []
theorem args_ofList : ∀ l, (Term.ofList l).args = l | [] => rfl | _ :: l => congrArg _ (args_ofList l)
structure Dt (lt : Term → Term → Bool) (P : Par) (Hs : Hist) (low : Term → U) where
  x : PlanRec (cK lt P Hs low)
  t : Nat
  d : Draft Term
  ord : List Nat
/-- fr: no two plans used one coin (true with no tape). -/
theorem world_of (hP : P.Ok) (i : Inv (symEnv accts roles lt) w G) (fr : ∀ b ∈ G.B, ∀ b' ∈ G.B, tick b = tick b' → b.r = b'.r)
    (B : Base) (num : Nat → Nat) (ni : ∀ r s, B.run r → B.run s → num r = num s → r = s) (C : B.C = P.C) (so : ∀ r, B.hf r = true ∧ B.rs r = some r ∧ B.lo r = 0) (N : B.Names)
    (yes : ∀ r, B.run r → ∃ x, w.plan? (num r) = some x ∧ Named B r x) (no : ∀ r, ¬B.run r → (B.pl r).acts = []) :
    ∃ pre inj od tf ix gnd st, let B' : Base := { B with pre, inj, od, tf, ix, gnd, st }
      B'.tw.WF ∧ (∀ r, ∃ t, .coin (3 * t) 0 ∈ pre r) ∧ ∀ r x, B.run r → w.plan? (num r) = some x → ∃ t d ord, From x t d ord ∧
        Real P lt B' r x.req (.coin (3 * t) 0) none d ord x.plan := by
  classical
  have ch : ∀ r, ∃ y : Option (Dt lt P Hs low), (¬B.run r → y = none) ∧ (B.run r → ∃ z, y = some z) ∧
      ∀ z, y = some z → w.plan? (num r) = some z.x ∧ Named B r z.x ∧ (∃ b ∈ G.B, b.r = num r ∧ tick b = z.t) ∧ B.run r ∧ From z.x z.t z.d z.ord := fun r => by
    by_cases u : B.run r
    · obtain ⟨x, h, n⟩ := yes r u; obtain ⟨b, m, e, d, ord, f⟩ := plan_from hP i h
      refine ⟨some ⟨x, tick b, d, ord⟩, fun k => absurd u k, fun _ => ⟨⟨x, tick b, d, ord⟩, Eq.refl _⟩, fun z q => ?_⟩
      rw [← Option.some.inj q]; exact ⟨h, n, ⟨b, m, e, Eq.refl _⟩, u, f⟩
    · exact ⟨none, fun _ => Eq.refl _, fun k => absurd k u, fun z q => absurd q (Option.some_ne_none z).symm⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice ch
  have ck : ∀ r z, F r = some z → ∃ l, argsOf z.d.ck = keyT z.x.p 3 0 :: .coin (3 * z.t) 0 :: l ∧ z.d.ck = H DomainTagNumber.ck (argsOf z.d.ck) := fun r z e => by
    obtain ⟨l, k⟩ := ((hF r).2.2 z e).2.2.2.2.run.D.ck; rw [k]; exact ⟨l, args_ofList _, congrArg (H _) (args_ofList _).symm⟩
  refine ⟨fun r => ((F r).map fun z => argsOf z.d.ck).getD [.num r, .coin 0 0], fun r s e => ?_, fun r => ((F r).map fun z => ordT z.d z.ord).getD .nil,
    fun r => ((F r).map fun z => (wire z.d z.ord).all fun y => y.1.vr.isNone && !y.1.sp).getD false,
    fun r t => ((F r).map fun z => let i := (widx z.d z.ord).getD t 0; if i < z.x.req.ins.length then i else i - z.x.req.ins.length).getD 0,
    fun r => (F r).bind fun z => (wire z.d z.ord).findIdx? (·.2.2.2.2),
    fun r => ((F r).map fun z => (low (coC z.d.ck (ordT z.d z.ord) 1) - z.d.hd.vbal, z.d.hd.coin == 0, z.d.x1)).getD default, ?_⟩
  · cases a : F r <;> cases b : F s <;> simp only [a, b, Option.map, Option.getD] at e
    · simpa [Int.natCast_inj] using e
    · obtain ⟨_, k, _⟩ := ck _ _ b; rw [k] at e; cases e
    · obtain ⟨_, k, _⟩ := ck _ _ a; rw [k] at e; cases e
    · obtain ⟨_, k, _⟩ := ck _ _ a; obtain ⟨_, k', _⟩ := ck _ _ b; rw [k, k'] at e
      obtain ⟨_, p1, p2, p3⟩ := ((hF r).2.2 _ a).2.2.1; obtain ⟨_, q1, q2, q3⟩ := ((hF s).2.2 _ b).2.2.1
      simp only [List.cons.injEq, Term.coin.injEq] at e
      exact ni r s ((hF r).2.2 _ a).2.2.2.1 ((hF s).2.2 _ b).2.2.2.1 (by rw [← p2, ← q2]; exact fr _ p1 _ q1 (by omega))
  intro B'
  have re : ∀ r z, B.run r → F r = some z → Real P lt B' r z.x.req (.coin (3 * z.t) 0) none z.d z.ord z.x.plan := fun r z u e => by
    obtain ⟨_, n, _, _, f⟩ := (hF r).2.2 z e
    have wl := wire_len hP f.run.D f.run.pm; have c0 := hP.C.1
    have nn : z.d.hd.n.toNat = (wire z.d z.ord).length := by rw [wl.1]; simp only [uu, UInt64.toNat_ofNat']; omega
    have ge : (wire z.d z.ord).length ≤ P.cells (wire z.d z.ord).length * P.C := by
      have := Nat.div_add_mod ((wire z.d z.ord).length + P.C - 1) P.C; have := Nat.mod_lt ((wire z.d z.ord).length + P.C - 1) c0
      unfold Par.cells; rw [Nat.mul_comm]; omega
    have fe := n.fee.1
    rw [SReq.fee, f.run.lay.cells, cells_fee _ _ _ _ _ _ _ _ (fun q => by
      have := congrArg (·.flatten.length) q; simp only [flat_chunks, nn, List.length_take, List.flatten_nil, List.length_nil] at this; omega)] at fe
    simp only [if_true, Option.some.injEq, Prod.mk.injEq] at fe
    refine ⟨?_, fun y m => n.own.1 ▸ (f.ins y m).2, fun y m => let ⟨a, b, k, _⟩ := f.seeds y m; ⟨a, b, k⟩, C, ?_, (so r).2.1, fun t i k => ?_, ?_, ?_,
      fun t s => (N.scA r t u s.1).2 s.2, ⟨n.fee.2, ?_, fe.1.symm, fe.2.2.1.symm, fe.2.2.2.symm⟩, n.own.2, n.w⟩
    · simp only [B', e, Option.map, Option.getD, n.own.1, (so r).1]; exact f.run
    · simp only [B', e, Option.map, Option.getD, (so r).2.2, f.hd.1]; exact ⟨(ck r z e).choose_spec.2, trivial, trivial⟩
    · simp only [B', e, Option.map, Option.getD_some, List.getD_eq_getElem?_getD, k]; rfl
    · simp only [B', e, Option.bind]
    · have := n.acts; rw [f.run.lay.cells, cells_acts, flat_chunks, nn, List.take_of_length_le ge, List.map_map] at this; exact this
    · simp only [B', e, Option.map, Option.getD]; exact fe.2.1.symm
  refine ⟨wf_of_runs (lt := lt) hP C ⟨N.desc, N.rs, N.out, N.chg, N.cf, N.ontoO, N.ontoF, N.srcO, N.srcF, N.cls, N.scA, N.scF, N.bnd⟩
    (fun r u => ⟨no r u, by simp only [B', (hF r).1 u, Option.bind]⟩) fun r u => ?_, fun r => ?_, fun r x u h => ?_⟩
  · obtain ⟨z, e⟩ := (hF r).2.1 u; exact ⟨_, _, _, _, _, _, re r z u e⟩
  · cases a : F r with
    | none => exact ⟨0, by simp [a]⟩
    | some z => obtain ⟨_, k, _⟩ := ck _ _ a; exact ⟨z.t, by simp [a, k]⟩
  · obtain ⟨z, e⟩ := (hF r).2.1 u; have p := (hF r).2.2 z e
    obtain rfl : z.x = x := Option.some.inj (p.1.symm.trans h)
    exact ⟨_, _, _, p.2.2.2.2, re r z u e⟩
theorem untaped {E} (i : Inv E w G) (h : ∀ e ∈ w.ev, e.tape = 0) : ∀ b ∈ G.B, ∀ b' ∈ G.B, tick b = tick b' → b.r = b'.r := by
  have z : ∀ b ∈ G.B, tick b = b.t := fun b m => by obtain ⟨e, me, q⟩ := (i.born b m).tape.2; simp [tick, ← q, h e me]
  intro b m b' m' e; rw [z b m, z b' m'] at e
  obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem m; obtain ⟨k, lk, rfl⟩ := List.getElem_of_mem m'
  have := List.pairwise_iff_getElem.1 i.rise
  rcases Nat.lt_trichotomy j k with l | rfl | l
  · have := this j k lj lk l; omega
  · rfl
  · have := this k j lk lj l; omega
#print axioms world_of
end LedgerRules.Priv.PlanLayout
