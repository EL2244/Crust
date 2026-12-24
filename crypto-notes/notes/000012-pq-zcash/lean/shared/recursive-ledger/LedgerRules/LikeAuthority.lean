import LedgerRules.SafePlan
import LedgerRules.SafeLike
/-! Authority, non-malleability and graft for designs like the recursive design. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ext o P Hs}
  (N : Slot o P Hs) (D : List (Call W)) (E : Env W) (w : World (coreX X)) (G : Ghost (coreX X))

/-- an executed transaction is a witnessed body -/
def Ex (x : Exec (coreX X)) (z : WB W) : Prop :=
  BOk box N (SgX E w G) D z ∧ x.head = (coreX X).head z.b ∧ x.mv = z.mv o P ∧ x.epoch ≤ z.b.x.toNat + 1
def Linked : Prop := ∀ n ∈ w.nodes, ∀ x ∈ n.exec, ∃ z, Ex N D E w G x z
def auC (o : Ops W) (sd : W) : List (Call W) := [(0, [o.H DomainTagNumber.key [sd]]), (DomainTagNumber.key, [sd])]
/-- the clear calls of device runs that signed, of accounts and of named notes -/
def clearC (S : SC o P Hs) : List (Call W) :=
  (G.Q.filter fun y => ((coreX X).sign (E.seed y.1) y.2).isSome).flatMap (fun y => devC S (box.au o (E.seed y.1)) (X.rq.get y.2) ++ X.sigC (X.rq.get y.2)) ++
  E.accts.flatMap (fun a => keyC o (pak o box (E.seed a.1) a.2) ++ auC o (E.seed a.1)) ++ (allNotes w).flatMap (noteC o)
/-- the host's calls behind the plans -/
def plansC : List (Call W) := G.B.flatMap (fun y => draftC o y.x.plan.dr) ++ w.planL.flatMap fun y => linkC o P y.1.plan.prev
variable (X) in
/-- the box's key of an account is its authority word; parties have distinct words -/
structure Keys : Prop where
  vk : ∀ a ∈ E.accts, vkOf (coreX X) E a = box.au o (E.seed a.1)
  inj : ∀ a ∈ E.accts, ∀ b ∈ E.accts, box.au o (E.seed a.1) = box.au o (E.seed b.1) → a.1 = b.1
variable {N D E w G} (c : Cx o P D) (k : clearC E w G N.sc ⊆ D)
include c k
omit c in
theorem acct {a} (m : a ∈ E.accts) : keyC o (pak o box (E.seed a.1) a.2) ⊆ D ∧ auC o (E.seed a.1) ⊆ D :=
  append_subset.1 fun _ y => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, m, y⟩)))
theorem keys_ok (pub : E.pub = fun x => o.H 0 [x]) (sd : ∀ a ∈ E.accts, ∀ b ∈ E.accts, E.seed a.1 = E.seed b.1 → a.1 = b.1) :
    Keys X E := ⟨fun a _ => by rw [vkOf, pub]; rfl, fun a ma b mb e => sd a ma b mb <| by
  have x := (acct k ma).2; have y := (acct k mb).2
  exact (cons.inj (c.nc.args (x (.tail _ (.head _))) (y (.tail _ (.head _)))
    (cons.inj (c.nc.args (x (.head _)) (y (.head _)) e).2).1).2).1⟩
theorem nidInj : NidInj w := fun a ma b mb e =>
  c.note (fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨a, ma, y⟩))) (fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨b, mb, y⟩))) e
omit k in
theorem sameId (L : Linked N D E w G) : SameId w := fun n mn n' mn' x mx y my e => by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨z', h', a', b', _⟩ := L n' mn' y my
  rw [a, a'] at e ⊢; rw [b, b']
  obtain ⟨hd, i, u, _⟩ := c.same_id c h h' e
  refine ⟨?_, ?_, ?_, .of_eq i, .of_eq u⟩ <;> simp only [coreX, coreAt, hd]
variable (lx : Like X)
include lx
theorem signed {p t Dp ss} (m : (p, t) ∈ G.Q) (e : (coreX X).sign (E.seed p) t = some (Dp, ss)) : let q := X.rq.get t; Dp = q.display o P ∧
    ((∀ y ∈ ss, q.tau = none ∧ y = (box.au o (E.seed p), X.msg q)) ∧ q.cells ≠ [] ∧ X.sigC q ⊆ D) ∧
    ∃ ks, Dev o P D (q.tau.getD (box.au o (E.seed p))) q ks := by
  obtain ⟨_, ss', e', g⟩ := lx.sign e
  have s := append_subset.1 fun _ y => k (mem_append_left _ (mem_append_left _
    (mem_flatMap.2 ⟨(p, t), mem_filter.2 ⟨m, Option.isSome_iff_exists.2 ⟨_, e⟩⟩, y⟩)))
  obtain ⟨a, b, d⟩ := c.sign (N := N) e' s.1
  refine ⟨a, ⟨fun y my => ?_, sign_some c.ok e', s.2⟩, _, d⟩
  obtain ⟨y', m', e1, e2⟩ := g y my
  obtain ⟨t, rfl⟩ := b y' m'
  exact ⟨t, Prod.ext e1 (e2 rfl)⟩
theorem pressed {p t Dp ss} (h : Pressed E w G p t Dp ss) : let q := X.rq.get t; Dp = q.display o P ∧
    ((∀ y ∈ ss, q.tau = none ∧ y = (box.au o (E.seed p), X.msg q)) ∧ q.cells ≠ [] ∧ X.sigC q ⊆ D) ∧
    ∃ ks, Dev o P D (q.tau.getD (box.au o (E.seed p))) q ks := by
  obtain ⟨⟨D0, s0⟩, e, t⟩ := Option.map_eq_some_iff.1 h.sign
  cases t
  exact (signed c k lx h.req e).imp_right (·.imp_left (·.imp_left fun b y m => b y (mem_filter.1 m).1))
theorem logX : Log o P X.sigC D (PrX E w G) := ⟨fun _ _ ⟨_, _, _, ⟨_, pr, g⟩, t, e⟩ => by
  subst g; exact let ⟨_, u, d⟩ := pressed c k lx pr; ⟨by rw [t] at d; exact e ▸ d, u.2⟩, fun _ _ ⟨_, _, _, _, t, _⟩ => t⟩
theorem boxX (i : Inv E w G) (y) (h : SigOk E w y) : Box X.msg (honestKey E w · = true) (PrX E w G) y := fun hn => by
  obtain ⟨p, q, Dp, ss, pr, ms⟩ := i.log _ (h.log hn)
  obtain ⟨t, rfl⟩ := (pressed c k lx pr).2.1.1 _ ms
  exact ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, t, rfl⟩, rfl⟩
omit k lx in
theorem agrees {x z au q ks} (e : Ex N D E w G x z) (d : Dev o P D au q ks) (hd : q.hd = z.b.toHd) : Agrees x (q.display o P) := by
  obtain ⟨h, a, b, ep⟩ := e
  have s := c.shown h d hd
  refine ⟨?_, ?_, ?_, ?_, fun e m => ?_, ?_, fun m e => ?_, fun e => ?_, ?_, b ▸ s.conds, .inl ?_⟩
  iterate 4 simp only [a, SReq.display, coreX, coreAt, hd]
  · obtain ⟨y, my, rfl⟩ := mem_map.1 (min?_mem m)
    have := UInt64.le_iff_toNat_le.1 (s.win y my); omega
  · exact (by omega : ∀ a b d : Int, a = b + d + (a - b - d)) (sumV (q.acts true)) (sumV (q.acts false)) (sumV (q.chg o P).toList)
  · obtain ⟨f, g, u, _⟩ := s.chg m e
    rw [a, b, u]
    refine ⟨f, rfl, ?_, rfl⟩
    show (UInt64.ofNat (m.v.toNat - z.b.fee.toNat)).toNat + z.b.fee.toNat = m.v.toNat
    have := UInt64.le_iff_toNat_le.1 g
    rw [← UInt64.toNat_sub_of_le _ _ g, UInt64.ofNat_toNat, UInt64.toNat_sub_of_le _ _ g]; omega
  · have : q.chg o P = none := e
    simp [SReq.display, this]
  · exact b ▸ s.inz
  · have : (z.mv o P).ins.length + (z.mv o P).outs.length ≤ (q.display o P).rest + (q.display o P).ins.length +
        (q.display o P).outs.length + (q.display o P).conds.length := by
      have := s.rest; simp only [SReq.display, hd, length_map]; omega
    exact b ▸ this

/-- Every executed transaction is covered by presses of the owners of its honest inputs and coin. -/
theorem covered (i : Inv E w G) (L : Linked N D E w G) (l : Leds w) (ky : Keys X E) :
    Covered E w := fun n mn x mx => by
  obtain ⟨z, e⟩ := L n mn x mx
  have ⟨h, a, b, _⟩ := e
  let R := fun (y : Nat × Display (Note W) W) s => ∃ q ss, Pressed E w G y.1 q y.2 ss ∧ (X.rq.get q).hd = z.b.toHd ∧ s = rng (X.rq.get q)
  let Hn := fun j t => ∃ m ∈ insOf (z.ks o P j), honestAcct E w m = some t
  have opn : ∀ {j t}, Hn j t → t ∈ E.accts ∧ t.1 ∉ w.bad ∧ keyC o (pak o box (E.seed t.1) t.2) ⊆ D ∧ ∃ y ∈ z.cell o P j,
      y.p.sp = true ∧ (y.note o P).pk = (pak o box (E.seed t.1) t.2).pk o P := fun {j t} ⟨m, mm, ht⟩ => by
    obtain ⟨ma, pk, hon⟩ := honestAcct_some ht
    have := ins_cells (o := o) (P := P) (z := z) [j]
    rw [flatMap_singleton, flatMap_singleton] at this; rw [this] at mm
    obtain ⟨y, my, rfl⟩ := mem_map.1 mm
    exact ⟨ma, hon, (acct k ma).1, y, (mem_filter.1 my).1, (mem_filter.1 my).2, pk.symm⟩
  have own : ∀ {y s j t}, R y s → j ∈ s → Hn j t → y.1 = t.1 := fun ⟨q, ss, p, hd, es⟩ r ht => by
    obtain ⟨ma, _, kc, y, my, sp, pk⟩ := opn ht
    obtain ⟨t', ma', ep⟩ := p.party
    obtain ⟨_, _, _, d⟩ := pressed c k lx p
    have := c.press_owner h d hd (es ▸ r) my sp kc pk
    rw [d.tmp (ne_nil_of_mem ((c.shown h d hd).spend (es ▸ r) my sp))] at this
    exact ep ▸ ky.inj _ ma' _ ma (ep ▸ this)
  refine cover_of_ranges z.c (fun j => insOf (z.ks o P j)) (fun j => outsOf (z.ks o P j))
    (fun y s => R y s ∧ ((∃ j ∈ s, ∃ t, Hn j t) ∨ y.1 = coinOwner x.head.ext.coin)) ((l n mn).ins_nodup mx)
    (.of_eq (b ▸ mv_ins.trans filterMap_flatMap)) (.of_eq (b ▸ (c.mv_outs h).trans filterMap_flatMap)) ?_ ?_ (fun j lt m mm t ht => ?_) (fun odd => ?_) ?_
  · rintro y _ ⟨⟨q, ss, p, hd, rfl⟩, _⟩
    obtain ⟨u, _, _, d⟩ := pressed c k lx p
    have s := c.shown h d hd
    exact ⟨p.press, nodup_range', s.sub, u ▸ agrees c e d hd, u ▸ .of_eq (s.ins.trans filterMap_flatMap),
      u ▸ (Perm.of_eq (s.outs.trans filterMap_flatMap)).subperm, u ▸ s.last.1⟩
  · rintro y s y' s' ⟨r, v⟩ ⟨r', v'⟩ u mu mu'
    have es : s = s' := by
      obtain ⟨q, ss, p, hd, rfl⟩ := r; obtain ⟨q', ss', p', hd', rfl⟩ := r'
      obtain ⟨_, _, _, d⟩ := pressed c k lx p; obtain ⟨_, _, _, d'⟩ := pressed c k lx p'
      exact c.ranges h d d' hd hd' mu mu'
    subst es
    have g : (∃ j ∈ s, ∃ t, Hn j t) → y.1 = y'.1 := fun ⟨_, mj, _, ht⟩ => (own r mj ht).trans (own r' mj ht).symm
    exact ⟨rfl, v.elim g fun v => v'.elim g fun v' => v.trans v'.symm⟩
  · obtain ⟨ma, hon, kc, y, my, sp, pk⟩ := opn ⟨m, mm, ht⟩
    have au : (z.sw j).au = box.au o (E.seed t.1) := c.owner h lt my sp kc pk
    obtain ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, tn, _⟩, em⟩ := (h.s j lt).2.2 (any_eq_true.2 ⟨t, ma, by simp [hon, au, ky.vk t ma]⟩)
    obtain ⟨_, u, _, d⟩ := pressed c k lx pr
    obtain ⟨hd, r⟩ := c.press_range h d lt tn em.symm
    have g : R (p, Dp) (rng (X.rq.get q)) := ⟨q, _, pr, hd, rfl⟩
    exact ⟨_, _, ⟨g, .inl ⟨j, r, t, m, mm, ht⟩⟩, own g r ⟨m, mm, ht⟩, r⟩
  · obtain ⟨_, _, wc⟩ := i.wch mn
    obtain ⟨y, my, ⟨v, t⟩, _⟩ := (wc.ext mx).2 odd
    obtain ⟨q, ss, p⟩ := i.press y my
    obtain ⟨u, _, _, d⟩ := pressed c k lx p
    rw [u, a] at t
    exact ⟨y, _, ⟨⟨q, ss, p, c.dev_hd h d t, rfl⟩, .inr v⟩, v⟩
  · rintro y _ y' _ ⟨⟨q, ss, p, hd, rfl⟩, _⟩ ⟨⟨q', ss', p', hd', rfl⟩, _⟩ _ u v
    obtain ⟨a, _, _, d⟩ := pressed c k lx p; obtain ⟨a', _, _, d'⟩ := pressed c k lx p'
    rw [a] at u; rw [a'] at v
    exact ⟨_, (c.shown h d hd).pay u, (c.shown h d' hd').pay v⟩
omit k lx in
theorem born_built (i : Inv E w G) {y} (my : y ∈ G.B) : Drafted o y.x.req y.x.plan.dr ∧ Built o P y.x.req y.x.plan.dr y.x.plan := by
  obtain ⟨_, _, _, _, _, pt⟩ := (i.born y my).made
  obtain ⟨pl, bd, e⟩ := Option.map_eq_some_iff.1 pt
  obtain ⟨d, a, b⟩ := Option.bind_eq_some_iff.1 bd
  obtain ⟨a, m⟩ := drafted c.ok a
  obtain ⟨b, e⟩ := closed c.ok a m ((Prod.mk.inj e).1 ▸ b)
  rw [e]; exact ⟨⟨a.1, a.2, a.3, a.4⟩, b.1, b.2, b.3, b.4⟩
omit k lx in
theorem plan_built (i : Inv E w G) {j r} (hr : w.plan? j = some r) (cl : r.closed = true) :
    ∃ y ∈ G.B, y.r = j ∧ Built o P r.req y.x.plan.dr r.plan ∧ r.plan.outs = r.plan.q.acts false := by
  obtain ⟨y, my, yr, po⟩ := i.plan j r hr
  obtain ⟨_, _, _, jn, _⟩ := po.join cl
  obtain ⟨a, b⟩ := born_built c i my
  simp only [coreX, coreAt] at jn; split at jn
  · obtain ⟨p, jn, e⟩ := Option.map_eq_some_iff.1 jn
    have := (closed c.ok (d := { y.x.plan.dr with hd.memo := y.x.plan.q.hd.memo }) ⟨a.1, a.2, a.3, a.4⟩ b.memo jn).1
    rw [← e, po.same.2.2.1]; exact ⟨y, my, yr, ⟨this.1, this.2, this.3, this.4⟩, rfl⟩
  · cases jn
theorem planMatch (i : Inv E w G) (L : Linked N D E w G) : PlanMatch w := fun n mn x mx j r hr t => by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨y, my, _, po⟩ := i.plan j r hr
  obtain ⟨cl, Dp, ss, p, t⟩ := po.of_id t
  obtain ⟨rfl, _, _, d⟩ := signed c k lx (po.req cl) p
  erw [X.rq.law] at d t
  have hd : r.plan.q.hd = z.b.toHd := c.dev_hd h d (a ▸ t :)
  have s := c.shown h d hd
  obtain ⟨_, _, _, ⟨rg, me, _⟩, ou⟩ := plan_built c i hr cl
  rw [hd] at rg me
  obtain ⟨m, em⟩ := Option.isSome_iff_exists.1 (s.last.2 (rg ▸ mem_range.2 (Nat.sub_lt (c.cells h).1 Nat.one_pos)))
  rw [a, b]
  refine ⟨me, .of_eq ?_, .of_eq ?_⟩
  · rw [c.mv_outs h]; exact (rg ▸ s.outs).symm.trans (congrArg _ ou.symm)
  · rw [(s.chg m em).2.2.1]
    show _ = ((r.plan.q.chg o P).toList.map _).map _
    rw [show r.plan.q.chg o P = some m from em]; rfl
theorem no_authority_K {mde} (i : Inv E w G) (L : Linked N D E w G) (l : Leds w) (ky : Keys X E) :
    win mde E w .authority = false := no_authority (covered c k lx i L l ky)
theorem no_nm_K {mde} (i : Inv E w G) (L : Linked N D E w G) : win mde E w .nm = false :=
  no_nm (nidInj c k) (sameId c L) (planMatch c k lx i L)
omit c lx in
theorem named {m} (h : m ∈ allNotes w) : noteC o m ⊆ D := fun _ y => k (mem_append_right _ (mem_flatMap.2 ⟨m, h, y⟩))
/-- GRAFT. A transaction makes a note of honest plan r only if the payer pressed on it, is corrupted, or funds the plan
    with the coalition's own coin. -/
theorem graft_K (i : Inv E w G) (L : Linked N D E w G) (ky : Keys X E) (pc : plansC w G ⊆ D) {n} (mn : n ∈ w.nodes)
    {x} (mx : x ∈ n.exec) {s} (ms : s ∈ x.made) {r m} (es : m.cm o = s.1) (am : m ∈ allNotes w) (src : Src w G r m) :
    ∃ y ∈ G.B, y.r = r ∧ ((∃ t ∈ w.presses, t.1 = y.x.p ∧ t.2.txid = x.head.txid) ∨ y.x.p ∈ w.bad ∨
      x.head.ext.coin = y.x.req.ext.coin ∧ x.head.ext.coin ≠ 0 ∧ x.head.ext.coin % 2 = 0) := by
  obtain ⟨z, h, a, b, _⟩ := L n mn x mx
  obtain ⟨y, my, yr, sr⟩ : ∃ y ∈ G.B, y.r = r ∧ (m ∈ y.x.plan.dr.outs ∨
      ∃ l : Lk W, linkC o P l ⊆ D ∧ l.rho = y.x.plan.dr.rho ∧ m.psi = l.cell (val o) P) := by
    rcases src with ⟨y, my, yr, t⟩ | ⟨q, f, hq, t, u⟩ | ⟨q, hq, t, u⟩
    · exact ⟨y, my, yr, .inl ((born_built c i my).2.made.subset t)⟩
    · obtain ⟨y, my, yr, bq, _⟩ := plan_built c i hq t
      obtain ⟨k', mk, rfl⟩ := mem_map.1 u
      exact ⟨y, my, yr, .inr ⟨_, fun _ t => pc (mem_append_right _ (mem_flatMap.2 ⟨_, mem_planL.2 hq, t⟩)),
        bq.chg.1, bq.chg.2 k' (Option.mem_toList.1 mk)⟩⟩
    · obtain ⟨y, my, yr, po⟩ := i.plan r q hq
      rw [po.same.2.2.2.2.1 t, (i.born y my).align] at u
      obtain ⟨_, v, e⟩ := mem_map.1 u
      obtain ⟨_, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨y, my, yr, .inl ((born_built c i my).2.made.subset (align_mem v))⟩
  obtain ⟨_, _, _, _, fu, _⟩ := (i.born y my).made
  obtain ⟨mk, mm, em⟩ : ∃ t ∈ z.mks o P, t.cm o = s.1 := mem_map.1 <| by
    have : s ∈ (z.mv o P).outs ++ (z.mv o P).chg := by rw [Exec.made, b] at ms; exact ms
    have := mem_map_of_mem (f := Prod.fst) this
    rw [(h.words c).1]; simpa only [WB.mv, map_append, map_map, map_cons, map_nil, Function.comp_def] using this
  refine ⟨y, my, yr, ?_⟩
  rcases c.graft h (born_built c i my).1 (fun _ t => pc (mem_append_left _ (mem_flatMap.2 ⟨y, my, t⟩)))
    (fun t mt => let ⟨_, _, _, cr⟩ := fu t mt; named k (i.creditIn _ cr)) (named k am) sr mm (em.trans es.symm) with ⟨t, mt, sp⟩ | ⟨nz, e⟩
  · refine (Classical.em _).symm.imp (fun hon => ?_) .inl
    obtain ⟨ep, _, _, cr⟩ := fu t mt
    obtain ⟨ma, _, _, _, _, _, ac, _⟩ := i.credit _ cr
    have pk : t.2.pk = (pak o box (E.seed t.1.1) t.1.2).pk o P := by
      simp only [coreX, coreAt, accept, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ac; exact ac.1.1
    obtain ⟨v, mv, ev⟩ := mem_map.1 sp
    obtain ⟨msg, sg, au⟩ := c.authority h mv (acct k ma).1 (ev ▸ pk)
    obtain ⟨_, ⟨p, Dp, ss, ⟨q, pr, rfl⟩, tn, ea⟩, em⟩ := sg (any_eq_true.2 ⟨t.1, ma, by simp [hon, ep, ky.vk _ ma, pak, pakV]⟩)
    obtain ⟨rfl, u, _, d⟩ := pressed c k lx pr
    obtain ⟨t', ma', e'⟩ := pr.party
    exact ⟨_, pr.press, ep ▸ e' ▸ ky.inj _ ma' _ ma (e' ▸ ea.symm),
      by rw [a]; exact congrArg (Hd.m o P) (au _ _ _ d tn em.symm).2.1⟩
  · have e : x.head.ext.coin = y.x.req.ext.coin := by rw [a]; exact e
    refine (Nat.mod_two_eq_zero_or_one _).symm.imp (fun v => ?_) fun v => .inr ⟨e, e ▸ nz, v⟩
    obtain ⟨_, _, wc⟩ := i.wch mn
    obtain ⟨t, mt, ⟨u, tx⟩, _⟩ := (wc.ext mx).2 v
    exact ⟨t, mt, u.trans (e ▸ ((i.born y my).coin.resolve_left nofun).resolve_left (by omega)), tx⟩
theorem no_graft_K {mde} (i : Inv E w G) (L : Linked N D E w G) (ky : Keys X E) (pc : plansC w G ⊆ D) :
    win mde E w .graft = false := Bool.eq_false_iff.2 fun g => by
  obtain ⟨_, n, mn, x, mx, s, ms, r, m, es, am, src, ⟨_, _, no⟩, ⟨q, hq, nb, cn⟩, _⟩ := i.graft g
  obtain ⟨y, my, rfl, h⟩ := graft_K c k lx i L ky pc mn (fresh_sub mx) ms es am src
  obtain ⟨y', my', e, po⟩ := i.plan _ q hq
  have : y' = y := inj_on_of_nodup_map (f := Birth.r) (pairwise_map.2 (Pairwise.imp (fun v => Nat.ne_of_lt v.2) i.rise)) my' my e
  subst this
  rw [po.same.1] at nb; rw [po.same.2.2.1] at cn
  rcases h with ⟨t, mt, a, b⟩ | h | h
  · exact no t mt b q hq (po.same.1.trans a.symm)
  · exact nb h
  · omega
end LedgerRules.Safe.X
