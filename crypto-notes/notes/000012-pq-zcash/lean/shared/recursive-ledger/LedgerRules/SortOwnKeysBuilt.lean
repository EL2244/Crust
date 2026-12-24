import LedgerRules.OwnedTransfers
import LedgerRules.SortGridBuiltSlot
/-! The own-key theorems on the built files, orders with ends. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.PassiveSlot
open LedgerRules.Criterion
variable (D : Design) (accts : List Acct) (roles : List LedgerRules.Role) (ok : Ords) (mde : Mode) (B : List Ev → Bool) (L : Leak)
/-- PrivAt with one more premise, on the first play -/
def PrivWO : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) → ok p.lt → ok q.lt →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, ok q'.lt ∧ q'.act = q.act ∧ q'.good mde B = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
/-- CountAt with the same premise -/
def CountWO : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) → ok p.lt → ok q.lt →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, FrO ok mde B L p p d → FrO ok mde B L p q (f d)) ∧ ∀ d e, FrO ok mde B L p p d → FrO ok mde B L p p e → f d = f e → d = e
/-- Whole with 'the same own words written' for 'nothing written' -/
def WholeWO : Prop := ∀ (p q : Play D accts roles), OwnL (ins p) → ok p.lt → ok q.lt →
  p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → ins q = ins p →
  ∃ r : Play D accts roles, ok r.lt ∧ r.act = q.act ∧ r.x = q.x ∧ OEq p.lt r.lt (p.seen 0) (r.seen 0)
def AllWO : Prop := PrivWO D accts roles ok mde B L ∧ CountWO D accts roles ok mde B L ∧ WholeWO D accts roles ok mde B L
end LedgerRules.PassiveSlot
namespace LedgerRules.Criterion.PlanWorlds
open LedgerRules.PassiveSlot LedgerRules.ChainCircuits LedgerRules.BuiltQuadSlot LedgerRules.Criterion.PlanWorlds.PackKeyWords LedgerRules.Priv LedgerRules.Priv.TallyMatch List
open LedgerRules.Criterion.PaymentKeys hiding OW PkO inp_rel pkO_K
open LedgerRules.Criterion.TwoOrders hiding alt_eq blind2_K fineCell_K
open LedgerRules.Priv.DeliverySim hiding Fol Same Dials pasF tally_gives_verdict verdict_pub
open LedgerRules.Priv.DeliverySim.QuadFileSlot
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List LedgerRules.Role} {A : List Ev → Ev → Prop} {f : List Ev → Ev → Bool}
theorem own_eq {p q : KP P Hs accts roles} {i} (h : OwnL (ins p)) (e : OEq p.lt q.lt (p.seen i) (q.seen i)) : ins q = ins p :=
  (dlist_inj (pr_list.2 ((seen_inp (oeq_pr e)).mono fun a m b _ r => r.mono fun x y z _ s =>
    ((oeq_iff.1 e).2.1 _ _ _ _ ((h.gnd m y).mono nofun) (.base s)).1 rfl)).eq).symm
def TwinK (p r : KP P Hs accts roles) : Prop := r.x = p.x ∧ (∀ mde, fair mde r.w = fair mde p.w) ∧ ∀ k y, r.w.plan? k = some y → ∃ x, p.w.plan? k = some x ∧ x.p = y.p ∧ x.closed = y.closed ∧ (x.plan : Plan Term) = y.plan ∧ (x.outs : List (Option (Note Term))) = y.outs
theorem twinK (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (bl : TwoOrders.OrderedCore.BLo P Hs Ok)
    (V : ∀ lt, StrictTotal lt → Ok (symOps lt) → VerdAt (designH P Hs Term (symOps lt)) (symEnv accts roles lt) A f) (p : KP P Hs accts roles) (kp : Ok (symOps p.lt))
    (n : InB A p.w.ev) (fr : fair .any p.w = true) (o : OwnL (ins p)) : (∀ r : KP P Hs accts roles, Ok (symOps r.lt) → r.act = p.act → ins r = ins p → TwinK p r) ∧
      ∀ lt, StrictTotal lt → Ok (symOps lt) → ∃ r : KP P Hs accts roles, r.lt = lt ∧ r.act = p.act ∧ ins r = ins p := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = emp Q := ⟨P, by cases P; cases hv; rfl⟩
  have T := fun lt (t : StrictTotal lt) (kl : Ok (symOps lt)) => twins2 (l := lt) (TwoOrders.OrderedCore.alt_eq (symOps p.lt) lt Q Hs) HEq.rfl (TwoOrders.OrderedCore.blind2_K ⟨numInj_sym _, bl, kp, kl⟩ hP hl p.ord t) rfl (core_wire _ _ _ _ _ hl.doc)
    (TwoOrders.OrderedCore.fineCell_K hP hl p.ord) (TwoOrders.OrderedCore.fineCell_K hP hl t) (V _ p.ord kp) (V _ t kl) p.ok n fr fun m u x y k => cl_built nofun (o.gnd (mem_map_of_mem u) y)
  refine ⟨fun r kr a i => ?_, fun lt t kl => ?_⟩
  · obtain ⟨ms, w, z, d, b, L⟩ := T r.lt r.ord kr
    obtain rfl : w = r.w := run_det (core_wire _ _ _ _ _ hl.doc) ms.reverse r.ms.reverse (by erw [reverse_reverse]; exact z) (by erw [reverse_reverse]; exact r.ok)
      (by erw [L.ev]; have := congrArg (reverse ·.1) a; simpa [Play.act, Play.x] using this.symm)
      (by erw [map_reverse, map_reverse]; exact congrArg reverse (d.trans (congrArg Prod.snd a).symm)) (by erw [map_reverse, map_reverse]; exact congrArg reverse (b.trans i.symm))
    exact ⟨congrArg reverse L.ev, L.fair, fun k y e => let ⟨x, a, b, c, d, g⟩ := L.plan k y e; ⟨x, a, b, c, eq_of_heq d, eq_of_heq g⟩⟩
  · obtain ⟨ms, w, r, a, b, L⟩ := T lt t kl
    exact ⟨⟨lt, t, ms, w, r⟩, rfl, Prod.ext (congrArg (fun e => e.reverse.map Ev.req) L.ev) a, b⟩
theorem hk_fold {lt} : ∀ (ms : List (Move (KC P Hs lt))) {w}, run (symEnv accts roles lt) (World.start _) ms.reverse = some w → OwnL (ms.map Move.input) →
    w.hkeys = hkF (fun k => (acctOf (KC P Hs Term.lt) (symEnv accts roles) k).isNone) (ms.map Move.input)
  | [], _, r, _ => by cases r; rfl
  | m :: ms, v, r, o => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, r, s⟩ := bind_some r
    have i := hk_fold ms r fun d q => o d (.tail _ q)
    have k : keysOf (symEnv accts roles lt) m = m.input.words.filter fun k => (acctOf (KC P Hs Term.lt) (symEnv accts roles) k).isNone := by
      refine if_pos ((tag_eq' m).symm.trans ?_); obtain ⟨l, e, _⟩ := o _ (.head _); rw [e]; cases l <;> rfl
    rw [map_cons, hkF, ← i, ← k]
    refine (step_nx (run_inv r) s).hkeys.elim id fun z => ?_
    rw [z.1, z.2, append_nil, i]; cases ms.map Move.input; rfl
    exact (ed_map (f := id) (fun _ _ => id) _ _ (Nat.lt_succ_self _)).2.symm
theorem hk_eq {p q : KP P Hs accts roles} (o : OwnL (ins p)) (e : ins q = ins p) : p.w.hkeys = q.w.hkeys ∧ ∀ k ∈ p.w.hkeys, Gnd k := by
  have z : ∀ p : KP P Hs accts roles, OwnL (ins p) → p.w.hkeys = hkF _ (ins p).reverse := fun p o =>
    map_reverse ▸ hk_fold p.ms.reverse (by rw [reverse_reverse]; exact p.ok) fun d m => o d (by rw [map_reverse] at m; exact mem_reverse.1 m)
  exact ⟨by rw [z p o, z q (e ▸ o), e], fun k m => let ⟨_, a, b⟩ := hkF_mem (z p o ▸ m); o.gnd (mem_reverse.1 a) b⟩
theorem paidQuad [Dm] {two R} (h : P.QuadOk two false Dm.d Dm.m R) [fl : Flo P (hx P two R)] (mde) {B : List Ev → Bool} {L : Leak}
    (s : ∀ x, B x = true → inPaid (dialOf P two R) x = true)
    (hk : ∀ x y, B x = true → B y = true → x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit → LeakEq (L roles x) (L roles y) → HK (dialOf P two R) roles x y) :
    AllWO (designQuad P two false Dm.d Dm.m R) accts roles ends mde B L := by
  have d := dial_ok (two := two) h.ok h.live.vt R; have an := @Bool.and_eq_true_iff; have l6 := hQuad_plaw h.ok h.start
  have dl : ∀ lt, StrictTotal lt → ends lt → Dials (dialOf P two R) lt P two R := fun lt t e => by
    have := (hQuad_start h.start).1; have := h.live.win; have : _ ∧ Ends (symOps lt) := ⟨h.start, e⟩
    constructor <;> first | assumption | exact fl.life | repeat' constructor
  have oQ : ∀ {lt}, ends lt → EndsFree (symOps lt) := fun e => ⟨e, fun _ _ _ => nofun⟩
  have pv : ∀ {x}, B x = true → pasv x = true := fun h => (an.1 (an.1 (an.1 (s _ h)).1).1).1
  have T := fun (p : KP P (hx P two R) accts roles) kp (gd : p.good mde B = true) => twinK h.ok h.live.vt l6 bloQuad
    (fun lt t kl => verd_at (c := QuadFileSlot.cD lt P two R) (A := P.pend = false) fun _ _ _ _ _ => verdict_pub d (dl lt t kl.1)) p (oQ kp) (fun e y z => by
    obtain ⟨a, b⟩ := an.1 (s _ (an.1 gd).2); rw [Play.x, reverse_reverse] at b
    have k := inB_of a e y z; exact ⟨k.1, k.2, .inr (by rw [onces, once_req]; exact onces_suf z b)⟩) (fairAny (good_fair gd).1)
  have fol : ∀ p : KP P (hx P two R) accts roles, ends p.lt → p.good mde B = true → Fol accts roles (dialOf P two R) (Wn p) := fun p kp gd => by
    obtain ⟨f, b⟩ := an.1 gd
    have k := pv b; have b := s _ b; simp only [inPaid, inPasK, Bool.and_eq_true, Play.x, reverse_reverse] at b
    exact (tally_gives_verdict d (dl _ p.ord kp) (.inr b.2) p.ok (by simpa only [pasv, Play.x, all_reverse] using k) (good_fair gd).1 b.1.1.2).fol
  have main : ∀ p q : KP P (hx P two R) accts roles, OwnL (ins p) → ends p.lt → ends q.lt → p.good mde B = true → q.good mde B = true → LeakEq (L roles p.x) (L roles q.x) → ins q = ins p →
      ∃ S, BiU S ∧ ∀ r : KP P (hx P two R) accts roles, ends r.lt → r.act = p.act → r.good mde B = true → OEq p.lt r.lt (p.seen 0) (r.seen 0) → ∃ r' : KP P (hx P two R) accts roles,
        ends r'.lt ∧ r'.act = q.act ∧ r'.x = q.x ∧ r'.good mde B = true ∧ OEq p.lt r'.lt (p.seen 0) (r'.seen 0) ∧ PR (C2 S) (r.seen 0) (r'.seen 0) := fun p q o kp kq a b l e => by
    obtain ⟨S, u, k⟩ := pasF d (fol p kp a) (fol q kq b) (hk_eq o e) (hk _ _ (an.1 a).2 (an.1 b).2
      (hbit_pasv (pv (an.1 a).2) (pv (an.1 b).2) (show p.x.length = q.x.length from (lens (p := p)).1.trans (Eq.trans (by simpa using congrArg length e.symm) (lens (p := q)).1.symm))) l)
    refine ⟨S, u, fun r kr x y z => ?_⟩
    obtain ⟨r', e1, e2, e3⟩ := (T q kq b (e ▸ o)).2 _ (pull_ord r.ord (back S)) (oQ (keeps_ends _ S u kr))
    have kr' : ends r'.lt := e1 ▸ keeps_ends _ S u kr
    have i := own_eq o z; have t := (T p kp a o).1 r (oQ kr) x i; have t' := (T q kq b (e ▸ o)).1 r' (oQ kr') e2 e3
    have y' : r'.good mde B = true := (good_eq t'.1 (t'.2.1 _) e3).trans b
    have od : OrdPair r.lt r'.lt (C2 S) := e1 ▸ pull_ord2 u
    have m : PR (C2 S) (r.seen 0) (r'.seen 0) := .cons (by rw [append_nil, append_nil]; show PR _ (.list (ins r)) (.list (ins r')); rw [i, e3, e]; exact pr_list.2 o.pr) (pr_list.2 ((lr_all2
      ((k _ _ _ _ (fol r kr y) (fol r' kr' y') (reverse_inj.1 t.1) (reverse_inj.1 t'.1) t.2.2 t'.2.2).2 r.ord r'.ord od).2).map fun _ _ => wire_pr r'.ord od))
    exact ⟨r', kr', e2, t'.1, y', oeq_trans z (oeq_of u od m), m⟩
  have nd : ∀ {p : KP P (hx P two R) accts roles}, p.good mde B = true → noDisk p.x = true := fun h => calm_disk (all_eq_true.2 (pasv_calm (pv (an.1 h).2)))
  refine ⟨fun p q o kp kq a b l => ⟨fun e => ?_, admit_H h.live.vt l6 _ _ p q (nd a) (nd b)⟩, fun p q o kp kq a b l e => ?_, fun p q o kp kq a b l e => ?_⟩
  · obtain ⟨_, _, k⟩ := main p q o kp kq a b l (own_eq o e); obtain ⟨r, x0, x1, x2, x3, x4, _⟩ := k p kp rfl a oeq_refl
    exact ⟨r, x0, x1, x3, x2 ▸ l, x4⟩
  · obtain ⟨S, u, k⟩ := main p q o kp kq a b l (own_eq o e)
    have f : ∀ d, FrO ends mde B L p p d → FrO ends mde B L p q (dmap (back (flip S)) d) ∧ d = dmap (back S) (dmap (back (flip S)) d) := by
      rintro _ ⟨r, kr, a, b, _, c, rfl⟩
      obtain ⟨r', x0, x1, x2, x3, x4, m⟩ := k r kr a b c
      erw [← pr_back u.flip (m.flip.mono fun _ _ _ _ z => Cl.flip z)]; exact ⟨⟨r', x0, x1, x3, congrArg _ x2, x4, rfl⟩, pr_back u m⟩
    exact ⟨_, fun d x => (f d x).1, fun d d' x y e => by rw [(f d x).2, (f d' y).2, e]⟩
  · obtain ⟨_, _, k⟩ := main p q o kp kq a b l e; obtain ⟨r, x0, x1, x2, _, x4, _⟩ := k p kp rfl a oeq_refl
    exact ⟨r, x0, x1, x2, x4⟩
end LedgerRules.Criterion.PlanWorlds
namespace LedgerRules.Criterion.PlanWorlds.WireOrder
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {u v : KP P Hs accts roles} {p q : SP P Hs accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := own_same a.ins o fun _ _ => ti_ws
variable (sim : Sim P Hs) {ok : Ords} {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_WO (h : PrivWO (designH P Hs) accts roles ok mde B L) : PrivWO (designSH P Hs) accts roles ok mde B L := by
  intro p q ow kp kq g g' l
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, kr, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    obtain ⟨r', d⟩ := (sim accts roles).2 r
    exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.good ▸ x2, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
  · obtain ⟨n0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, t1, y1, z1⟩ := b.adm m1 f1
    rw [← z0, ← z1]
    exact Bc n0 n1 (List.all_eq_true.2 fun y m => List.all_eq_true.1 wf y (List.mem_append.2 ((List.mem_append.1 m).imp (ti_sub t0 y) (ti_sub t1 y)))) y0 y1
      ((oeq_tr a b (lr_cons.2 ⟨t0, lr_nil⟩) (lr_cons.2 ⟨t1, lr_nil⟩)).2 e)
theorem count_WO (h : CountWO (designH P Hs) accts roles ok mde B L) : CountWO (designSH P Hs) accts roles ok mde B L := by
  intro p q ow kp kq g g' l e
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', FrO ok mde B L p p d → FrO ok mde B L p q d' ∧ ∃ (r w : KP P Hs accts roles) (r' w' : SP P Hs accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ FrO ok mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', kr, x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨r, c⟩ := (sim accts roles).1 r'
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : FrO ok mde B L u u (r.seen 0) := ⟨r, c.lt ▸ kr, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, kw, y1, y2, y3, y4, y5⟩ := f1 _ fr
    obtain ⟨w', k⟩ := (sim accts roles).2 w
    exact ⟨_, fun _ => ⟨⟨w', k.lt ▸ kw, k.ev.2.1.trans (y1.trans b.ev.2.1.symm), k.good ▸ y2, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_WO (h : WholeWO (designH P Hs) accts roles ok mde B L) : WholeWO (designSH P Hs) accts roles ok mde B L := by
  intro p q ow kp kq g g' l n
  obtain ⟨u, a⟩ := (sim accts roles).1 p; obtain ⟨v, b⟩ := (sim accts roles).1 q
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, kr, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r
  exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder
namespace LedgerRules.Criterion.PlanWorlds.WireOrder.RefusingCore
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted hiding Pair Rel SP Sim VT b_tr count_S dn_up door_moves fV frame_tr go jk nb next notT oeq_tr ok_of priv_S put_door runs seen_tr sim ti2 up whole_S
open LedgerRules.ChainCircuits LedgerRules.Priv.TallyMatch
variable {P : Par} {Hs : Hist} {Ok : OrdC} {em : Bool} {accts : List Acct} {roles : List Role} {u v : KP P Hs accts roles} {p q : SP P Hs em accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := own_same a.ins o fun _ l h => h.elim (ti_ws ·.1) fun ⟨_, _, _, _, _, e⟩ => by cases l <;> cases e
variable (sim : Sim P Hs em) {ok : Ords} {mde} {B : List Ev → Bool} {L : Leak}
include sim
/-- TRANSFER, for every class and leak -/
theorem priv_WO (h : PrivWO (designH P Hs) accts roles ok mde B L) : PrivWO (designVH P Hs em) accts roles ok mde (fun x => B x && uncut em x) L := by
  intro p q ow kp kq g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l
  refine ⟨fun e => ?_, b_tr a b Bc⟩
  · obtain ⟨r, kr, x1, x2, x3, x4⟩ := A ((oeq_tr a b lr_nil lr_nil).2 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2 (a.ok x4)
    exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d lr_nil lr_nil).1 x4⟩
theorem count_WO (h : CountWO (designH P Hs) accts roles ok mde B L) : CountWO (designVH P Hs em) accts roles ok mde (fun x => B x && uncut em x) L := by
  intro p q ow kp kq g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((oeq_tr a b lr_nil lr_nil).2 e)
  have : ∀ d, ∃ d', FrO ok mde (fun x => B x && uncut em x) L p p d → FrO ok mde (fun x => B x && uncut em x) L p q d' ∧ ∃ (r w : KP P Hs accts roles) (r' w' : SP P Hs em accts roles),
      Pair r r' ∧ Pair w w' ∧ r'.seen 0 = d ∧ w'.seen 0 = d' ∧ w.seen 0 = f (r.seen 0) ∧ FrO ok mde B L u u (r.seen 0) ∧
      OEq u.lt r.lt (u.seen 0) (r.seen 0) ∧ OEq u.lt w.lt (u.seen 0) (w.seen 0) := fun d => by
    refine (Classical.em _).elim (fun ⟨r', kr, x1, x2, x3, x4, x5⟩ => ?_) fun n => ⟨d, fun y => absurd y n⟩
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    have x4 := (oeq_tr a c lr_nil lr_nil).2 x4
    have fr : FrO ok mde B L u u (r.seen 0) := ⟨r, c.lt ▸ kr, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, x4, rfl⟩
    obtain ⟨w, kw, y1, y2, y3, y4, y5⟩ := f1 _ fr
    have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨w', k⟩ := (sim accts roles).2 w o2 (a.ok y4)
    exact ⟨_, fun _ => ⟨⟨w', k.lt ▸ kw, k.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨k.good ▸ y2, k.ev.1 ▸ o2⟩, by rw [b.ev.1, k.ev.1]; exact y3,
      (oeq_tr a k lr_nil lr_nil).1 y4, rfl⟩, r, w, r', w', c, k, x5, rfl, y5, fr, x4, y4⟩⟩
  obtain ⟨F, k⟩ := Classical.axiomOfChoice this
  refine ⟨F, fun d x => (k d x).1, fun d d' x y z => ?_⟩
  obtain ⟨_, _, _, _, a1, a2, rfl, a4, a5, a6, a7, a8⟩ := (k d x).2; obtain ⟨_, _, _, _, b1, b2, rfl, b4, b5, b6, b7, b8⟩ := (k d' y).2
  exact (frame_tr a1 b1 (oeq_trans (oeq_symm a7) b7)).1 (f2 _ _ a6 b6 (a5.symm.trans
    (((frame_tr a2 b2 (oeq_trans (oeq_symm a8) b8)).2 (a4.trans (z.trans b4.symm))).trans b5)))
theorem whole_WO (h : WholeWO (designH P Hs) accts roles ok mde B L) : WholeWO (designVH P Hs em) accts roles ok mde (fun x => B x && uncut em x) L := by
  intro p q ow kp kq g g' l n
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, kr, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o') (a.ok x3)
  exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d lr_nil lr_nil).1 x3⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder.RefusingCore
namespace LedgerRules.Criterion.PlanWorlds.WireOrder.NodeModel
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.Criterion.UnseenMerges.NearestNode hiding Pair SP Sim VP agg_ok cV count_S dw fE facts go oeq_tr priv_S probe probe_ok run_can runs sim tj up wdE whole_S
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.DroppedParts List LedgerRules.Criterion.PlanWorlds.WireOrder.PoolParts
open LedgerRules.Criterion.UnseenMerges.PoolPartsShown hiding Pair SP Sim admit agg_ok count_S designPS frame_tr go oeq_tr priv_S run_can run_no runs seen_tr sim tj up wdS whole_S one_act TJ
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted (uncut)
variable {P : Par} {Hs : Hist} {Ok : OrdC} {em : Bool} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
variable {u v : VP P Hs em accts roles} {p q : SP P Hs em accts roles}
theorem Pair.own (a : Pair u p) (o : OwnL (Criterion.ins p)) : Criterion.ins u = Criterion.ins p := a.inp.symm
variable (sim : Sim P Hs em) {ok : Ords} {mde} {B : List Ev → Bool} {L : Leak}
include sim
theorem priv_WO (h : PrivWO (designVH P Hs em) accts roles ok mde B L) : PrivWO (node P (nrm P Hs) em none) accts roles ok mde (fun x => B x && dk em roles x) L := by
  intro p q ow kp kq g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, kr, x1, x2, x3, x4⟩ := A ((oeq_tr a b).1 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2
    exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d).2 x4⟩
  · obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
    replace e := (oeq_tr a b).1 e
    obtain ⟨_, z, od⟩ := oeq_iff.1 e
    have .cons i w := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
    generalize Z _ _ = S at z od i w
    have f : ∀ {d d'}, PR (C2 S) d d' → OEq u.lt v.lt (u.seen 0 [d]) (v.seen 0 [d']) := fun k => oeq_of z od (.cons (PR.app (.cons k .nil) i.init) w)
    have sb : ∀ {d s x}, TJ d s x → d.words ⊆ s.words ∧ x.words ⊆ s.words := fun h => by
      cases h; exact ⟨fun _ => id, nofun⟩; constructor <;> intro y <;> simp only [Doc.tup, Doc.list, Doc.words, mem_append] <;> grind
    have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
      have i := i.last
      generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
      cases t0 <;> cases t1
      · exact ⟨i, .nil⟩
      · next n _ _ => cases i with | cons c => cases c; exact absurd rfl (n _)
      · next n => cases i with | cons c => cases c; exact absurd rfl (n _)
      · simp only [Doc.tup, Doc.list, pr_cons] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
    have wf' : ∀ {a b : List Term}, a ⊆ m0.input.words → b ⊆ m1.input.words → (a ++ b).all Term.wf = true := fun s t =>
      all_eq_true.2 fun y m => all_eq_true.1 wf y (mem_append.2 ((mem_append.1 m).imp (s ·) (t ·)))
    have pw : ∀ {lt x}, (probe (P := P) (em := em) (Hs := Hs) (lt := lt) x).input = .tup 3 [.n 0, .set .nil, .list [.tup 0 [.tup 2 [.n 0, .ws x.words], .tup 2 []]]] := rfl
    have ps : ∀ {lt x}, (probe (P := P) (em := em) (Hs := Hs) (lt := lt) x).input.words ⊆ x.words := fun {_ x} y m => by
      rw [pw] at m; simp only [Doc.tup, Doc.list, Doc.words, mem_append, not_mem_nil, false_or, or_false] at m; exact (cl_ws (P := (· ∈ x.words))).2 (fun _ => id) y m
    rw [z0, z1, Bc n0 n1 (wf' (sb t0).1 (sb t1).1) y0 y1 (f k.1), ← probe_ok, ← probe_ok,
      Bc _ _ (wf' (ps.trans (sb t0).2) (ps.trans (sb t1).2)) rfl rfl (f ?_)]
    have lw : ∀ {d d'}, PR (C2 S) d d' → LR (C2 S) d.words d'.words := fun h => by
      induction h with | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | n | nil => exact lr_nil | cons _ _ i j => exact i.app j | set _ i => exact i
    rw [pw, pw]; simp only [Doc.tup, Doc.list, pr_cons, pr_n, pr_nil, pr_set, pr_ws, lw k.2, and_self]
theorem count_WO (h : CountWO (designVH P Hs em) accts roles ok mde B L) : CountWO (node P (nrm P Hs) em none) accts roles ok mde (fun x => B x && dk em roles x) L := by
  intro p q ow kp kq g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((oeq_tr a b).1 e)
  have k : ∀ d, FrO ok mde (fun x => B x && dk em roles x) L p p d → FrO ok mde B L u u d := fun d ⟨r', kr, x1, x2, x3, x4, x5⟩ => by
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    exact ⟨r, c.lt ▸ kr, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, (oeq_tr a c).1 x4, (c.seen ..).symm.trans x5⟩
  refine ⟨f, fun d x => ?_, fun d d' x y => f2 d d' (k d x) (k d' y)⟩
  obtain ⟨w, kw, y1, y2, y3, y4, y5⟩ := f1 _ (k d x)
  have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨w', c⟩ := (sim accts roles).2 w o2
  exact ⟨w', c.lt ▸ kw, c.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨c.good ▸ y2, c.ev.1 ▸ o2⟩, by rw [b.ev.1, c.ev.1]; exact y3, (oeq_tr a c).2 y4, (c.seen ..).trans y5⟩
theorem whole_WO (h : WholeWO (designVH P Hs em) accts roles ok mde B L) : WholeWO (node P (nrm P Hs) em none) accts roles ok mde (fun x => B x && dk em roles x) L := by
  intro p q ow kp kq g g' l n
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨r, kr, x1, x2, x3⟩ := h u v (a.own ow ▸ ow) (a.lt ▸ kp) (b.lt ▸ kq) g g' l ((b.own (n ▸ ow)).trans (n.trans (a.own ow).symm))
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o')
  exact ⟨r', d.lt ▸ kr, d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d).2 x3⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder.NodeModel
namespace LedgerRules.QuadSorting
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.PlanWorlds.WireOrder LedgerRules.Priv.TallyMatch LedgerRules.Priv.DeliverySim
variable {P : Par} {two : Bool} {d m R : Nat} (em : Bool) (h : P.QuadOk two false d m R) [fl : Flo P (hQuad P two false d m R)] (mde : Mode) (a : List Acct) (C : List Role)
include h
theorem paid_of {B L} (s : ∀ x, B x = true → inPaid (dialOf P two R) x = true)
    (hk : ∀ x y, B x = true → B y = true → x.map PostAnswers.hbit = y.map PostAnswers.hbit → LeakEq (L C x) (L C y) → HK (dialOf P two R) C x y) :
    Cores P two d m R em (AllWO · a C ends mde · L) C B :=
  have k := @PlanWorlds.paidQuad P a C ⟨d, m⟩ two R h fl mde B L s hk; have l := hQuad_plaw h.ok h.start
  have s := sim_K h.ok h.live.vt l; have r := RefusingCore.sim (em := em) h.ok h.live.vt l; have v := NodeModel.sim (em := em) h.ok h.live.vt l
  ⟨⟨priv_WO s k.1, count_WO s k.2.1, whole_WO s k.2.2⟩, ⟨RefusingCore.priv_WO r k.1, RefusingCore.count_WO r k.2.1, RefusingCore.whole_WO r k.2.2⟩,
    dk_eq em C B ▸ ⟨NodeModel.priv_WO v (RefusingCore.priv_WO r k.1), NodeModel.count_WO v (RefusingCore.count_WO r k.2.1), NodeModel.whole_WO v (RefusingCore.whole_WO r k.2.2)⟩⟩
/-- paid on own keys: at the design's leak; and, when P.own = false, at L0 under the anchor policy -/
theorem paid (dc f F) : let g := dialOf P two R
    Cores P two d m R em (AllWO · a C ends mde · (leakK g)) C (inPaid g) ∧ (P.own = false →
    Cores P two d m R em (AllWO · a C ends mde · (leakBaseD dc)) C fun x => inPaid g x && decl g dc x && LedgerRules.Sort.policy f F g dc C x) :=
  have an := @Bool.and_eq_true_iff; have mx := P.MAX.toNat_lt
  ⟨paid_of em h mde a C (fun _ => id) fun _ _ _ _ _ => kk_of_iso ⟨rfl, rfl, fun _ => rfl⟩, fun ow => paid_of em h mde a C (fun _ b => (an.1 (an.1 b).1).1) fun _ _ p q hb =>
    hk_rel ⟨rfl, rfl, fun _ => rfl⟩ (cor_of_decl mx ow (an.1 (an.1 p).1).2) (cor_of_decl mx ow (an.1 (an.1 q).1).2) hb (an.1 p).2 (an.1 q).2⟩
end LedgerRules.QuadSorting
#print axioms LedgerRules.QuadSorting.paid
