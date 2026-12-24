import LedgerRules.ShowBags
/-! Show + Cov => DP: one object at a time. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion
abbrev RC (c : Cx) := RK c.X c.Y c.al
variable {lt lt' : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {c : Cx} (hP : P.Ok) (h : Hy c.X c.Y c.al)
  {q q' : AllowedLeakage.Plan} {x : PlanRec (cD lt P two Kc)} {x' : PlanRec (cD lt' P two Kc)} (B : BrP c q x) (B' : BrP c.symm q' x')
theorem nfok (hP : P.Ok) : NfOk (hGap P two Kc) := fun lt k j => by simp only [hGap, nfOf, uN, hP.on]; rfl
theorem dev_eq {accts roles p D ss} {r : SReq Term} (e : device (cD lt P two Kc) (symEnv accts roles lt) p r = some (D, ss)) :
    ss = if r.tau.isNone then [(auT p, r.msg (symOps lt) P)] else [] := by
  simp only [device, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨y, e, _, rfl⟩ := e
  have e2 : y.2 = if r.tau.isNone then [(auT p, r.msg (symOps lt) P)] else [] :=
    (PlanLayout.ite_some e).elim (fun k => (congrArg Prod.snd (Option.some.inj k.2)).symm) fun k => nomatch k.2
  rw [e2]
  refine List.filter_eq_self.2 fun y m => ?_
  have : y.1 = auT p := by split at m <;> simp at m; rw [m]
  rw [this, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
  by_cases k : ∃ a ∈ accts, a.1 = p
  · obtain ⟨a, n, rfl⟩ := k; exact .inr ⟨a, n, by simp; rfl⟩
  · refine .inl fun a m => bne_iff_ne.2 fun e => k ⟨a, m, ?_⟩
    have e : auT a.1 = auT p := e
    simpa [auT, H, Term.ofList] using e
include B in
theorem ord_ne : q.ord ≠ [] := fun e => by have := B.laid.n.1; rw [← B.wire.1, e] at this; cases this
include h in
theorem lv_of {l r r'} (f : c.al.op r r') (k : Keys c l r r') : Lv c.X c.Y c.al l r r' := fun t s => by
  have s' := (sp_iff h.g f).1 s
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 ((h.wx.scA r t (op_run h f).1 s.1).2 s.2)
  obtain ⟨a', e'⟩ := Option.isSome_iff_exists.1 ((h.wy.scA r' t (op_run h f).2 s'.1).2 s'.2)
  simp only [LeakWd.acc, e, e', Option.getD_some]; exact k t a a' s e e'
include B B'
theorem slot_at {Z p p'} (e : p.acts = q.acts ∧ p.ord = q.ord) (e' : p'.acts = q'.acts ∧ p'.ord = q'.ord) (k : All2 (SlotM Z p p') p.ord p'.ord) :
    c.X.n q.me = c.Y.n q'.me ∧ ∀ t, t < c.X.n q.me → Z (c.orig q.me t) (c.symm.orig q'.me t) := by
  have n : c.X.n q.me = c.Y.n q'.me := by have := MoveVerdicts.len k; rwa [e.2, e'.2, B.wire.1, B'.wire.1] at this
  refine ⟨n, fun t l => ?_⟩
  have := MoveVerdicts.get k 0 0 t (by rw [e.2, B.wire.1]; exact l)
  unfold SlotM at this
  rwa [e.1, e.2, e'.1, e'.2, B.wire.2 t l, B'.wire.2 t (show t < c.Y.n q'.me from n ▸ l)] at this
theorem cr_of (t : q.ext.till = q'.ext.till) (l : q.len = q'.len) (m : ∀ i, i < q.len → c.al.atm (6 * q.memo + 1, i) (6 * q'.memo + 1, i)) :
    CR c.X c.Y c.al x.plan.q.hd x'.plan.q.hd := by
  obtain ⟨_, _, a3, a4, a5, a6⟩ := B.hd; obtain ⟨_, _, b3, b4, b5, b6⟩ := B'.hd
  exact ⟨a4.trans b4.symm, by rw [a3, b3, t], by rw [a6, b6, ← l]; exact all2_map fun i k => rk_M (.atm (m i (List.mem_range.1 k))), by rw [a5, b5]; exact rkn 0 0⟩
include hP h
theorem x1_eq (f : c.al.op q.me q'.me) : x.plan.dr.x1 = x'.plan.dr.x1 := by
  have e := (h.g.lk _ _ _ _ (op_lk h f (c_pos hP B.laid).1)).2.2.1
  rw [B.laid.nums, show c.Y.nums _ _ = _ from B'.laid.nums 0, op_ru h f] at e
  have lim : ∀ a b x a' b' y : UInt64, ((limbs a b x 0 : Nat) : Int) = (limbs a' b' y 0 : Nat) → x = y := fun a b x a' b' y e => by
    have := a.toNat_lt; have := b.toNat_lt; have := a'.toNat_lt; have := b'.toNat_lt
    simp only [limbs, UInt64.toNat_zero] at e; exact UInt64.toNat_inj.1 (by omega)
  exact lim _ _ _ _ _ _ e
theorem hr_of (n : c.X.n q.me = c.Y.n q'.me) (cl : ∀ j, j < c.X.c q.me → c.al.cl q.me j q'.me j) (v : q.pub = q'.pub) (u : q.ext.coin = q'.ext.coin) :
    HR c.X c.Y c.al x.plan.q.hd x'.plan.q.hd ∧ (c.al.op q.me q'.me →
      Laid P lt' c.Y q'.me x.plan.dr.x1 (0 - x.plan.q.hd.vbal) (x.plan.q.hd.coin == 0) x'.plan) := by
  have v : x.plan.q.hd.vbal = x'.plan.q.hd.vbal := by rw [B.hd.1, B'.hd.1, v]
  have u : x.plan.q.hd.coin = x'.plan.q.hd.coin := by rw [B.hd.2.1, B'.hd.2.1, u]
  exact ⟨hr_solo hP h B.laid B'.laid B.solo B'.solo n cl v u, fun f => by rw [v, u, x1_eq hP h B B' f]; exact B'.laid⟩
theorem body_dr {e fee b b' st st'} (a : Prv x e fee b st) (a' : Prv x' e fee b' st') (n : c.X.n q.me = c.Y.n q'.me)
    (pr : ∀ t, t < c.X.n q.me → c.al.pr q.me t q'.me t e) (ff : c.al.ff q.me q'.me fee) (v : q.pub = q'.pub) (u : q.ext.coin = q'.ext.coin)
    (cr : CR c.X c.Y c.al x.plan.q.hd x'.plan.q.hd) : DR (RC c) (dBody b) (dBody b') := by
  obtain ⟨an, _, _, _, p, rfl, _⟩ := a; obtain ⟨an', _, _, _, p', i, _⟩ := a'
  have cc : c.X.c q.me = c.Y.c q'.me := by simp only [LeakWd.c, n, h.g.C]
  have fe := h.g.ff _ _ _ ff
  have hr := (hr_of hP h B B' n (fun j l => by
    have C := h.wx.C
    have : j * c.X.C < c.X.n q.me := by
      have := (Nat.le_div_iff_mul_le C).1 (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
    have am := (h.g.pr _ _ _ _ _ (pr _ this)).1
    exact ⟨⟨l, am.1, fun z => ⟨fe, cc ▸ z.1⟩⟩, cc ▸ l, (show c.symm.X.C = c.X.C from h.g.C.symm) ▸ am.2, fun z => ⟨fe.symm, cc ▸ z.1⟩⟩) v u).1
  rw [← B.run.2.2.1] at p; rw [← B'.run.2.2.1] at p'
  obtain ⟨t, t', e1, e2, _, d⟩ := real_form hP h B.laid B'.laid B.solo B'.solo (nfok hP) p p' i.symm
    ⟨n, pr, B.run.2.1.trans B'.run.2.1.symm, fun _ => ff⟩ B.run.1 B'.run.1 hr cr
  cases e1; cases e2; exact d
theorem job_dr {e fee b b' st st'} (a : Prv x e fee b st) (a' : Prv x' e fee b' st') (f : c.al.op q.me q'.me) (k : Keys c 2 q.me q'.me)
    (v : q.pub = q'.pub) (u : q.ext.coin = q'.ext.coin) : DR (RC c) (dl (jobD lt) st) (dl (jobD lt') st') := by
  obtain ⟨an, _, _, _, p, rfl, _⟩ := a; obtain ⟨an', _, _, _, p', i, _⟩ := a'
  obtain ⟨hr, l⟩ := hr_of hP h B B' (n_eq h.g f) (fun j => op_cl h f) v u; replace l := l f
  rw [← B.run.2.2.1] at p; rw [← B'.run.2.2.1] at p'
  exact real_job hP h B.laid l hr B.solo B'.solo (nfok hP) p p' i.symm f (lv_of h f k) (B.nw.1.trans B'.nw.1.symm) (by rw [B.nw.2, B'.nw.2, hr.coin])
variable (m : Memo c q q') (f : c.al.prs q.me q'.me) (k : Keys c 3 q.me q'.me)
include m f k
theorem sreq_dr : DR (RC c) (dSReq x.plan.q) (dSReq x'.plan.q) := by
  have o := (h.g.prs _ _ f).1
  obtain ⟨hr, l⟩ := hr_of hP h B B' (n_eq h.g o) (fun j => op_cl h o) m.1 (by rw [m.2.1]); replace l := l o
  exact real_sreq hP h B.laid l hr f (lv_of h o k) (B.solo.lo.trans B'.solo.lo.symm) (cr_of B B' (by rw [m.2.1]) m.2.2.1 m.2.2.2)
theorem plan_dr (pf : c.pf q.me q'.me) (ac : c.X.tf q.me = false → c.ac (c.X.own q.me) (c.Y.own q'.me))
    (js : ∀ t, c.X.sp q.me t → (c.X.acc q.me t).2 = (c.Y.acc q'.me t).2) : DR (RC c) (dPlan x.plan) (dPlan x'.plan) ∧
    All2 (fun a b : Term × Term => RC c a.1 b.1 ∧ RC c a.2 b.2) (if x.plan.q.tau.isNone then [(auT x.p, x.plan.q.msg (symOps lt) P)] else [])
      (if x'.plan.q.tau.isNone then [(auT x'.p, x'.plan.q.msg (symOps lt') P)] else []) := by
  have o := (h.g.prs _ _ f).1
  obtain ⟨hr, l⟩ := hr_of hP h B B' (n_eq h.g o) (fun j => op_cl h o) m.1 (by rw [m.2.1]); replace l := l o
  have lo := B.solo.lo.trans B'.solo.lo.symm
  have cr := cr_of B B' (by rw [m.2.1]) m.2.2.1 m.2.2.2
  refine ⟨real_plan hP h B.laid l hr pf (lv_of h o k) ac lo cr js (B.nw.1.trans B'.nw.1.symm) ?_ (real_prev hP h B.laid l hr o B.solo.own B'.solo.own), ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := B.dr; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := B'.dr
    have cp := op_cap h o B.run.2.1
    have e7 : x.plan.dr.w = x'.plan.dr.w := by rw [a7, b7, cp.1]; rfl
    have e8 : x.plan.dr.cap = x'.plan.dr.cap := by rw [a8, b8, cp.2]; rfl
    unfold dDraft
    rw [a1, a2, a3, a4, a5, a6, x1_eq hP h B B' o, b1, b2, b3, b4, b5, b6, e7, e8, B.laid.dr.1, B.laid.dr.2.1, B.laid.dr.2.2 B.run.2.2.2.1,
      l.dr.1, l.dr.2.1, l.dr.2.2 B'.run.2.2.2.1]
    exact dr_list (.cons (dr_hd ⟨hr.n, hr.vbal, hr.coin, .nil⟩ ⟨cr.branch, cr.till, .nil, cr.lane⟩) (.cons (dr_ws (.cons (rkn 0 0)
      (.cons (real_au hP h B.laid l hr f ac) (.cons (rk_cw h o (q := .tr) B.run.2.2.2.1 (by simp) ⟨by simp, by simp⟩) (.cons (rk_gr h o B.run.2.2.2.1)
      (.cons (op_rk h o) (.cons (nt_rel h ((h.g.op _ _ o).1 B.run.2.1)).2.2.1 .nil))))))) (.cons (dr_dn _) (.cons .nil (.cons .nil .nil)))))
  · rw [(laid_eq hP (h.wx.loc _) B.laid).2.2.2.2.2.2.1, (laid_eq hP (h.wy.loc _) l).2.2.2.2.2.2.1, ← B.run.2.2.1, ← B'.run.2.2.1]
    simp only [LeakWd.tau, ← (h.g.prs _ _ f).2]
    by_cases e : c.X.tf q.me = true
    · simp only [e, if_true, Option.isNone_some, Bool.false_eq_true, if_false]; exact .nil
    · simp only [e, if_false, Option.isNone_none, if_true]
      exact .cons ⟨rk_M (.ac (ac (Bool.eq_false_iff.2 e))), real_msg hP h B.laid l hr o lo cr⟩ .nil
end LedgerRules.Priv.DeliverySim
