import LedgerRules.ClosedPlanWordsLemmas
/-! Numbers of plans and packs name one event; versions in closed form. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {p : KP P Hs accts roles}
variable (g : Pl p) {k : Nat} {u v : KW p} {m e}
include g
variable (hP : P.Ok) (nt : taped p.w = false)
include hP nt
theorem ver_at {k n r f an e} (h : Ver p k n r f an e) : ∃ y x c nd, (∀ j u, k ≤ j → Upto p j u → u.plan? r = some x) ∧ x.closed = true ∧
    p.w.pack? n = some y ∧ p.w.plan? r = some x ∧ x.plan.q.chg (symOps p.lt) P = some c ∧ p.w.nodes[an]? = some nd ∧
    y.pack = [(⟨x.plan.q.hd, .ofNat e, (wired x.plan).map (pairOf p x.p e), .ofNat f, (atFee c f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] ∧
    y.rel = k + 1 ∧ e = P.x nd.chain.length ∧ f < 2 ^ 64 ∧ okd p y = true ∧
    Before p k an ∧ ∀ i ∈ y.oks, i = x.plan.q.hd.m (symOps p.lt) P := by
  obtain ⟨tip, hs, h⟩ := h
  obtain ⟨u, m, v, a⟩ := at_ex h
  have d := a.did g
  have sp : v.packs = (sk v).packs := rfl
  generalize ent p k = dd, sk v = s at d sp
  cases d with
  | @prove _ _ _ _ dp n0 _ nd x dk st dk' y h0 pa hn hx tx pr rl ap =>
  obtain ⟨G, i⟩ := Upto.inv a.pre
  have keep : ∀ j w, k ≤ j → Upto p j w → w.plan? r = some x := fun j w l b => (Upto.le a.pre b l).pressed r x hx tx
  have fin := keep _ _ (Nat.le_of_lt a.lt) pre_all
  have ti := plan_txid i hx tx
  have cl := i.closed hx (i.id_of hx ti)
  obtain ⟨_, iq, ck, gr, _, B⟩ := birth hP g nt fin
  obtain ⟨ord, dg, _, C⟩ := B.cf cl
  obtain ⟨c, c1, _⟩ := C.chg hP
  obtain ⟨_, _, ok⟩ := C.ok
  obtain ⟨z, pr', q⟩ := Option.map_eq_some_iff.1 pr
  have dr : nd.chain = n0.chain.drop dp := by
    obtain ⟨ls, w⟩ := i.node _ _ h0
    obtain ⟨b, gb, e, _⟩ := w.down pa
    cases gb.node.symm.trans hn; exact e
  have ln : n0.chain.length - dp = nd.chain.length := by rw [dr, length_drop]
  have fl : f < 2 ^ 64 := by
    obtain ⟨_, _, t⟩ := Option.bind_eq_some_iff.1 pr'
    obtain ⟨_, _, t⟩ := Option.bind_eq_some_iff.1 t
    obtain ⟨_, t, _⟩ := Option.bind_eq_some_iff.1 t
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (guard_some.1 t)).1
  obtain ⟨an', ws, e1, e2, e3, _⟩ := prove_mem (k := z.1) (st := z.2) pr'
  obtain ⟨_, _, an'', f1, f2, f3⟩ := chain_top (node_chain i hn)
  replace f1 := pre_get (ancs_pre nd.chain (n0.chain.take dp)) f1
  erw [show n0.chain.take dp ++ nd.chain = n0.chain by rw [dr]; exact take_append_drop ..] at f1
  cases (ln ▸ e1 :).symm.trans f1
  have ex : tagEpoch (KCo p) nd = P.x nd.chain.length := by
    show (_ - (P.lag + 1)) / P.E = _
    rw [Par.x, Nat.sub_sub, Nat.add_comm]
  have yp : y.pack = [(⟨x.plan.q.hd, .ofNat (tagEpoch (KCo p) nd), (wired x.plan).map (pairOf p x.p (tagEpoch (KCo p) nd)), .ofNat f,
      (atFee c f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] := by
    have pa := ok.pairs (Hs := nrm P Hs) hP e2 (P.x an'.n) f
    refine (congrArg Prod.fst q).symm.trans (e3.trans ?_)
    rw [anchor, ex]
    erw [f3, ← f2]
    congr 2
    show Body.mk x.plan.q.hd _ (Plan.body _ _ _ _ (P.x an'.n) f ws).pairs _ _ = _
    erw [pa, c1, (C.get hP).1, map_map, map_map]
    congr 1
    refine map_congr_left fun t mt => ?_
    obtain ⟨j, _, b⟩ := mem_filterMap.1 mt
    rcases raws_at b with ⟨w, b', rfl⟩ | ⟨_, w, _, _, rfl⟩
    · rw [C.au (ne_nil_of_mem (mem_of_getElem? b'))]
      simp only [Function.comp, pairOf, nfT, bSp, if_true, UInt64.ofNat_add]; rfl
    · rfl
  refine ⟨y, x, c, nd, keep, cl, ?_, fin, c1, pre_get (Upto.fin a.pre).nodes hn, yp, rl.trans a.t, ex, fl, ?_,
    node_from g a.pre (List.getElem?_eq_some_iff.1 hn).1, fun j m => ?_⟩
  · exact pack?_iff.2 (pre_get a.le.2.packs (by rw [sp]; exact getElem?_concat_length))
  · rw [okd, yp]
    show ((x.plan.q.hd.coin % 2 == 0 || y.oks.contains (x.plan.q.hd.m (symOps p.lt) P)) && true) = true
    rw [Bool.and_true, Bool.or_eq_true, beq_iff_eq, contains_iff_mem, show x.plan.q.hd.coin = x.req.ext.coin from congrArg Hd.coin C.hd]
    exact B.coin.imp_right fun e => ap ▸ (by simp [approval, e, ti])
  · rw [ap, approval, ti] at m; split at m; exact mem_singleton.1 m; cases m
end LedgerRules.Criterion.PlanWorlds.ReadBack
