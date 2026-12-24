import LedgerRules.LivenessLaws
import LedgerRules.ClosureDuties
import LedgerRules.ServiceAsks
import LedgerRules.SignedStepsLoseOrder
import LedgerRules.ProfileBoxSync
/-! Games deleg, delegAll, order, prune, canon, agg. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.CoreGames
open Safe List
open Safe.X.SignedPlans (coreX extB cl_B fin_cl)
open WideSignerGames (itemQ linksQ extraQ hitsW)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {full : Bool} {Q : W → Prop} {E : Env W} {mde : Mode}
variable (o P em Hs low full) in
abbrev cB : Core W := coreX (extB o P em Hs low (arch o P Hs) full)
variable {w : World (cB o P em Hs low full)} {Gh G : Ghost (cB o P em Hs low full)}
theorem noMQ (c : Closed o Q) {x} (h : DQ Q (dFact (.s x))) : DQ Q (dFact (.s (noM o x))) := have u := Key.cl_fs.1 h; Key.cl_fs.2 ⟨u.1, c.zero, u.2.2⟩
theorem ccQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) : ∀ y ∈ p.links o P, DQ Q (dFact (.s y.1)) ∧ Q (ccw o y) := fun y m =>
  have g := linksQ c vp a y m; ⟨g.1, c.H _ _ (forall_mem_cons.2 ⟨g.2.2.2.1, forall_mem_cons.2 ⟨g.2.2.1, forall_mem_singleton.2 (itemQ c (noMQ c g.1))⟩⟩)⟩
theorem finQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) : DQ Q (dPlan (p.fin o P)) := fin_cl c.zero (fun y m => (ccQ c vp a y m).2) a
theorem req_le {p : Plan W} {nk all f x1 rg} (h : PlanOk o P p nk all f x1 rg) :
    (Doc.cons (dSReq (p.fin o P).q) (.ws (p.au :: (p.q.cells.take 1).map fun c => o.H DomainTagNumber.co [p.tmp, c.z]))).size ≤ (dPlan p).size := by
  have a : (dHd (p.fin o P).q.hd).size ≤ (dHd p.q.hd).size + p.q.hd.As.length := by
    simp only [dHd, Plan.fin, Plan.withMemo, Plan.cc, Doc.list, Doc.size, size_ws, length_append, length_map, length_range]; omega
  have b : p.hx.length ≤ (dl (dl dHX) p.hx).size := by rw [size_dl]; exact len_le_sum _ _ fun _ => Nat.le_max_left ..
  have := h.lenAs; have := h.lenHx
  have e : ∀ h, (dSReq { p.q with hd := h }).size + max 1 (dHd p.q.hd).size = (dSReq p.q).size + max 1 (dHd h).size := fun _ => by
    simp only [dSReq, Doc.list, Doc.size]; omega
  have : (dSReq (p.fin o P).q).size + _ = _ := e (p.fin o P).q.hd
  simp only [dPlan, Doc.list, Doc.size, size_ws, length_cons, length_map, length_take, length_nil]; omega
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cB o P em Hs low full)) ms = some w) : Clean Q w :=
  run_clean (c := coreB o P em Hs low _ full) (Safe.X.SignedPlans.dutyB (Safe.X.dutyL (fun p a n t m j g h => pl.nf k.good _ (by
      obtain ⟨k1, k2, k3, _⟩ := k.keys p a.2
      have z := k.good.mkOf (P := P) k3 (k.good.h2 (t := DomainTagNumber.ow) k1 k2) (dq_note.1 g).2.2 (dq_note.1 g).2.1
      rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [z, k.good.h2 z (k.good.num _), k.atom.2.1 _ _])) (Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law))) (Variants.WideSignerGames.dutyW k pl vp hP law) k.good.zero fun _ a => ⟨ccQ k.good vp a,
      fun c m => k.good.h2 (dq_plan.1 a).2.2.1.2 (dq_cell.1 ((dq_plan.1 a).2.1.req.2 c m)).2.2.1.1⟩) r fun p _ => k.atom.1 p
theorem plan_key (i : Inv E w Gh) {r x} (h : w.plan? r = some x) {j} (k : Plan.Key x.plan j) : ∃ y ∈ x.req.ins, y.1.2 = j := by
  obtain ⟨b, mb, _, ok⟩ := i.plan r x h
  obtain ⟨n, _, _, _, _, pt⟩ := (i.born b mb).made
  rw [ok.same.2.2.1]
  refine part_key (low := low) (dk := ()) pt ?_ k
  cases c : x.closed
  · exact .inl (by rw [← ok.opn c])
  · exact let ⟨_, _, _, e, _⟩ := ok.join c; .inr ⟨_, _, e⟩
section
variable (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean Q w)
include k pl vp hP law i cl
/-- V is proved from the job and the chain, before or after the press; S from the plan alone -/
theorem delegable {t : Nat} {n} (hn : w.nodes[t]? = some n) (early) : undelegable E w early false n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  have lq := fun {K} s => linksQ (P := P) (k.cl K) vp (finQ (k.cl K) vp (k.dq gp s))
  refine fun _ => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (finQ (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))) fun j q => ?_,
    extraQ (lq fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨_, m1, rfl⟩ := mem_map.1 ms
      obtain ⟨u, m2, q⟩ := mem_flatMap.1 m1
      have := fun K s => lq (K := K) s u m2
      rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · exact .inl ⟨trivial, can_gen fun K hK => let g := this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)
          dq_tup.2 (by simp [g.2.1, g.2.2.1])⟩
      · exact .inl ⟨trivial, can_gen fun K hK => let g := this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)
          dq_tup.2 (by simp [g.2.2.1, g.2.2.2.1])⟩
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [stepB, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp (finQ k.good vp gp) fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
/-- with L's witnesses in the job a prover makes the whole version -/
theorem no_delegAll {sm} {w : World (cB o P em Hs low true)} {Gh} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok)
    (law : Sound o P Hs) (ek : EnvOk o E) (i : Inv E w Gh) (cl : Clean Q w) (tmp : Tmp E w (lvB sm)) :
    win mde E w .delegAll = false := win_false fun _ n hn => by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  have lq := fun {K} s => linksQ (P := P) (k.cl K) vp (finQ (k.cl K) vp (k.dq gp s))
  refine fun tx => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (finQ (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))) fun j q => ?_,
    extraQ (lq fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨_, m1, rfl⟩ := mem_map.1 ms
      obtain ⟨u, m2, q⟩ := mem_flatMap.1 m1
      obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built (lvB sm) hP i h
      obtain ⟨_, _, _, po⟩ := i.plan r x h
      obtain ⟨_, Dp, pr, _⟩ := po.press _ (plan_txid (lvB sm) i h tx.2)
      obtain ⟨ss, dv, sg⟩ := pressed (lvB sm) hP ek B (plan_memo (lvB sm) i h) pr.party
      cases dv.symm.trans pr.sign
      have nh : ∀ {v m}, (∀ a ∈ E.accts, vkOf (cB o P em Hs low true) E a ≠ v) → sigOk E w (x.sigs ++ []) (v, m) = true := fun g =>
        Bool.or_eq_true_iff.2 (.inr (by
          simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]; exact fun a m _ => g a m))
      obtain ⟨a, b, c⟩ := links_ok hP ((lvB (full := true) (em := em) (Hs := Hs) (low := low) sm).fin hP B (plan_memo (lvB sm) i h)).ok (ok := sigOk E w (x.sigs ++ [])) ((Decidable.em (x.req.ins = [])).elim
        (fun q => nh fun a m => (tmp r x h a m).1 q) fun q => Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (mem_append_left _ (sg q)))))
        (fun v m _ => nh fun a q e => (tmp r x h a q).2 (e ▸ m)) u m2
      have g := fun K s => dq_cons.1 (dq_dl.1 (k.dq (K := K) (extraQ (full := true) (linksQ k.good vp (finQ k.good vp gp))) s) u m2)
      rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 (rows_ok (Hs := Hs) ⟨a, b, c⟩ _ (.head _))⟩
        · have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
          exact dq_tup.2 (by simp [this.1, dq_ws.1 this.2])
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨_, if_pos (beq_self_eq_true _), (Bool.and_true _).trans c⟩⟩
        have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
        have th := dq_ws.1 this.2 _ (.head _)
        refine dq_tup.2 (forall_mem_cons.2 ⟨dq_w.2 ?_, forall_mem_singleton.2 (dq_w.2 th)⟩)
        obtain ⟨_, _, rfl⟩ := mem_map.1 m2
        dsimp only; split
        · exact dq_ws.1 (dq_list.1 this.1 _ (.head _)) _ (.head _)
        · exact (k.cl K).H _ _ (forall_mem_singleton.2 ((k.cl K).H _ _ (forall_mem_singleton.2 th)))
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [stepB, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp (finQ k.good vp gp) fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
/-- no prover runs after the press -/
theorem not_late {sm} (vp : VirtPub o P) (k : Knows o E Q) (cl : Clean Q w) (tmp : Tmp E w (lvB sm)) (n) : late E w n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => Bool.eq_false_iff.1 (Bool.and_eq_false_iff.2 (.inr ((Option.any_eq_false _ _).2 fun z e0 => ?_)))
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  refine Bool.and_eq_false_imp.2 fun ru => runs_owns [] fun s ms => ?_
  obtain ⟨tb, ru⟩ := Option.isSome_iff_exists.1 ru
  obtain ⟨ms, fl⟩ := mem_filter.1 ms
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨an, ws, _, _, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
  rcases mem_append.1 ms with q | q
  · obtain ⟨s, m1, q⟩ := mem_map.1 q
    obtain ⟨_, _, _, r, _, rfl | rfl⟩ := st s (mem_filter.1 m1).1
    · exact ⟨_, _, [], q.symm, R_vnil r, rfl⟩
    · cases (mem_filter.1 m1).2
  obtain ⟨_, m1, rfl⟩ := mem_map.1 q
  obtain ⟨sg, rf, -⟩ := runs_own ru _ _ ms
  refine ⟨_, _, sg, rfl, rf, ?_⟩
  obtain ⟨_, m2, q⟩ := mem_flatMap.1 m1
  obtain ⟨⟨⟨a, b⟩, i⟩, m3, rfl⟩ := mem_map.1 m2
  have hc := (getElem?_zip_eq_some.1 (mem_zipIdx_iff_getElem?.1 m3)).1
  rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · cases (Option.ite_none_right_eq_some.1 rf).2; rfl
  cases (Option.ite_none_right_eq_some.1 rf).2
  cases i with
  | succ i =>
    refine (Bool.and_true _).trans (Bool.or_eq_true_iff.2 (.inr ?_))
    simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact fun u mu _ g => (tmp r x h u mu).2 (g ▸ mem_map_of_mem (mem_of_getElem? (getElem?_tail.trans hc)))
  | zero =>
    refine absurd (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, (Option.any_eq_true _ _).2 ⟨_, rf, rfl⟩⟩, can_gen fun K hK => ?_⟩)
      (Bool.eq_false_iff.1 ((Bool.not_eq_true' _).mp fl))
    replace hK : (Doc.cons (dSReq (Plan.fin o P x.plan).q) (.ws (Plan.au x.plan :: ((Plan.q x.plan).cells.take 1).map fun c => o.H DomainTagNumber.co [Plan.tmp x.plan, c.z]))).words = K := hK
    have g := dq_cons.1 (k.dq (K := K) (dq_cons.2 ⟨(dq_plan.1 (finQ k.good vp gp)).2.1, dq_ws.2 (forall_mem_cons.2 ⟨(dq_plan.1 gp).2.2.1.1, forall_mem_map.2
      (fun c m => k.good.h2 (dq_plan.1 gp).2.2.1.2 (dq_cell.1 ((dq_plan.1 gp).2.1.req.2 c (mem_of_mem_take m))).2.2.1.1)⟩)⟩) (Perm.of_eq hK).subset)
    have au := dq_ws.1 g.2 _ (.head _)
    have th := dq_ws.1 g.2 _ (.tail _ (mem_map_of_mem (a := a) (mem_of_getElem? (i := 0) ((getElem?_take_of_lt (by decide)).trans hc))))
    have s := (k.cl K).sfact (P := P) g.1.req.1 (x.plan.q.lo + 0)
    exact dq_cons.2 ⟨cl_B.2.2 ⟨s, (k.cl K).H _ _ (forall_mem_cons.2 ⟨au, forall_mem_cons.2 ⟨th, forall_mem_singleton.2 (itemQ (k.cl K) (noMQ (k.cl K) s))⟩⟩)⟩,
      dq_tup.2 (forall_mem_cons.2 ⟨dq_w.2 au, forall_mem_singleton.2 (dq_w.2 th)⟩)⟩
theorem no_order {sm} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean Q w)
    (tmp : Tmp E w (lvB sm)) : win mde E w .order = false :=
  win_false fun _ n hn => Bool.or_eq_false_iff.2 ⟨delegable k pl vp hP law i cl hn true, not_late vp k cl tmp n⟩
theorem packB_le (hP : P.Ok) {ks nk x ck} {q : Req (Note W) W} {p : Plan W} {all f rg} (b : Built o P box ks nk x { q with memo := q.memo ++ p.cc o P } ck (p.fin o P) all f rg) {an find hist sig ws e fee n a}
    (hw : (p.fin o P).wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    (dPackS o P [((p.fin o P).body o P Hs e fee ws, n, a)]).size ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody ((p.fin o P).body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1, length_append, show (p.cc o P).length = _ from (by simp [Plan.cc] : _ = p.q.hd.As.length).trans (b.ok.lenAs.trans b.ok.len)] at s2
  have := (cells_le hP.C.1 all.length).1; have := show all.length ≤ q.ins.length + q.outs.length from b.size.1
  show max 1 (max 1 1 + (dEnt _).size) + 0 ≤ _
  rw [dEnt]; sz; rw [size_nat l]; omega
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      (x.plan.fin o P).wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = [((x.plan.fin o P).body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 e9
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans a3⟩
theorem plan_slim (L : Lv (extB o P em Hs low (arch o P Hs) full)) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv (low := low) (dk := ()) pt
  have ix := fun y m => ix _ (funded_pk L hP i fu y m).1
  rw [k.same.2.2.1]
  cases cl : x.closed
  · rw [k.opn cl]; exact close_slim a ix c
  · obtain ⟨_, _, _, j, _⟩ := k.join cl
    have j := (jn _ _).symm.trans j
    split at j
    · obtain ⟨_, c', e⟩ := Option.map_eq_some_iff.1 j; exact e ▸ (close_slim a ix c').shut
    · cases j
theorem plan_sigs (i : Inv E w G) {r x} (h : w.plan? r = some x) : x.sigs.length ≤ 1 := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  cases e : x.txid with
  | none => simp [k.idle e]
  | some id =>
    obtain ⟨_, D, pr, _⟩ := k.press id e
    obtain ⟨_, e8, q⟩ := Option.map_eq_some_iff.1 pr.sign
    obtain ⟨_, e9, rfl⟩ := Option.map_eq_some_iff.1 e8
    obtain ⟨y, s, rfl⟩ := Option.map_eq_some_iff.1 e9
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) (x.plan.fin o P).q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp
theorem mk_one (ch) (k : Pack W) : (cB o P em Hs low full).mkBlk ch [k] = [k] := mergeSort_singleton _
theorem mk_nil (ch) : (cB o P em Hs low full).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (L : Lv (extB o P em Hs low (arch o P Hs) full)) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ (dPackS o P k.pack).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs n.chain n.st := node_chain L i hn
  rw [Bool.eq_false_iff]
  simp only [winAt, mk_nil, ne_eq, Bool.or_eq_true, any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rintro (((((h | h) | h) | h) | ⟨⟨_, ix⟩, ⟨x, r⟩, m, h⟩) | ⟨⟨k, v⟩, m, (⟨x, e, _, h⟩ | h) | h⟩)
  · have := Nat.le_mul_of_pos_right (4 * P.dH + 16) (show 0 < 1 + n.chain.length.log2 by omega)
    exact absurd (Nat.le_trans (size_state hP law d c) (Nat.add_le_add_right this _)) (Nat.not_le.2 h.2)
  · cases h
  · cases h
  · have g := Nat.le_trans (wt_ge (o := o) (P := P) n.chain).2.2 (sum_mono (fun b => Nat.add_le_add_left (size_blkS (o := o) (P := P) (Hs := Hs) (low := low) b) 1) _)
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (length_map ..)) (size_store law d c)) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · have s := b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) _ (.head _)
      rcases my with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · exact Nat.not_le.2 h s
      · exact Nat.not_le.2 h (Nat.le_trans (req_le b.ok) s)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rw [q] at h; exact Nat.not_le.2 h (packB_le hP (L.fin hP b (plan_memo L i e)) hw (arch_n hP law.toSound ha))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack).size + 0 > 64 + 2 * (dPackS o P k.pack).size := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack).words := by simpa using (show y ∈ (dPackS o P k.pack).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y my _ (mem_append_right _ my)
theorem run_prune (L : Lv (extB o P em Hs low (arch o P Hs) full)) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cB o P em Hs low full)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) : (dPackS o P k.pack).sorted E.lt = true := by
  cases (i.pack k m).hon h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack k m).made _ a
    obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e9
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1]; exact ek ▸ so_pack rfl
  | agg _ _ _ e =>
    obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e9
    rw [← (Prod.mk.inj q).1, ev.lt]; exact so_pack (rising_sortOn ev.ord _ _)
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cB o P em Hs low full).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cB o P em Hs low full).docSReq ((cB o P em Hs low full).sreq r.plan r.p)).sorted E.lt = true := Bool.and_eq_true_iff.2 ⟨so_req, so_ws⟩
    have c : (Doc.list ((madeAll _ r.plan 0).map (cB o P em Hs low full).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cB o P em Hs low full).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cB o P em Hs low full).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      Bool.and_eq_true_iff.2 ⟨so_dl.2 fun s _ => by split; exact so_job; rfl,
        by cases full; rfl; exact so_dl.2 fun _ _ => by simp [dL, dn, db, Doc.sorted]⟩
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cB o P em Hs low full).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cB o P em Hs low full).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨this, ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cB o P em Hs low full).docAsk k).sorted E.lt = true := fun _ => ev.lt ▸ so_ask ev.ord
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_map.2 fun k mk => ev.lt ▸ ?_)
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)
    · exact Bool.false_ne_true
open PoolPackProfiles (Up up_sortOn) in
theorem no_aggB [Flo P Hs] {N : Slot o P Hs} {sm} (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) (c : Cx o P (aggAll w (lvB sm) N.sc)) :
    win mde E w .agg = false := have i := run_inv r
  (agg_eq mde E w).trans <| StampAggGame.no_agg (laB sm ev.ord) law pl kp kn (run_wf kn pl vp c.ok N.toSound r) i (fun k _ _ m h a => ⟨by
    cases (i.pack k m).hon h with
    | plan a =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
      obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e9
      obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
      show Up _ _ k.pack
      rw [← (Prod.mk.inj q).1]; exact ek ▸ pairwise_singleton ..
    | agg _ _ _ e =>
      obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e9
      show Up _ _ k.pack
      rw [← (Prod.mk.inj q).1]; exact up_sortOn ev.ord _ _, fun e z => by
    obtain ⟨_, a, -⟩ := Safe.X.SignedPlans.appB a
    have p := (congrArg (Blk.pass o P em) ((mk_one (full := full) (low := low) (em := em) (Hs := Hs) [] k.pack).trans (congrArg ([·]) z))).symm.trans (Safe.X.appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) (fun _ => StampAggGame.Meet.thin kn fun _ => ⟨rfl, Nat.le_add_left _ _⟩) c
end LedgerRules.ChainCircuits.Variants.CoreGames
