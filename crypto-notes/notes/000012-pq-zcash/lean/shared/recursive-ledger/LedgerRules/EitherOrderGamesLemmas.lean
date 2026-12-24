import LedgerRules.EitherOrderSyncLemmas
import LedgerRules.SignedStepsLoseOrder
import LedgerRules.NodeOrderWithEnds
/-! The either-order node: order is met; 28 games, delegAll with the full job. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.EitherOrderNode
open Safe List
open Safe.X (coreX extO)
open WideSignerGames (dq_l itemQ)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode} {full : Bool}
  {w : World (cO o P Hs low full)} {Gh : Ghost (cO o P Hs low full)} {N : Slot o P Hs} {D : List (Safe.Call W)}
/-- no prover runs after the press -/
theorem not_late (k : Knows o E Q) (cl : Clean Q w) (tmp : Tmp E w (lvO full)) (n) : late E w n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => Bool.eq_false_iff.1 (Bool.and_eq_false_iff.2 (.inr ((Option.any_eq_false _ _).2 fun z e0 => ?_)))
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  refine Bool.and_eq_false_imp.2 fun ru => runs_owns [] fun s ms => ?_
  obtain ⟨tb, ru⟩ := Option.isSome_iff_exists.1 ru
  obtain ⟨ms, fl⟩ := mem_filter.1 ms
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
  rcases s with ⟨f, v⟩ | _; rotate_left; · cases (mem_filter.1 ms).2
  obtain ⟨sg, rf, -⟩ := runs_own ru f v ms
  refine ⟨f, v, sg, rfl, rf, ?_⟩
  obtain ⟨_, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨an, ws, _, _, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
  rcases mem_append.1 (mem_filter.1 ms).1 with q | q
  · obtain ⟨s, m1, q⟩ := mem_map.1 q
    obtain ⟨_, _, _, r, _, rfl | rfl⟩ := st s (mem_filter.1 m1).1
    · cases q; cases rf.symm.trans (R_vnil r); rfl
    · cases (mem_filter.1 m1).2
  obtain ⟨_, m1, q⟩ := mem_flatMap.1 q
  obtain ⟨_, m2, rfl⟩ := mem_map.1 m1
  obtain ⟨⟨⟨a, b⟩, i⟩, m3, rfl⟩ := mem_map.1 m2
  have hc := (getElem?_zip_eq_some.1 (mem_zipIdx_iff_getElem?.1 m3)).1
  rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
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
    have g := dq_cons.1 (k.dq (K := K) (Safe.X.cl_aux (Hs := Hs) (low := low) (ar := arch o P Hs) (full := full) gp
      (fun c m => k.good.h2 (dq_plan.1 gp).2.2.1.2 (dq_cell.1 ((dq_plan.1 gp).2.1.req.2 c m)).2.2.1.1) x.p) (Perm.of_eq hK).subset)
    have au := dq_ws.1 g.2 _ (.head _)
    have th := dq_ws.1 g.2 _ (.tail _ (mem_map_of_mem (a := a) (mem_of_getElem? (i := 0) ((getElem?_take_of_lt (by decide)).trans hc))))
    have s := (k.cl K).sfact (P := P) g.1.req.1 (x.plan.q.lo + 0)
    exact dq_cons.2 ⟨dq_l.2.2 ⟨s, (k.cl K).H _ _ (forall_mem_cons.2 ⟨au, forall_mem_cons.2 ⟨th, forall_mem_singleton.2 (itemQ (k.cl K) s)⟩⟩)⟩,
      dq_tup.2 (forall_mem_cons.2 ⟨dq_w.2 au, forall_mem_singleton.2 (dq_w.2 th)⟩)⟩
theorem no_order (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean Q w)
    (tmp : Tmp E w (lvO full)) : win mde E w .order = false :=
  win_false fun _ n hn => Bool.or_eq_false_iff.2 ⟨delegable k pl vp hP law i cl hn true, not_late k cl tmp n⟩
variable (E w Gh) in
def callsO (S : SC o P Hs) (g : Game) : List (Safe.Call W) := if g ∈ eleven then allC E w Gh (lvO full) S g else if g = .sync then syncC E w S else
  X.runB (X := extO o P Hs low (arch o P Hs) full) S E w Gh ++ (wits w).flatMap (witW S)
/-- any slot with its duties, any words and hash: all games but key, refee (terms), agg, syncList -/
theorem any_O [Flo P Hs] (law : Law o P Hs) (dl : Decl law (nfIn N D)) (dp : DeclP law) (pl : PubLaw o P Hs) (pv : P.LiveV) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) (ek : EnvOk o E)
    (kn : Knows o E Q) (ix : IdxInj o E) (c : Cx o P D) {ms} (r : run E (World.start (cO o P Hs low full)) ms = some w) {g}
    (hg : g ∉ [.key, .refee, .agg, .syncList]) (sl : g = .sync → SyncLaw o P Hs) (d : g = .delegAll → full = true)
    (tmp : g ∈ [Game.reprove, .refork, .bump, .order, .delegAll] → Tmp E w (lvO full)) (k : callsO E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn pl vp c.ok law.toSound r
  by_cases h : g ∈ eleven
  · exact live_like _ law dl pv.n pv.win ek ix c r h (fun q => tmp (by revert q; cases g <;> decide)) ((Perm.of_eq (if_pos h)).symm.subset.trans k)
  cases g
  case prune => exact run_prune c.ok hC.1 law dp pl vp kn r
  case canon => exact no_canon ek i
  case deleg => exact no_deleg kn pl vp c.ok law.toSound i cl
  case order => exact no_order kn pl vp c.ok law.toSound i cl (tmp (by decide))
  case delegAll => cases d rfl; exact no_delegAll kn pl vp c.ok law.toSound ek i cl (tmp (by decide))
  case sync => exact no_sync (lvO _) kn pl (sl rfl) ek law dl vp ⟨pv.dI, hC.2⟩ pv.n pv.win c i cl k
  all_goals first | exact absurd (by decide) hg | exact absurd (by decide) h | exact X.no_win (N := N) (lvO full).like c k i ek mde _ (by decide)
/-- on free terms, one order: also key and refee -/
theorem terms_O [Flo P Hs] (hP : P.Ok) (pv : P.Live) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) (op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)) {lt a b ms w} (t : StrictTotal lt)
    (law : Law (symOps lt) P Hs) (dl : ∀ ok, Decl law ok) (dp : DeclP law) (pl : PubLaw (symOps lt) P Hs)
    (nf : ∀ mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs)
    (r : run (symEnv a b lt) (World.start (nodeO P Hs full Term (symOps lt))) ms = some w) {g} (hg : g ∉ [.agg, .syncList])
    (sl : g = .sync → SyncLaw (symOps lt) P Hs) (d : g = .delegAll → full = true) : win mde (symEnv a b lt) w g = false := by
  have nv : P.vt.on = false := by rw [pv.vt]; rfl
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  by_cases k : g = .key
  · exact k ▸ X.key_X (Y := fun _ _ o => extO o P Hs (fun _ => 0) (arch o P Hs) full) op
      (fun _ _ _ h D => X.dutyO (X.dutyW h D _ _) fun _ _ _ _ => h.co ..) mde lt a b ms w t r
  by_cases f : g = .refee
  · exact f ▸ X.refee_X (lvO full).like X.embO (fun _ _ _ h S => X.sealO h nv S) hP nv nf
      (fun _ c ch a => (archOk hP law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  exact any_O (N := .plain law.toSound nv) law (dl _) dp pl ⟨pv.vt ▸ empty_nat, pv.n, pv.win, pv.dI⟩ hC ev knows_sym idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r
    (by revert hg k f; cases g <;> decide) sl d (fun _ => tmp_sym _ hP (run_inv r)) (Subset.refl _)
variable {two : Bool} {d m R : Nat}
/-- hGap: 28 games with order, both modes, every order of words; delegAll with the full job -/
theorem node_O [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) (hl : two = true → P.lag = 0) (g)
    (hg : g ∉ [.agg, .syncList]) (d : g = .delegAll → full = true) : Meets (nodeO P (hGap P two R) full) mde g := LedgerRules.Solo.meets fun lt _ _ _ _ t r =>
  have u := fun ok => duties_hGap (o := symOps lt) (R := R) (ok := ok) hP pv hl (ord_of t) (numInj_sym lt)
  terms_O hP pv hC (fun lt p => Key.open_hGap lt p (by rw [pv.vt]; rfl) two R) t _ (fun ok => (u ok).decl) (u fun _ _ => True).prune (hGap_pub ..)
    (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r hg (fun _ => (u fun _ _ => True).sync) d
/-- hQuad read in the order with ends: the same but sync -/
theorem node_OQuad [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) (g)
    (hg : g ∉ [.agg, .syncList, .sync]) (a : g = .delegAll → full = true) : Meets (nodeO P (hQuad P two false d m R).ended full) mde g := LedgerRules.Solo.meets fun lt _ _ _ _ t r =>
  let ⟨law, dl, dp, pl⟩ := Nd.duties_end h t
  terms_O (Hs := (hQuad P two false d m R).ended) h.ok h.live hC (fun lt p => have k := Key.open_hGap lt p (by rw [h.live.vt]; rfl) two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) t law dl dp pl
    (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r (by revert hg; cases g <;> decide) (fun e => absurd (by rw [e]; decide) hg) a
/-- hQuad, orders with a least and a greatest word: with sync -/
theorem built_O [Flo P (hQuad P two false d m R)] (h : P.QuadOk two false d m R) (hC : 2 ≤ P.C ∧ 2 ≤ P.lgE) {lt a b ms w} (t : StrictTotal lt) (e : Ends (symOps lt))
    (r : run (symEnv a b lt) (World.start (nodeO P (hQuad P two false d m R) full Term (symOps lt))) ms = some w) (g)
    (hg : g ∉ [.agg, .syncList]) (u : g = .delegAll → full = true) : win mde (symEnv a b lt) w g = false :=
  have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start; have ho := ord_of t
  terms_O (Hs := hQuad P two false d m R) h.ok h.live hC (fun lt p => have k := Key.open_hGap lt p (by rw [h.live.vt]; rfl) two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩) t
    (hQuad_law _ h.ok hl d m R ho (numInj_sym lt) (split_plain _ _) hm hw) (fun _ => hQuad_declA h.ok hl ho _ _ hm hw e hr fun _ _ _ => ⟨nofun, nofun⟩)
    (hQuad_prune h.ok hl ho _ _ hm hw h.wid.1) (hQuad_pub ..) (fun _ _ => ⟨_, _, .inl rfl, rfl⟩) r hg (fun _ => hQuad_sync h.ok ho hl (split_plain _ _) h.wid.2) u
theorem laws_O (lt) : Wire (nodeO P (hGap P two R) full W o) ∧ (∀ cv, Wire (nodeO P (hQuad P two cv d m R) full W o)) ∧ PostLaw (nodeO P Hs full Term (symOps lt)) ∧
    Params (nodeO P Hs full W o) = Params (core o P Hs fun _ => 0) :=
  ⟨X.wireO (design_wire o P two R), fun _ => X.wireO designQuad_wire, fun _ _ _ => post_W (nc_sym lt _), rfl⟩
end LedgerRules.ChainCircuits.Variants.EitherOrderNode
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.node_O
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.node_OQuad
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.built_O
#print axioms LedgerRules.ChainCircuits.Variants.EitherOrderNode.any_O
