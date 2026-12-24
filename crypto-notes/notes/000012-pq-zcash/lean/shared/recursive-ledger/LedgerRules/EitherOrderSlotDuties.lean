import LedgerRules.EitherOrderSync
import LedgerRules.WireAllGames
/-! The node under profile E, any slot with its duties: all liveness and state games but agg; delegAll with the full job. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ProfileNodeGames
open Safe List
open Safe.X (Ext coreX extE cl_ek cl_cw cl_t1 cl_pool mem_steps stepsE ride_cl fstE ite')
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {cap : Option Nat} {nr : Nat} {full ride : Bool} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (cQ o P em Hs low cap nr full ride)}
variable (E w) in
def profC (G : Ghost (cQ o P em Hs low cap nr full ride)) (S : SC o P Hs) : Game → List (Safe.Call W)
  | .sync | .syncList => syncC E w S
  | .prune | .canon | .deleg | .order => []
  | g => allC E w G (lvE.prof cap) S g
theorem live_prof [Flo P Hs] (law : Law o P Hs) (d : Duties law (nfIn N D)) (pv : P.LiveV) (hC : (2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) ∧ 2 ≤ P.lgE) (ek : EnvOk o E) {Q} (kn : Knows o E Q) (ix : IdxInj o E)
    (c : Cx o P D) {ms} (r : run E (World.start (cQ o P em Hs low cap nr full ride)) ms = some w) {g} (hg : g ∈ fifteen)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w (lvE.prof cap)) (k : profC E w (ghost E ms) N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  have vp : VirtPub o P := virtPub_nat pv.vt
  have cl := run_wf kn d.pub vp c.ok law.toSound r
  rcases mem_append.1 hg with h | h
  · refine live_like (lvE.prof cap) law d.decl pv.n pv.win ek ix c r h tmp ?_
    simp only [eleven, lively, mem_append, mem_cons, not_mem_nil, or_false, or_assoc] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact run_prune (lvE.prof cap) c.ok hC.1 law d.prune d.pub vp kn r
  · exact no_canon ek i
  · exact no_deleg kn d.pub vp c.ok law.toSound i cl
  · exact no_sync (lvE.prof cap) kn d.pub d.sync ek law d.decl vp ⟨pv.dI, hC.2⟩ pv.n pv.win c i cl k
theorem jobC {Q} (c : Closed o Q) {y : Ce W} {a} (h : DQ Q (.list [dWE (y.wit o), dPr y.as, .ws [a, y.x.m]])) : DQ Q (dCw (y.cw o)) ∧ ∀ z ∈ y.tab o, DQ Q (dWE z.2) := by
  simp only [Ce.wit, dWE, dPr, dq_list, dq_tup, dq_dl, dq_ws, forall_mem_cons] at h
  have u := Key.cl_fs.1 h.1.1
  exact cwQ c (Key.cl_fs.2 ⟨u.1, h.2.2.1.2.1, u.2.2⟩) h.1.2.1 (forall_mem_cons.2 ⟨⟨h.1.2.2.1.1.1, h.1.2.2.1.1.2.1⟩, fun v m => ⟨(h.2.1 v m).1, (h.2.1 v m).2.1⟩⟩)
/-- with L's witnesses and the extra rows' secrets in the job a prover makes the whole version -/
theorem no_delegAll {w : World (cQ o P em Hs low cap nr true ride)} {Gh Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok)
    (law : Sound o P Hs) (ek : EnvOk o E) (i : Inv E w Gh) (cl : Clean Q w) (tmp : Tmp E w (lvE.prof cap)) : win mde E w .delegAll = false := win_false fun _ n hn => by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  refine fun tx => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_, extraQ (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e2, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨u, m2, q⟩ := mem_flatMap.1 ms
      obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built (lvE.prof cap) hP i h
      obtain ⟨_, _, _, po⟩ := i.plan r x h
      obtain ⟨_, Dp, pr, _⟩ := po.press _ (plan_txid (lvE.prof cap) i h tx.2)
      obtain ⟨ss, dv, sg⟩ := pressed (lvE.prof cap) hP ek B pr.party
      cases dv.symm.trans pr.sign
      have nh : ∀ {v m}, (∀ a ∈ E.accts, vkOf (cQ o P em Hs low cap nr true ride) E a ≠ v) → sigOk E w (x.sigs ++ []) (v, m) = true := fun g =>
        Bool.or_eq_true_iff.2 (.inr (by
          simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]; exact fun a m _ => g a m))
      have ok := cells_ok hP B.ok (ok := sigOk E w (x.sigs ++ [])) ((Decidable.em (x.req.ins = [])).elim
        (fun q => nh fun a m => (tmp r x h a m).1 q) fun q => Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (mem_append_left _ (sg q)))))
        (fun v m _ => nh fun a q e => (tmp r x h a q).2 (e ▸ m)) u m2
      have g := fun K s => jobC (k.cl K) (dq_dl.1 (k.dq (K := K) (extraQ (full := true) k.good vp gp) s) u m2)
      obtain ⟨z, q', rfl⟩ | rfl := mem_steps q <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · exact .inr ⟨can_gen fun K hK => (g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))).2 z q', (Option.any_eq_true _ _).2 (tab_ok ok z q')⟩
      · exact .inr (can_gen fun K hK => cl_t1.2 (g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))).1)
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [liftE, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
end LedgerRules.ChainCircuits.Variants.ProfileNodeGames
#print axioms LedgerRules.ChainCircuits.Variants.ProfileNodeGames.live_prof
