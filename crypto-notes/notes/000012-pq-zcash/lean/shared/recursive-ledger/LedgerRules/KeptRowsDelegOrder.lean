import LedgerRules.WirePrune
import LedgerRules.WireCanon
import LedgerRules.ProfileGamesLemmas
import LedgerRules.KeptRowsCore
import LedgerRules.ServiceAsks
import LedgerRules.EitherOrderDelegation
/-! The kept-rows design: closed sets; games deleg, order, canon, prune. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.SlotDutyGames
open Safe List
open Safe.X (Ext coreX extBE cl_ek cl_cw cl_t1 cl_pool cl_at mem_own un_at ite')
open ProfileNodeGames (sQ poolQ cwQ chainsQ extraQ dutyE packP_le)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {nr : Nat} {full : Bool} {Q : W → Prop} {E : Env W} {mde : Mode}
open PoolPackProfiles (mem_ite_or ite_ind duty_prof Up up_sortOn)
variable (o P em Hs nr low full) in
abbrev cB : Core W := coreX (extBE o P em Hs nr low (arch o P Hs) full)
variable {w : World (cB o P em Hs low nr full)} {Gh G : Ghost (cB o P em Hs low nr full)}
theorem chK {n : Node (cB o P em Hs low nr full)} (g : ∀ b ∈ n.chain, DQ Q ((cB o P em Hs low nr full).docBlk b)) : ∀ b ∈ ch n, DQ Q (dl dPack b) :=
  forall_mem_map.2 fun b m => blkS_K (Hs := Hs) (low := low) (dq_cons.1 (g b m)).1
theorem alQ (c : Closed o Q) {p : Plan W} (a : DQ Q (dPlan p)) : Q (coE o p.tmp (p.q.hd.spub o P p.q.lo) 1 0) :=
  c.h2 (dq_plan.1 a).2.2.1.2 (c.H _ _ (by simp [AllQ, (sQ c (c.sfact (P := P) (dq_plan.1 a).2.1.req.1 p.q.lo)).1, c.num]))
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cB o P em Hs low nr full)) ms = some w) : Clean Q w :=
  run_clean (c := coreBE o P em Hs nr low _ full) (Safe.X.dutyBE (fun p a n t m j g h => pl.nf k.good _ (by
      obtain ⟨k1, k2, k3, _⟩ := k.keys p a.2
      have z := k.good.mkOf (P := P) k3 (k.good.h2 (t := DomainTagNumber.ow) k1 k2) (dq_note.1 g).2.2 (dq_note.1 g).2.1
      rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [z, k.good.h2 z (k.good.num _), k.atom.2.1 _ _])) (Safe.X.dutyEK (dutyE k pl vp hP law) fun _ => alQ k.good)) r fun p _ => k.atom.1 p
theorem run_owns {c : Core W} {w : World c} {ss} : ∀ (st : Steps c) tab, (∀ s ∈ st, ∃ f x g, s = .own f x ∧ c.R f x = some g ∧ g.all (sigOk E w ss) = true) →
    (runSteps E w none ss tab st).isSome = true
  | [], _, _ => rfl
  | _ :: r, _, h => by
    obtain ⟨f, x, g, rfl, a, b⟩ := h _ (.head _)
    simp only [runSteps, Option.all_none, guard, a, b, if_true, bind, pure, Option.bind_some]
    exact run_owns r _ fun s m => h s (.tail _ m)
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
  refine fun _ => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_, extraQ (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨u, m2, z, q', rfl⟩ := mem_own ms
      have := fun K s => (chainsQ (P := P) (k.cl K) vp (k.dq gp s) u m2).1
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · exact .inl ⟨trivial, can_gen fun K hK => (this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)).2 z q'⟩
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [liftK, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) (chK (n := n) fun b m => k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := ch n) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
omit pl law in
/-- nothing but the device's row waits for the press -/
theorem not_late (tmp : Tmp E w lvBE) (n) : late E w n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, not_and, Bool.not_eq_true]
  refine fun _ => (Option.any_eq_false _ _).2 fun z e0 => Bool.and_eq_false_iff.2 (.inr (Option.isNone_eq_false_iff.2 (run_owns _ _ fun s ms => ?_)))
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
  obtain ⟨ms, fl⟩ := mem_filter.1 ms
  rcases mem_append.1 ms with ms | ms
  · obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    exact ⟨_, _, [], rfl, R_vnil r, rfl⟩
  obtain ⟨u, m2, z, q, rfl⟩ := mem_own ms
  obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built lvBE hP i h
  obtain g | rfl := tab_cases (Hs := Hs) (cells_ok (ok := fun _ => true) hP B.ok rfl (fun _ _ _ => rfl) u m2) z q
  · exact ⟨_, _, [], rfl, (congrArg (RE o P Hs nr · _) (un_at ..)).trans g, rfl⟩
  have rr : (cB o P em Hs low nr full).R (.row (cv0 o (noM o u.x)) (stpE o (cv0 o (noM o u.x)) u.y) (sOf o u.x)) (.row u.y.1 u.y.2) = some [(u.y.2, sOf o u.x)] := if_pos rfl
  obtain ⟨y, my, rfl⟩ := mem_map.1 m2
  rcases (Bool.eq_false_or_eq_true y.2.1.hd).symm with g | g
  · refine ⟨_, _, _, rfl, rr, (Bool.and_true _).trans (Bool.or_eq_true_iff.2 (.inr ?_))⟩
    simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and, g]
    exact fun a m _ e => (tmp r x h a m).2 (mem_map.2 ⟨y, mem_filter.2 ⟨my, by simp [g]⟩, e.symm⟩)
  refine absurd (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, (Option.any_eq_true _ _).2 ⟨_, rr, rfl⟩⟩, can_gen fun K hK => ?_⟩) (Bool.eq_false_iff.1 ((Bool.not_eq_true' _).mp fl))
  obtain ⟨⟨_, j⟩, _, rfl⟩ := mem_map.1 my; cases (beq_iff_eq.1 g : j = 0)
  have c := k.cl K
  have q := dq_cons.1 (k.dq (K := K) (Safe.X.cl_auxK (em := em) (e := nr) (low := low) (ar := arch o P Hs) (full := full) gp (alQ k.good gp) x.p) fun _ q => hK ▸ q)
  have s := sQ c (c.sfact (P := P) (DQ.req q.1).1 x.plan.q.lo)
  have au := dq_ws.1 q.2 _ (.head _); have al := dq_ws.1 q.2 _ (.tail _ (.head _))
  exact dq_cons.2 ⟨cl_t1.2 (dq_ws.2 (forall_mem_cons.2 ⟨s.1, forall_mem_cons.2 ⟨c.h3 s.1 al au, forall_mem_singleton.2 s.2.1⟩⟩)),
    cl_t1.2 (dq_ws.2 (forall_mem_cons.2 ⟨al, forall_mem_singleton.2 au⟩))⟩
theorem no_order (tmp : Tmp E w lvBE) : win mde E w .order = false := win_false fun _ n hn =>
  Bool.or_eq_false_iff.2 ⟨delegable k pl vp hP law i cl hn true, not_late k vp hP i cl tmp n⟩
end
theorem so_blkK (t : StrictTotal o.lt) {l} {ks : List (cB o P em Hs low nr full).Pack} (h : ∀ k ∈ ks, (dPackS o P k.1).sorted o.lt = true) :
    ((cB o P em Hs low nr full).docBlk ((cB o P em Hs low nr full).mkBlk l ks)).sorted o.lt = true :=
  Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨(congrArg (fun l => (Doc.list l).rising o.lt) (map_map ..)).trans (rising_sortOn t _ _),
    so_dl.2 (forall_mem_map.2 fun k m => h k (mem_sortOn.1 m))⟩, so_dl.2 fun _ _ => so_ws⟩
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) : (dPackS o P k.pack.1).sorted E.lt = true := by
  cases (i.pack k m).hon h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack k m).made _ a
    obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1]; exact ek ▸ Variants.so_pack rfl
  | agg _ _ _ e =>
    obtain ⟨_, e, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj q).1, ev.lt]; exact Variants.so_pack (rising_sortOn ev.ord _ _)
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cB o P em Hs low nr full).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cB o P em Hs low nr full).docSReq ((cB o P em Hs low nr full).sreq r.plan r.p)).sorted E.lt = true := Bool.and_eq_true_iff.2 ⟨so_req, so_ws⟩
    have c : (Doc.list ((madeAll _ r.plan 0).map (cB o P em Hs low nr full).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cB o P em Hs low nr full).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cB o P em Hs low nr full).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      Bool.and_eq_true_iff.2 ⟨so_dl.2 fun s _ => by split; exact so_job; rfl,
        by cases full; rfl; exact so_dl.2 fun _ _ => by simp [Ce.wit, dWE, dPr, dL, dFact, dn, db, Doc.tup, Doc.sorted]⟩
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cB o P em Hs low nr full).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cB o P em Hs low nr full).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨Bool.and_eq_true_iff.2 ⟨this, so_dl.2 fun _ _ => Bool.and_eq_true_iff.2 ⟨rfl, so_ws⟩⟩, ev.lt ▸ so_blkK ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cB o P em Hs low nr full).docAsk k).sorted E.lt = true := fun _ => ev.lt ▸ so_ask ev.ord
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blkK ev.ord (forall_mem_map.2 fun k mk => ev.lt ▸ ?_)
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact (hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv))
    · exact Bool.false_ne_true
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = ([(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)], (x.plan.chains o P nr).map (·.cw o)) := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 p1
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  refine ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans (Prod.ext a3 rfl)⟩
theorem plan_slim (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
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
    obtain ⟨_, s1, q⟩ := Option.map_eq_some_iff.1 pr.sign
    obtain ⟨y, s, rfl⟩ := Option.map_eq_some_iff.1 s1
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp
theorem mk_one (ch) (k : (cB o P em Hs low nr full).Pack) : (cB o P em Hs low nr full).mkBlk ch [k] = ([k.1], k.2.map (·.2) ++ []) := mkEK (em := em) (Hs := Hs) (e := nr) (low := low) (full := full) (ch := ch) k
theorem mk_nil (ch) : (cB o P em Hs low nr full).mkBlk ch [] = ([], []) := mkEK0 (em := em) (Hs := Hs) (e := nr) (low := low) (full := full) (ch := ch)
theorem no_prune (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (hP : P.Ok) (hC : 2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ ((cB o P em Hs low nr full).docPack k.pack).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs (ch n) n.st := node_chain L i hn
  rw [Bool.eq_false_iff]
  simp only [winAt, mk_nil, ne_eq, Bool.or_eq_true, any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rintro (((((h | h) | h) | h) | ⟨⟨_, ix⟩, ⟨x, r⟩, m, h⟩) | ⟨⟨k, v⟩, m, (⟨x, e, _, h⟩ | h) | h⟩)
  · have := Nat.le_mul_of_pos_right (4 * P.dH + 16) (show 0 < 1 + n.chain.length.log2 by omega)
    have s := size_state hP law d c
    rw [show (ch n).length = n.chain.length from length_map _, show ∀ k, (ch n).take k = (n.chain.take k).map (·.1) from fun _ => map_take.symm, wt, map_map] at s
    exact absurd (Nat.le_trans s (Nat.add_le_add_right this _)) (Nat.not_le.2 h.2)
  · exact absurd (show 1 > 64 from h) (by decide)
  · cases h
  · have g := Nat.le_trans (wt_ge (o := o) (P := P) (ch n)).2.2 (Nat.le_trans (Nat.le_of_eq (congrArg List.sum (map_map ..))) (sum_mono
      (g := fun b => 1 + ((cB o P em Hs low nr full).docBlk b).size) (fun b => Nat.add_le_add_left (Nat.le_trans (size_blkS (o := o) (P := P) (Hs := Hs) (low := low) b.1)
        (Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_add_right _ _))) 1) n.chain))
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (length_map ..)) (size_store law d c)) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · have s := b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) _ (.head _)
      rcases my with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · exact Nat.not_le.2 h s
      · refine Nat.not_le.2 h (Nat.le_trans ?_ s)
        exact (by omega : ∀ a b c : Nat, a + 2 ≤ b + (a + (max 1 2 + c))) (max 1 (dSReq x.plan.q).size) _ _
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    have l := arch_n hP law.toSound ha
    rw [q] at h; exact Nat.not_le.2 h (Nat.le_trans (Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_add_right _ 5)) (packP_le (nr := nr) hP hC b hw l))
  · erw [mk_one] at h
    have h : max 1 (max 1 (dPackS o P k.pack.1).size + 0) + (dl (fun y : W × List W => Doc.ws (y.1 :: y.2)) (k.pack.2.map (·.2) ++ [])).size > 64 + 2 * (max 1 (dPackS o P k.pack.1).size + (dl dCw k.pack.2).size) := h
    have : (dl (fun y : W × List W => Doc.ws (y.1 :: y.2)) (k.pack.2.map (·.2) ++ [])).size ≤ (dl dCw k.pack.2).size := by
     rw [size_dl, size_dl, append_nil, map_map]
     exact sum_mono (f := (fun y : W × List W => max 1 (Doc.ws (y.1 :: y.2)).size) ∘ (·.2)) (g := fun z => max 1 (dCw z).size)
      (fun z => by simp only [dCw, Doc.size, Function.comp]; omega) k.pack.2
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (can_gen fun K hK => ?_)
    have := dq_cons.1 (show DQ (E.knows K · = true) ((cB o P em Hs low nr full).docPack k.pack) from fun y my =>
      kn k (pack?_mem (mem_packL.1 m)) y my _ (hK ▸ mem_append_right _ my))
    exact dq_cons.2 ⟨dq_bag.2 (forall_mem_singleton.2 this.1), dq_dl.2 (forall_mem_append.2 ⟨forall_mem_map.2 fun y q => (dq_cons.1 (dq_dl.1 this.2 y q)).2, nofun⟩)⟩
theorem run_prune (L : Lv (extBE o P em Hs nr low (arch o P Hs) full)) (hP : P.Ok) (hC : 2 ≤ P.C ∧ nr ≤ 3 ∧ 1 ≤ P.dH) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cB o P em Hs low nr full)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP hC law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
end LedgerRules.ChainCircuits.Variants.SlotDutyGames
