import LedgerRules.WirePrune
import LedgerRules.WireCanon
import LedgerRules.ProfileGamesLemmas
import LedgerRules.ServiceAsks
/-! The node with a service. The tower profile and the merging profile on the core in wire order: closed sets; games deleg, canon, prune. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ServiceNodeGames
open Safe List
open Safe.X (Ext coreX extL)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {cap : Option Nat} {Q : W → Prop} {E : Env W} {mde : Mode}
open PoolPackProfiles (mem_ite_or ite_ind duty_prof Up up_sortOn)
variable (o P em Hs low cap) in
abbrev cQ : Core W := coreX ((extL o P em Hs low (arch o P Hs)).prof cap)
variable {w : World (cQ o P em Hs low cap)} {Gh G : Ghost (cQ o P em Hs low cap)}
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cQ o P em Hs low cap)) ms = some w) : Clean Q w :=
  run_clean (duty_prof (c := coreL o P em Hs low _) (Safe.X.dutyL (fun p a n t m j g h => pl.nf k.good _ (by
      obtain ⟨k1, k2, k3, _⟩ := k.keys p a.2
      have z := k.good.mkOf (P := P) k3 (k.good.h2 (t := DomainTagNumber.ow) k1 k2) (dq_note.1 g).2.2 (dq_note.1 g).2.1
      rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [z, k.good.h2 z (k.good.num _), k.atom.2.1 _ _])) (Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law))) fun _ h => forall_mem_map.2 fun y m =>
    k.good.m (dq_body.1 (dq_pack.1 (packS_K h) y m).1).1) r fun p _ => k.atom.1 p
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
  refine fun _ => ⟨can_dq.2 (jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s ms <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ q)
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
    · exact .inl ⟨trivial, can_dq.2 (((wits_mem hw v mv).2.2.2 (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ q))).1 nofun)⟩
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
theorem hon_up (t : StrictTotal o.lt) (i : Inv E w Gh) {k} (h : Hon E w k) (m : some k ∈ w.packs) : (dPackS o P k.pack.1).sorted o.lt = true ∧
    (Doc.list (k.pack.2.map Piece.doc)).rising o.lt = true ∧ ∀ y ∈ k.pack.2, Up o.lt .w y.live ∧ Up o.lt .w y.dead := by
  induction h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
    obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1]
    exact ⟨ek ▸ Variants.so_pack rfl, rfl, forall_mem_singleton.2 ⟨up_sortOn t _ _, .nil⟩⟩
  | agg mk _ _ e _ _ ih =>
    obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e1
    rw [← (Prod.mk.inj q).1]
    refine ⟨Variants.so_pack (rising_sortOn t _ _), ite_ind (p := fun l : List (Piece W) => (Doc.list (l.map Piece.doc)).rising o.lt = true ∧
      ∀ y ∈ l, Up o.lt .w y.live ∧ Up o.lt .w y.dead) ⟨rfl, forall_mem_singleton.2 ⟨up_sortOn t _ _, .nil⟩⟩ ⟨rising_sortOn t _ _, fun u m => ?_⟩⟩
    obtain ⟨u, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
    obtain ⟨k, g0, m⟩ := mem_flatMap.1 (mem_filter.1 m1).1
    obtain ⟨k, g, rfl⟩ := mem_map.1 ((mem_ite_or g0).elim (·) mem_of_mem_take)
    exact ⟨((ih k g (mk k g)).2.2 u m).1.filter _, up_sortOn t _ _⟩
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) :
    ((cQ o P em Hs low cap).docPack k.pack).sorted E.lt = true ∧ (dPackS o P k.pack.1).sorted E.lt = true := by
  obtain ⟨a, b, c⟩ := hon_up ev.ord i ((i.pack k m).hon h) m
  rw [ev.lt]
  exact ⟨Bool.and_eq_true_iff.2 ⟨a, Bool.and_eq_true_iff.2 ⟨b, so_dl.2 fun y u => so_list.2 (by
    simp only [forall_mem_cons]; exact ⟨rfl, rfl, rfl, (c y u).1.so, (c y u).2.so, nofun⟩)⟩⟩, a⟩
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cQ o P em Hs low cap).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cQ o P em Hs low cap).docSReq ((cQ o P em Hs low cap).sreq r.plan r.p)).sorted E.lt = true := so_req
    have c : (Doc.list ((madeAll _ r.plan 0).map (cQ o P em Hs low cap).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cQ o P em Hs low cap).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cQ o P em Hs low cap).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      so_dl.2 fun s _ => by split; exact so_job; rfl
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cQ o P em Hs low cap).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cQ o P em Hs low cap).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨this.1, ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_singleton.2 (ev.lt ▸ this.2))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cQ o P em Hs low cap).docAsk k).sorted E.lt = true := fun _ => ev.lt ▸ so_ask ev.ord
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_map.2 (forall_mem_map.2 fun k mk => ev.lt ▸ ?_))
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact (hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)).2
    · exact Bool.false_ne_true
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee u, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = ([(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)], [⟨0, n, u, [x.plan.q.hd.m o P], []⟩]) := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 p1
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  refine ⟨tx, _, _, an, ws, fee, E.coin t 63, a1, a2, (congrArg Prod.fst q).symm.trans ?_⟩
  dsimp only; rw [a3]; exact congrArg (fun l => (_, [(⟨_, _, _, l, _⟩ : Piece W)])) (mergeSort_singleton _)
theorem plan_slim (L : Lv ((extL o P em Hs low (arch o P Hs)).prof cap)) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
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
    obtain ⟨y, s, q⟩ := Option.map_eq_some_iff.1 pr.sign
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp
theorem size_leaf {k : Pack W} {j u m} (l : j < 2 ^ 64) :
    ((cQ o P em Hs low cap).docPack (k, [⟨0, j, u, [m], []⟩])).size = max 1 (dPackS o P k).size + 5 := by
  show max 1 (dPackS o P k).size + (max 1 (Piece.doc ⟨0, j, u, [m], []⟩).size + 0) = _
  rw [Piece.doc]; sz; rw [size_nat l]; rfl
theorem packP_le (hP : P.Ok) {ks nk x q ck} {p : Plan W} {all f rg} (b : Built o P box ks nk x q ck p all f rg) {an find hist sig ws e fee n a}
    (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    max 1 (dPackS o P [(p.body o P Hs e fee ws, n, a)]).size + 5 ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have := (cells_le hP.C.1 all.length).1; have := b.size.1
  show max 1 (max 1 (max 1 1 + (dEnt _).size) + 0) + 5 ≤ _
  rw [dEnt]; sz; rw [size_nat l]; omega
theorem mk_one (ch) (k : (cQ o P em Hs low cap).Pack) : (cQ o P em Hs low cap).mkBlk ch [k] = [k.1] := mergeSort_singleton _
theorem mk_nil (ch) : (cQ o P em Hs low cap).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (L : Lv ((extL o P em Hs low (arch o P Hs)).prof cap)) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ (dPackS o P k.pack.1).words, ∀ K, x ∈ K → E.knows K x = true) :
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
    exact absurd (Nat.le_trans (size_store law d c) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · exact Nat.not_le.2 h (b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) y my)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, _, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    have l := arch_n hP law.toSound ha
    have lj : j < 2 ^ 64 := ((archOk hP law.toSound ch).spec.anc.opn j an ha).1 ▸ l
    rw [q] at h; exact Nat.not_le.2 h (Nat.le_trans (Nat.le_of_eq (size_leaf lj)) (packP_le hP b hw l))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack.1).size + 0 > 64 + 2 * (max 1 (dPackS o P k.pack.1).size + _) := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack.1).words := by simpa using (show y ∈ (dPackS o P k.pack.1).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y my _ (mem_append_right _ (mem_append_left _ my))
theorem run_prune (L : Lv ((extL o P em Hs low (arch o P Hs)).prof cap)) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cQ o P em Hs low cap)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x (mem_append_left _ mx))
end LedgerRules.ChainCircuits.Variants.ServiceNodeGames
