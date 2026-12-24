import LedgerRules.WireAllGames
import LedgerRules.ServiceAsks
/-! The recursive view with a service (the node without parts): deleg, prune, canon. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.ServiceViewGames
open Safe List
open Safe.X (Ext coreX extL)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode}
variable (o P em Hs low) in
abbrev cV : Core W := coreX (extL o P em Hs low (arch o P Hs))
variable {w : World (cV o P em Hs low)} {Gh G : Ghost (cV o P em Hs low)}
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cV o P em Hs low)) ms = some w) : Clean Q w :=
  run_clean (c := coreL o P em Hs low _) (Safe.X.dutyL (fun p a n t m j g h => pl.nf k.good _ (by
      obtain ⟨k1, k2, k3, _⟩ := k.keys p a.2
      have z := k.good.mkOf (P := P) k3 (k.good.h2 (t := DomainTagNumber.ow) k1 k2) (dq_note.1 g).2.2 (dq_note.1 g).2.1
      rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [z, k.good.h2 z (k.good.num _), k.atom.2.1 _ _])) (Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law))) r fun p _ => k.atom.1 p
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
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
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
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = [(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨y, pr, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans a3⟩
theorem plan_slim (L : Lv (extL o P em Hs low (arch o P Hs))) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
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
theorem mk_one (ch) (k : Pack W) : (cV o P em Hs low).mkBlk ch [k] = [k] := mergeSort_singleton _
theorem mk_nil (ch) : (cV o P em Hs low).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (L : Lv (extL o P em Hs low (arch o P Hs))) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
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
    exact absurd (Nat.le_trans (size_store law d c) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · exact Nat.not_le.2 h (b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) y my)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rw [q] at h; exact Nat.not_le.2 h (packS_le hP b hw (arch_n hP law.toSound ha))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack).size + 0 > 64 + 2 * (dPackS o P k.pack).size := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack).words := by simpa using (show y ∈ (dPackS o P k.pack).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y my _ (mem_append_right _ my)
theorem run_prune (L : Lv (extL o P em Hs low (arch o P Hs))) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cV o P em Hs low)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) : (dPackS o P k.pack).sorted E.lt = true := by
  cases (i.pack k m).hon h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack k m).made _ a
    obtain ⟨y, e, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
    rw [← (Prod.mk.inj q).1, ek]; exact so_pack rfl
  | agg _ _ _ e =>
    obtain ⟨y, _, q⟩ := Option.map_eq_some_iff.1 e
    rw [← (Prod.mk.inj q).1, ev.lt]; exact so_pack (rising_sortOn ev.ord _ _)
theorem no_canon (ev : EnvOk o E) (i : Inv E w Gh) : win mde E w .canon = false := win_false fun t n hn => by
  simp only [winAt, Bool.or_eq_false_iff, any_eq_false]
  refine ⟨⟨⟨⟨fun ⟨r, _⟩ _ => ?_, fun a _ => ?_⟩, fun ⟨k, v⟩ m => ?_⟩, fun q _ => ?_⟩, fun e m => ?_⟩
  · have a : ((cV o P em Hs low).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cV o P em Hs low).docSReq ((cV o P em Hs low).sreq r.plan r.p)).sorted E.lt = true := so_req
    have c : (Doc.list ((madeAll _ r.plan 0).map (cV o P em Hs low).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cV o P em Hs low).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cV o P em Hs low).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      so_dl.2 fun s _ => by split; exact so_job; rfl
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cV o P em Hs low).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cV o P em Hs low).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨this, ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cV o P em Hs low).docAsk k).sorted E.lt = true := fun _ => ev.lt ▸ so_ask ev.ord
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
end LedgerRules.ChainCircuits.Variants.ServiceViewGames
