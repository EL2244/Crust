import LedgerRules.EitherOrderDuties
/-! The either-order node: deleg, prune (C >= 2), canon, delegAll with the full job. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.EitherOrderNode
open Safe List
open Safe.X (coreX extO)
open WideSignerGames (dq_k dq_l itemQ linksQ extraQ dutyW packW_le)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode} {full : Bool}
variable (o P Hs low full) in
abbrev cO : Core W := coreX (extO o P Hs low (arch o P Hs) full)
variable {w : World (cO o P Hs low full)} {G Gh : Ghost (cO o P Hs low full)}
theorem chK {n : Node (cO o P Hs low full)} (g : ∀ b ∈ n.chain, DQ Q ((cO o P Hs low full).docBlk b)) : ∀ b ∈ ch n, DQ Q (dl dPack b) :=
  forall_mem_map.2 fun b m => blkS_K (Hs := Hs) (low := low) (dq_cons.1 (g b m)).1
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cO o P Hs low full)) ms = some w) : Clean Q w := run_clean (Safe.X.dutyO (dutyW k pl vp hP law) fun _ a c m => k.good.h2 (dq_plan.1 a).2.2.1.2 (dq_cell.1 ((dq_plan.1 a).2.1.req.2 c m)).2.2.1.1) r fun p _ => k.atom.1 p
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
  have lq := fun {K} s => linksQ (P := P) (k.cl K) vp (k.dq gp s)
  refine fun _ => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_,
    extraQ (lq fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e9, rfl⟩ := Option.map_eq_some_iff.1 e0
    replace ms := (mem_filter.1 ms).1
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e9
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨_, m1, q⟩ := mem_flatMap.1 ms
      obtain ⟨u, m2, rfl⟩ := mem_map.1 m1
      have := fun K s => lq (K := K) s u m2
      rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · exact .inl ⟨trivial, can_gen fun K hK => let g := this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)
          dq_tup.2 (by simp [g.2.1, g.2.2.1])⟩
      · exact .inl ⟨trivial, can_gen fun K hK => let g := this K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ q)
          dq_tup.2 (by simp [g.2.2.1, g.2.2.2.1])⟩
      · exact .inl rfl
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [stepW, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) (chK (n := n) fun b m => k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := ch n) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = ([(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)], (x.plan.links o P).map fun y => (y.1, vkL o y)) := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨_, p9, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨_, p1, rfl⟩ := Option.map_eq_some_iff.1 p9
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 p1
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans (Prod.ext a3 (map_map ..))⟩
theorem plan_slim (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv (low := low) (dk := ()) pt
  have ix := fun y m => ix _ (funded_pk (lvO full) hP i fu y m).1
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
theorem mk_one (ch) (k : (cO o P Hs low full).Pack) : (cO o P Hs low full).mkBlk ch [k] = ([k.1], k.2.map (·.2) ++ []) := mkKw (Hs := Hs) (full := full) (low := low) (ch := ch) k
theorem mk_nil (ch) : (cO o P Hs low full).mkBlk ch [] = ([], []) := mkKw0 (Hs := Hs) (full := full) (low := low) (ch := ch)
theorem no_prune (hP : P.Ok) (hC : 2 ≤ P.C) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ ((cO o P Hs low full).docPack k.pack).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs (ch n) n.st := node_chain (lvO full) i hn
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
      (g := fun b => 1 + ((cO o P Hs low full).docBlk b).size) (fun b => Nat.add_le_add_left (Nat.le_trans (size_blkS (o := o) (P := P) (Hs := Hs) (low := low) b.1)
        (Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_add_right _ _))) 1) n.chain))
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (length_map ..)) (size_store law d c)) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built (lvO full) hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · have s := b.plan_le hP (plan_slim hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) _ (.head _)
      rcases my with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · exact Nat.not_le.2 h s
      · refine Nat.not_le.2 h (Nat.le_trans ?_ s)
        show max 1 (dSReq x.plan.q).size + (Doc.ws (_ :: List.map _ _)).size ≤ max 1 _ + (max 1 (dSReq x.plan.q).size + (max 1 2 + _))
        rw [size_ws, length_cons, length_map, length_take]; omega
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built (lvO full) hP i e
    rw [q] at h; exact Nat.not_le.2 h (packW_le (low := low) (full := full) (ride := true) hP hC b hw (arch_n hP law.toSound ha))
  · erw [mk_one] at h
    have h : max 1 (max 1 (dPackS o P k.pack.1).size + 0) + (Doc.ws (k.pack.2.map (·.2) ++ [])).size > 64 + 2 * (max 1 (dPackS o P k.pack.1).size + (dl (fun y => dFW (.l y.1 y.2)) k.pack.2).size) := h
    rw [size_ws, size_dl, append_nil, length_map] at h
    have := len_le_sum k.pack.2 (fun y => max 1 (dFW (.l y.1 y.2)).size) fun _ => Nat.le_max_left ..
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (can_gen fun K hK => ?_)
    have := dq_cons.1 (show DQ (E.knows K · = true) ((cO o P Hs low full).docPack k.pack) from fun y my =>
      kn k (pack?_mem (mem_packL.1 m)) y my _ (hK ▸ mem_append_right _ my))
    exact dq_cons.2 ⟨dq_bag.2 (forall_mem_singleton.2 this.1), dq_ws.2 (forall_mem_append.2 ⟨forall_mem_map.2 fun y q => (dq_l.1.1 (dq_dl.1 this.2 y q)).2, nofun⟩)⟩
theorem run_prune (hP : P.Ok) (hC : 2 ≤ P.C) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cO o P Hs low full)) ms = some w) : win mde E w .prune = false :=
  no_prune hP hC law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
theorem so_blkO (t : StrictTotal o.lt) {l} {ks : List (cO o P Hs low full).Pack} (h : ∀ k ∈ ks, (dPackS o P k.1).sorted o.lt = true) :
    ((cO o P Hs low full).docBlk ((cO o P Hs low full).mkBlk l ks)).sorted o.lt = true :=
  Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨(congrArg (fun l => (Doc.list l).rising o.lt) (map_map ..)).trans (rising_sortOn t _ _),
    so_dl.2 (forall_mem_map.2 fun k m => h k (mem_sortOn.1 m))⟩, so_ws⟩
theorem hon_sorted (ev : EnvOk o E) (i : Inv E w Gh) {k} (m : some k ∈ w.packs) (h : k.hon = true) : (dPackS o P k.pack.1).sorted E.lt = true := by
  cases (i.pack k m).hon h with
  | plan a =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack k m).made _ a
    obtain ⟨_, e9, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e9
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
  · have a : ((cO o P Hs low full).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cO o P Hs low full).docSReq ((cO o P Hs low full).sreq r.plan r.p)).sorted E.lt = true := Bool.and_eq_true_iff.2 ⟨so_req, so_ws⟩
    have c : (Doc.list ((madeAll _ r.plan 0).map (cO o P Hs low full).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cO o P Hs low full).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cO o P Hs low full).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      Bool.and_eq_true_iff.2 ⟨so_dl.2 fun s _ => by split; exact so_job; rfl,
        by cases full; rfl; exact so_dl.2 fun _ _ => by simp [dL, dn, db, Doc.sorted]⟩
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cO o P Hs low full).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cO o P Hs low full).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨Bool.and_eq_true_iff.2 ⟨this, so_dl.2 fun _ _ => rfl⟩, ev.lt ▸ so_blkO ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cO o P Hs low full).docAsk k).sorted E.lt = true := fun _ => so_dl.2 fun _ _ => rfl
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blkO ev.ord (forall_mem_map.2 fun k mk => ev.lt ▸ ?_)
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)
    · exact Bool.false_ne_true
/-- with L's witnesses in the job a prover makes the whole version -/
theorem no_delegAll {w : World (cO o P Hs low true)} {Gh} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok)
    (law : Sound o P Hs) (ek : EnvOk o E) (i : Inv E w Gh) (cl : Clean Q w) (tmp : Tmp E w (lvO true)) :
    win mde E w .delegAll = false := win_false fun _ n hn => by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  have lq := fun {K} s => linksQ (P := P) (k.cl K) vp (k.dq gp s)
  refine fun tx => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_,
    extraQ (lq fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e9, rfl⟩ := Option.map_eq_some_iff.1 e0
    replace ms := (mem_filter.1 ms).1
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e9
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨_, m1, q⟩ := mem_flatMap.1 ms
      obtain ⟨u, m2, rfl⟩ := mem_map.1 m1
      obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built (lvO true) hP i h
      obtain ⟨_, _, _, po⟩ := i.plan r x h
      obtain ⟨_, Dp, pr, _⟩ := po.press _ (plan_txid (lvO true) i h tx.2)
      obtain ⟨ss, dv, sg⟩ := pressed (lvO true) hP ek B pr.party
      cases dv.symm.trans pr.sign
      have nh : ∀ {v m}, (∀ a ∈ E.accts, vkOf (cO o P Hs low true) E a ≠ v) → sigOk E w (x.sigs ++ []) (v, m) = true := fun g =>
        Bool.or_eq_true_iff.2 (.inr (by
          simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]; exact fun a m _ => g a m))
      obtain ⟨a, b, c⟩ := links_ok hP B.ok (ok := sigOk E w (x.sigs ++ [])) ((Decidable.em (x.req.ins = [])).elim
        (fun q => nh fun a m => (tmp r x h a m).1 q) fun q => Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (mem_append_left _ (sg q)))))
        (fun v m _ => nh fun a q e => (tmp r x h a q).2 (e ▸ m)) u m2
      have g := fun K s => dq_cons.1 (dq_dl.1 (k.dq (K := K) (extraQ (full := true) (linksQ k.good vp gp)) s) u m2)
      rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨[], if_pos ?_, rfl⟩⟩
        · have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
          exact dq_tup.2 (by simp [this.1, dq_ws.1 this.2])
        · cases d : u.2.1.hd <;> simp [a, d]; rw [b d]
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨_, if_pos (beq_self_eq_true _), (Bool.and_true _).trans c⟩⟩
        have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
        have th := dq_ws.1 this.2 _ (.head _)
        refine dq_tup.2 (forall_mem_cons.2 ⟨dq_w.2 ?_, forall_mem_singleton.2 (dq_w.2 th)⟩)
        obtain ⟨_, _, rfl⟩ := mem_map.1 m2
        dsimp only; split
        · exact dq_ws.1 (dq_list.1 this.1 _ (.head _)) _ (.head _)
        · exact (k.cl K).H _ _ (forall_mem_singleton.2 ((k.cl K).H _ _ (forall_mem_singleton.2 th)))
      · exact .inl rfl
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [stepW, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) (chK (n := n) fun b m => k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := ch n) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
end LedgerRules.ChainCircuits.Variants.EitherOrderNode
