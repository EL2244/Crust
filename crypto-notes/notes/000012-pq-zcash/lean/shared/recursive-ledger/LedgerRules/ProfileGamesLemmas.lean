import LedgerRules.WirePrune
import LedgerRules.SyncGames
/-! The tower and merging profiles (pool packs show their parts): closed sets; game deleg; lemmas on sorting and sizes. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.PoolPackProfiles
open Safe List
open Safe.X (Ext coreX extK)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {cap : Option Nat} {Q : W → Prop} {E : Env W} {mde : Mode}
theorem mem_ite_or {α} {c : Prop} [Decidable c] {a : α} {l m : List α} (h : a ∈ (if c then l else m)) : a ∈ l ∨ a ∈ m := by
  split at h; exact .inl h; exact .inr h
theorem ite_ind {α} {p : α → Prop} {c : Prop} [Decidable c] {a b} (x : p a) (y : p b) : p (if c then a else b) := by split <;> assumption
theorem dq_piece {y : Piece W} : DQ Q y.doc ↔ Q y.word ∧ AllQ Q y.live ∧ AllQ Q y.dead := by
  simp [Piece.doc, dq_bag, AllQ]
theorem dq_prof {c : Core W} {k} : DQ Q ((prof o c cap).docPack k) ↔ DQ Q (c.docPack k.1) ∧ ∀ y ∈ k.2, DQ Q y.doc :=
  dq_cons.trans (and_congr_right fun _ => dq_bag.trans forall_mem_map)
/-- parts add coins and ids only -/
theorem duty_prof {c : Core W} (d : Duty c E Q) (id : ∀ k, DQ Q (c.docPack k) → ∀ x ∈ c.packTxs k, Q (c.head x).txid) : Duty (prof o c cap) E Q :=
  have pk : ∀ {l}, ClPacks (c := prof o c cap) Q l → ClPacks (c := c) Q (l.map (·.1)) := fun h => forall_mem_map.2 fun k m => (dq_prof.1 (h k m)).1
  have one : ∀ k a b t i, DQ Q (c.docPack k) → ∀ y ∈ [(⟨a, b, E.coin t i, Doc.sortOn o.lt .w ((c.packTxs k).map (c.head · |>.txid)), []⟩ : Piece W)],
      DQ Q y.doc := fun k _ _ _ _ h => forall_mem_singleton.2 (dq_piece.2 ⟨d.coin _ _, fun x m => forall_mem_map.2 (id k h) x (mem_sortOn.1 m), nofun⟩)
  { knows := d.knows, coin := d.coin, memo := d.memo, nseed := d.nseed, pk := d.pk, pak := d.pak, host := d.host, disk0 := d.disk0
    part := d.part, join := d.join, close := d.close, sreq := d.sreq, sign := d.sign, made := d.made, post := d.post, job := d.job
    ask := d.ask, absorb := d.absorb, accept := d.accept
    prove p dk l x ss hs f dp t z a b e g u e0 := by
      obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 e0
      obtain ⟨r1, r2, r3⟩ := d.prove p dk l x ss _ f dp t y a b e g (pk u) v
      exact ⟨dq_prof.2 ⟨r1, one _ _ _ _ _ r1⟩, fun s m => by have := r2 s m; cases s <;> exact this, r3⟩
    claims x h := d.claims x.1 (dq_prof.1 h).1
    agg l op ks t z a b e0 := by
      obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 e0
      have r := d.agg l op _ t y a (pk b) v
      refine dq_prof.2 ⟨r, fun u m => ?_⟩
      rcases mem_ite_or m with m | m
      · exact one _ _ _ _ _ r u m
      · obtain ⟨u, m1, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨k, mk, m⟩ := mem_flatMap.1 (mem_filter.1 m1).1
        obtain ⟨q1, q2, q3⟩ := dq_piece.1 ((dq_prof.1 (b k ((mem_ite_or mk).elim (·) mem_of_mem_take))).2 u m)
        exact dq_piece.2 ⟨q1, fun x g => q2 x (mem_filter.1 g).1, fun x g => (mem_append.1 (mem_sortOn.1 g)).elim (q3 x) fun g => q2 x (mem_filter.1 g).1⟩
    mkBlk l ks a b := d.mkBlk l _ a (pk b)
    serve l q t k a b e := by
      obtain ⟨y, v, rfl⟩ := Option.map_eq_some_iff.1 e
      exact dq_prof.2 ⟨d.serve l q t y a b v, nofun⟩ }
variable (o P Hs low cap) in
abbrev cP : Core W := coreX ((extK o P Hs low (arch o P Hs)).prof cap)
variable {w : World (cP o P Hs low cap)} {Gh G : Ghost (cP o P Hs low cap)}
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cP o P Hs low cap)) ms = some w) : Clean Q w :=
  run_clean (duty_prof (c := core o P Hs low) (k.duty pl vp hP law) fun _ h => forall_mem_map.2 fun y m =>
    k.good.m (dq_body.1 (dq_pack.1 h y m).1).1) r fun p _ => k.atom.1 p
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
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ q)
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
    · exact .inl ⟨trivial, can_dq.2 (((wits_mem hw v mv).2.2.2 (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ q))).1 nofun)⟩
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
abbrev Up {α} (lt : W → W → Bool) (f : α → Doc W) (l : List α) : Prop := l.Pairwise fun a b => (Doc.cmp lt (f a) (f b) != .gt) = true
theorem up_sortOn {α lt} (h : StrictTotal lt) (f : α → Doc W) (l : List α) : Up lt f (Doc.sortOn lt f l) := by
  refine pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) l
  · cases p : Doc.cmp lt (f a) (f b) <;> cases q : Doc.cmp lt (f b) (f c) <;> simp only [p, q, reduceCtorEq, bne_self_eq_false] at x y
    · rw [dcmp_trans h p q]; rfl
    · rw [← dcmp_eq h q, p]; rfl
    · rw [dcmp_eq h p, q]; rfl
    · rw [dcmp_eq h p, q]; rfl
  · rw [dcmp_swap h (f a)]; cases Doc.cmp lt (f a) (f b) <;> rfl
theorem Up.so {lt} {l : List W} (h : Up lt .w l) : (Doc.bag (l.map .w)).sorted lt = true := by
  refine Bool.and_eq_true_iff.2 ⟨?_, so_ws⟩
  induction l with
  | nil => rfl
  | cons a r ih => cases r with
    | nil => rfl
    | cons b r => exact Bool.and_eq_true_iff.2 ⟨(pairwise_cons.1 h).1 b (.head _), ih (pairwise_cons.1 h).2⟩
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
theorem plan_slim (L : Lv ((extK o P Hs low (arch o P Hs)).prof cap)) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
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
    ((cP o P Hs low cap).docPack (k, [⟨0, j, u, [m], []⟩])).size = max 1 (dPack k).size + 5 := by
  show max 1 (dPack k).size + (max 1 (Piece.doc ⟨0, j, u, [m], []⟩).size + 0) = _
  rw [Piece.doc]; sz; rw [size_nat l]; rfl
theorem packP_le (hP : P.Ok) {ks nk x q ck} {p : Plan W} {all f rg} (b : Built o P box ks nk x q ck p all f rg) {an find hist sig ws e fee n a}
    (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    max 1 (dPack [(p.body o P Hs e fee ws, n, a)]).size + 5 ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have := (cells_le hP.C.1 all.length).1; have := b.size.1
  show max 1 (max 1 (dEnt _).size + 0) + 5 ≤ _
  rw [dEnt]; sz; rw [size_nat l]; omega
end LedgerRules.ChainCircuits.Variants.PoolPackProfiles
