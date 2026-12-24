import LedgerRules.ProfileBoxLaws
import LedgerRules.WireAllGames
/-! Profile W: deleg, prune (C >= 2), canon. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.WideSignerGames
open Safe List
open Safe.X (coreX extW)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode} {full ride : Bool}
variable (o P Hs low full ride) in
abbrev cW : Core W := coreX (extW o P Hs low (arch o P Hs) full ride)
variable {w : World (cW o P Hs low full ride)} {G Gh : Ghost (cW o P Hs low full ride)}
theorem dq_k {f} : DQ Q (dFW (.k f)) ↔ DQ Q (dFact f) := by simp [dFW]
theorem dq_l {x v} : (DQ Q (dFW (.l x v)) ↔ DQ Q (dFact (.s x)) ∧ Q v) ∧ (DQ Q (dFW (.row x v)) ↔ DQ Q (dFact (.s x)) ∧ Q v) := by simp [dFW]
theorem itemQ (c : Closed o Q) {x} (h : DQ Q (dFact (.s x))) : Q (itemS (val o) x) := by
  simp only [dFact, dq_tup, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dq_ws] at h
  exact c.H _ _ (by simp [AllQ, h, c.n])
theorem linksQ (c : Closed o Q) (vp : VirtPub o P) {p : Plan W} (a : DQ Q (dPlan p)) : ∀ y ∈ p.links o P,
    DQ Q (dFact (.s y.1)) ∧ DQ Q (dL y.2.1) ∧ Q y.2.2.1 ∧ Q y.2.2.2 ∧ Q y.1.m ∧ Q (vkL o y) := fun y m => by
  obtain ⟨⟨⟨x, z⟩, i⟩, m', rfl⟩ := mem_map.1 m
  obtain ⟨_, q, ⟨au, tm⟩, _⟩ := dq_plan.1 a
  obtain ⟨m1, m2⟩ := of_mem_zip (fst_mem_of_mem_zipIdx m')
  have c1 := q.req.2 x m1; have c2 := q.req.2 z ((mem_append.1 m2).elim mem_of_mem_take id)
  have r1 := fun lo hi => (c.rest (P := P) (c.link vp c1 au lo hi).2).1; have r2 := fun lo hi => (c.rest (P := P) (c.link vp c2 au lo hi).2).1
  have c1 := dq_cell.1 c1; have c2 := dq_cell.1 c2
  have th := c.h2 (t := DomainTagNumber.co) tm c1.2.2.1.1
  have s := c.sfact (P := P) q.req.1 (p.q.lo + i)
  have ky : Q (if i = 0 then p.au else box.au o (o.H DomainTagNumber.co [p.tmp, x.z])) := by
    split; exact au; exact c.H _ _ (forall_mem_singleton.2 (c.H _ _ (forall_mem_singleton.2 th)))
  exact ⟨s, by simpa [dL, au, r1, r2, c1.2.2.1.1, c2.2.2.1.1] using ⟨c1.2.1, c2.2.1⟩, th, ky, c.m q.req.1,
    c.H _ _ (forall_mem_cons.2 ⟨ky, forall_mem_cons.2 ⟨th, forall_mem_singleton.2 (itemQ c s)⟩⟩)⟩
theorem extraQ {l : List (Lk W)} (h : ∀ y ∈ l, DQ Q (dFact (.s y.1)) ∧ DQ Q (dL y.2.1) ∧ Q y.2.2.1 ∧ Q y.2.2.2 ∧ Q y.1.m ∧ Q (vkL o y)) :
    DQ Q (if full then dl (fun y => .cons (dL y.2.1) (.ws [y.2.2.1, y.1.m])) l else .nil) := by
  split
  · exact dq_dl.2 fun y m => by simp [h y m]
  · exact dq_nil
theorem dutyW (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (cW o P Hs low full ride) E Q :=
  have d : Duty (coreV o P true Hs low (arch o P Hs)) E Q := Safe.X.dutyV (k.good.num _) (dutyS k pl vp hP law)
  have pk : ∀ {l}, ClPacks (c := cW o P Hs low full ride) Q l → ClPacks (c := coreV o P true Hs low (arch o P Hs)) Q (l.map (·.1)) :=
    fun h => forall_mem_map.2 fun b m => (dq_cons.1 (h b m)).1
  { knows := d.knows, coin := d.coin, memo := d.memo, nseed := d.nseed, pk := d.pk, pak := d.pak, host := d.host, disk0 := d.disk0
    part := d.part, join := d.join, close := d.close, sreq := d.sreq, made := d.made, ask := d.ask
    sign p s z a e := by
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact forall_mem_map.2 fun u m => ⟨(d.sign p s y a e' u m).1, itemQ k.good (k.good.sfact (DQ.req a).1 _)⟩
    prove p dk l x ss hs f dp t z a b c e g u := by
      obtain ⟨y, u', rfl⟩ := Option.map_eq_some_iff.1 u
      obtain ⟨r1, r2, r3⟩ := d.prove p dk l x ss [] f dp t y a b c e nofun u'
      have q := linksQ k.good vp c
      refine ⟨dq_cons.2 ⟨r1, dq_dl.2 (forall_mem_map.2 (forall_mem_map.2 fun y m => dq_l.1.2 ⟨(q y m).1, (q y m).2.2.2.2.2⟩))⟩,
        forall_mem_append.2 ⟨forall_mem_map.2 fun s m => ?_, fun s m => ?_⟩, r3⟩
      · have := r2 s (mem_filter.1 m).1; cases s; exact dq_k.2 this; exact dq_dl.2 (forall_mem_singleton.2 this)
      · obtain ⟨_, m1, v⟩ := mem_flatMap.1 m; obtain ⟨y, m2, rfl⟩ := mem_map.1 m1
        have := And.intro (q y m2).1 (q y m2).2.2.2.2.2
        rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
        exacts [dq_l.1.2 this, dq_l.2.2 this, dq_nil]
    post := fun (op : OpW W) (ps : List (FactW W)) f a c (e : postFW o P op ps = some f) => by
      unfold postFW at e; split at e
      · cases (Option.ite_none_right_eq_some.1 e).2; exact dq_k.2 (dq_l.1.1 (c _ (.head _))).1
      · obtain ⟨g, e', rfl⟩ := Option.map_eq_some_iff.1 e
        exact dq_k.2 (d.post _ _ _ (dq_dl.1 a _ (.head _)) (forall_mem_singleton.2 (dq_k.1 (c _ (.head _)))) e')
      · cases e
    claims x h := forall_mem_append.2 ⟨forall_mem_map.2 fun f m => dq_k.2 (d.claims x.1 (dq_cons.1 h).1 f m), fun f m => by
      obtain ⟨y, m, q⟩ := mem_flatMap.1 m
      have := dq_dl.1 (dq_cons.1 h).2 y m
      rcases q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      exacts [this, dq_l.2.2 (dq_l.1.1 this)]⟩
    job p l x ss f dp a b c := ⟨dq_cons.2 ⟨(d.job p l x ss f dp a b c).1, extraQ (linksQ k.good vp b)⟩, nofun⟩
    agg l op ks t z a b e0 := by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      refine dq_cons.2 ⟨d.agg l op _ t y a (pk b) e, dq_dl.2 fun y m => ?_⟩
      cases ride; · cases m
      obtain ⟨_, _, m⟩ := mem_flatMap.1 m
      obtain ⟨k, m, q⟩ := mem_flatMap.1 (mem_filter.1 (mem_eraseDups.1 m)).1
      exact dq_dl.1 (dq_cons.1 (b k m)).2 y q
    mkBlk l _ a h := d.mkBlk l _ a (pk h)
    serve _ _ _ _ _ _ e := nomatch e
    absorb _ _ _ _ _ _ _ := dq_nil
    accept _ _ _ _ _ _ _ _ _ := dq_nil }
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cW o P Hs low full ride)) ms = some w) : Clean Q w := run_clean (dutyW k pl vp hP law) r fun p _ => k.atom.1 p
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
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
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
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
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
  obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨y, pr, rfl⟩ := Option.map_eq_some_iff.1 p1
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans (Prod.ext a3 (map_map ..))⟩
theorem plan_slim (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv (low := low) (dk := ()) pt
  have ix := fun y m => ix _ (funded_pk (lvW full ride) hP i fu y m).1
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
theorem packW_le (hP : P.Ok) (hC : 2 ≤ P.C) {ks nk x q ck} {p : Plan W} {all f rg} (b : Built o P box ks nk x q ck p all f rg)
    {an find hist sig ws e fee n a} (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    ((cW o P Hs low full ride).docPack ([(p.body o P Hs e fee ws, n, a)], (p.links o P).map fun y => (y.1, vkL o y))).size ≤
      4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have s3 : ∀ l : List (SPub W U × W), (dl (fun y => dFW (.l y.1 y.2)) l).size = 7 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons y r ih =>
      show max 1 (max 1 1 + (max 1 (max 1 1 + (max 1 3 + (max 1 (dn y.1.k : Doc W).size + 0))) + (max 1 1 + 0))) + (dl _ r).size = _
      rw [size_dn, ih, length_cons]; omega
  have s4 : (p.links o P).length = P.cells all.length := by simp [Plan.links, b.ok.len]
  have s5 : 2 * P.cells all.length ≤ all.length + 1 := by
    have := Nat.div_mul_le_self (all.length + P.C - 1) P.C; have := b.ok.n.2.1
    cases e : P.cells all.length with
    | zero => omega
    | succ k => rw [show _ / _ = k + 1 from e, Nat.succ_mul] at *; have := Nat.mul_le_mul_left k hC; omega
  have := b.size.1; have := b.ok.n.2.1
  show max 1 (max 1 (max 1 1 + (dEnt _).size) + 0) + (dl _ _).size ≤ _
  rw [s3, length_map, s4, dEnt]; sz; rw [size_nat l]; omega
theorem mk_one (ch) (k : (cW o P Hs low full ride).Pack) : (cW o P Hs low full ride).mkBlk ch [k] = [k.1] := mergeSort_singleton _
theorem mk_nil (ch) : (cW o P Hs low full ride).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (hP : P.Ok) (hC : 2 ≤ P.C) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ ((cW o P Hs low full ride).docPack k.pack).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs n.chain n.st := node_chain (lvW full ride) i hn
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
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built (lvW full ride) hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · exact Nat.not_le.2 h (b.plan_le hP (plan_slim hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) y my)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built (lvW full ride) hP i e
    rw [q] at h; exact Nat.not_le.2 h (packW_le hP hC b hw (arch_n hP law.toSound ha))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack.1).size + 0 > 64 + 2 * (max 1 (dPackS o P k.pack.1).size + _) := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack.1).words := by simpa using (show y ∈ (dPackS o P k.pack.1).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y (mem_append_left _ my) _ (mem_append_right _ (mem_append_left _ my))
theorem run_prune (hP : P.Ok) (hC : 2 ≤ P.C) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cW o P Hs low full ride)) ms = some w) : win mde E w .prune = false :=
  no_prune hP hC law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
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
  · have a : ((cW o P Hs low full ride).docPlan r.plan).sorted E.lt = true := so_plan
    have b : ((cW o P Hs low full ride).docSReq ((cW o P Hs low full ride).sreq r.plan r.p)).sorted E.lt = true := so_req
    have c : (Doc.list ((madeAll _ r.plan 0).map (cW o P Hs low full ride).docNote)).sorted E.lt = true := so_dl.2 fun _ _ => so_note
    have d : ((cW o P Hs low full ride).docPart r.part).sorted E.lt = true := rfl
    have e : ∀ f dp, ((cW o P Hs low full ride).job (keys _ E r.p) n.chain r.plan r.sigs f dp).1.sorted E.lt = true := fun _ _ =>
      Bool.and_eq_true_iff.2 ⟨so_dl.2 fun s _ => by split; exact so_job; rfl,
        by cases full; rfl; exact so_dl.2 fun _ _ => by simp [dL, dn, db, Doc.sorted]⟩
    simp only [a, b, c, d, e, any_cons, any_nil]; simp
  · have a : ∀ k, ((cW o P Hs low full ride).docPK k).sorted E.lt = true := fun _ => so_ws
    have b : ∀ k, ((cW o P Hs low full ride).docPak k).sorted E.lt = true := fun _ => so_ws
    simp [a, b]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false]
    rintro (h | h)
    · have := hon_sorted ev i (pack?_mem (mem_packL.1 m)) h
      exact ⟨Bool.and_eq_true_iff.2 ⟨this, so_dl.2 fun _ _ => rfl⟩, ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_singleton.2 (ev.lt ▸ this))⟩
    · obtain ⟨e, me, h⟩ := any_eq_true.1 h
      split at h
      · obtain ⟨_, _, _, q⟩ := (i.evs _ me rfl).2 k (beq_iff_eq.1 h ▸ mem_packL.1 m); cases q
      · cases h
  · have a : ∀ k, ((cW o P Hs low full ride).docAsk k).sorted E.lt = true := fun _ => so_dl.2 fun _ _ => rfl
    simp [a]
  · split
    · obtain ⟨n', ks, a, b, c⟩ := i.evs _ m rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, not_and, all_eq_true]
      rintro ⟨rfl, h⟩
      cases hn.symm.trans a
      rw [c, Option.any_some, Bool.not_eq_true', Bool.not_eq_false]
      refine ev.lt ▸ so_blk (Hs := Hs) (low := low) (ch := []) ev.ord (forall_mem_map.2 (forall_mem_map.2 fun k mk => ev.lt ▸ ?_))
      obtain ⟨v, mv, e⟩ := ChainCircuits.mapM_mem b k mk
      exact hon_sorted ev i (pack?_mem e) (by simpa [e] using h v mv)
    · exact Bool.false_ne_true
end LedgerRules.ChainCircuits.Variants.WideSignerGames
