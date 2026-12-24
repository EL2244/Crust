import LedgerRules.LikeHonestPacks
/-! Designs like the recursive design: receive, faithful, pay, stateless; eleven games at once. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}
/-- the disk is empty, so there is one disk: no hypothesis at all -/
theorem disk_zero {p d} (h : d ∈ diskIds w p) : d = 0 := by
  have := List.all_eq_true.1 (List.mem_filter.1 h).2
  cases d with
  | zero => rfl
  | succ d => exact absurd rfl (bne_iff_ne.1 (this 0 (by simp)))
theorem no_stateless : win mde E w .stateless = false := win_false fun t n _ => by
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.or_eq_true, List.any_eq_true, bne_iff_ne, Bool.and_eq_true]
  rintro (((⟨a, _, x, _, d, _, h⟩ | ⟨y, _, d, m, h⟩) | ⟨y, _, d, m, h⟩) | ⟨_, y, _, h⟩)
  · exact h rfl
  · exact h (by rw [disk_zero m])
  · exact h (by rw [disk_zero m])
  · cases h

/-- calls that open the inputs of refused requests -/
def payC (w : World (coreX X)) : List (Safe.Call W) :=
  w.refused.flatMap fun y => y.2.ins.flatMap fun z => [noteC o z.2, (DomainTagNumber.k, [z.2.rcm, z.2.pk])]
theorem life_lt (hP : P.Ok) {n : Node (coreX X)} (lv : nextEpoch _ n + 1 < (coreX X).maxEpoch) :
    (n.chain.length - 1) / P.E < 2 ^ 62 := by
  have lv : n.chain.length / P.E + 1 < min (Hs.cap + 1) (2 ^ (P.dH - P.lgE) - 2) := lv
  have : 2 ^ (P.dH - P.lgE) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by have := hP.d.2; omega)
  have : (n.chain.length - 1) / P.E ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
  omega
theorem shows {rg all f ks nk x ck} (hP : P.Ok) {r : PlanRec (coreX X)} (b : Built o P box ks nk x r.req ck r.plan all f rg)
    (own : r.outs.filterMap id <+~ r.plan.outs) : LedgerRules.Shows r (r.plan.q.display o P) :=
  let ⟨a, c, d, e, g, i, j, k, l, m, n, u⟩ := b.disp hP
  ⟨a, c, d, e, g, i, ⟨_, j, b.fee.1⟩, k, l, m, n, (u.map _).filter _,
    let ⟨_, p, s⟩ := own.trans u.symm.subperm; filter_sublist.subperm.trans ⟨_, p.map _, s.map _⟩⟩
variable (L : Lv X)
include L
/-- a note is spent only above the block that made it -/
theorem born_below (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {ls j} (h : Wch E w ls j n) :
    ∀ y ∈ n.exec, ∀ m ∈ y.mv.ins, ∃ x ∈ n.exec, x.node < y.node ∧ sv m ∈ x.made := by
  induction h with
  | nil => nofun
  | @cons _ _ n l _ _ _ _ h lt _ ap cv g _ _ _ nd ih =>
    intro y my m mm
    rcases mem_append.1 my with my | my
    · exact let ⟨x, a, b⟩ := ih y my m mm; ⟨x, mem_append_left _ a, b⟩
    · obtain ⟨_, mb, rfl⟩ := mem_map.1 my
      obtain ⟨e, me, rfl⟩ := mem_map.1 mb
      have A := at_node L (N := N) c i k h.node
      obtain ⟨b, an, mv⟩ := zIn_ok L c A (blk_wd L c i k ap cv fun y m => (g y m).1)
        (hd_in (ch := ch n) fun a u => k (mem_append_left _ (mem_flatMap.2 ⟨_, mem_of_getElem? nd,
          (congrArg (a ∈ chainC N.sc ·) (L.cons l.blk n.chain)).mpr u⟩)))
        ((archOk c.ok N.toSound (ch n)).spec.apply_inv c.ok N.toSound (A.st ▸ L.like.apply ap)).1 me
      obtain ⟨a, ma, rfl⟩ := mem_map.1 (mv ▸ (show m ∈ (X.moves l.blk (LedgerRules.look l.tab) e.1).ins from mm))
      obtain ⟨x, mx, u⟩ := mem_flatMap.1 (A.birth b an ma)
      exact ⟨x, mem_append_left _ mx, Nat.lt_of_le_of_lt (h.le.1 x mx) lt,
        (show sv (c := coreX X) (a.note o P) = (a.cm o P, a.p.v.toNat) from Prod.ext (note_cm (mem_filter.1 ma).2) rfl).symm ▸ u⟩
theorem no_receive (c : Cx o P D) {ms} (r : run E (World.start (coreX X)) ms = some w)
    (k : Safe.X.runB N.sc E w (ghost E ms) ++ (wits w).flatMap (X.wit N.sc) ⊆ D) (hn : w.nodes[t]? = some n) (k2 : recvC E w N.sc n ⊆ D) :
    winAt E w t n .receive = false := by
  have i := run_inv r
  have k1 : baseC N.sc w ⊆ D := fun _ m => k ((mem_append.1 m).elim
    (fun m => mem_append_left _ (mem_append_left _ (mem_append_left _ m))) (mem_append_right _))
  have A := at_node L (N := N) c i k1 hn
  obtain ⟨ls, wc⟩ := i.node t n hn
  refine Bool.eq_false_iff.2 fun h => ?_
  simp only [winAt, any_eq_true, Bool.and_eq_true, Option.any_eq_true, all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    contains_iff_mem] at h
  obtain ⟨x, mx, y, my, _, m, mm, ⟨⟨⟨md, af⟩, _⟩, _⟩, a, ha, h⟩ := h
  obtain ⟨ac, pk, _⟩ := honestAcct_some ha
  have d : heldC N.sc (kOfA o E a) m (P.x n.chain.length) ⊆ D := fun _ q => k2 (mem_flatMap.2 ⟨x, mx, mem_append_left _
    (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨m, mm, mem_flatMap.2 ⟨a, ac, q⟩⟩⟩)⟩)
  rcases h with ⟨pl, h⟩ | h
  · obtain ⟨l, ml, xl⟩ := wc.mem_exec.1 mx
    have pa : x.node ∈ n.path := by rw [wc.path_eq, (Link.mem_exec xl).1]; exact mem_append_left _ (mem_map_of_mem ml)
    obtain ⟨_, b, _, wb, _, eb, _⟩ := wc.anc pa
    obtain ⟨u, _, iu, le, _, _, _, mail⟩ := run_then r wb.node
    obtain ⟨e, mail⟩ := mail x (eb ▸ mem_filter.2 ⟨mx, by simp⟩) rfl
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (e ▸ pl)
    obtain ⟨z, hz, id⟩ := planOf_some hj
    obtain ⟨_, _, hz'⟩ := le.closed j z hz (iu.closed hz id)
    obtain ⟨_, p1, p2⟩ := Safe.X.planMatch c (fun _ q => k (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_append_left _ q))))) L.like i
      (Safe.X.linked L.like c k i) n wc.mem x mx j _ hz' id
    obtain ⟨m', q, e⟩ := mem_map.1 (map_append ▸ (p1.append p2).subset md)
    have oc := (append_subset.1 d).1
    cases note_inj c.nc c.num (fun _ g => k2 (mem_flatMap.2 ⟨x, mx, mem_append_right _
        (mem_flatMap.2 ⟨m', mem_madeBy.2 ⟨j, _, hz', id, q⟩, g⟩)⟩))
      (n := m') (m := m) (fun _ g => oc ((sublist_append_left _ _).subset g)) (congrArg Prod.fst e)
    have := le.inbox.subset (mail m (mem_madeBy.2 ⟨j, z, hz, id, q⟩) a (Option.filter_eq_some_iff.1 ha).1)
    exact absurd (contains_iff_mem.2 (mem_inboxAt.2 ⟨rfl, _, pa, this⟩)) (Bool.eq_false_iff.1 h)
  · refine absurd (((archOk c.ok N.toSound _).accept_iff c.ok A.guard (A.len.symm ▸ d)).2
      ⟨pk.symm, A.made _ (mem_flatMap.2 ⟨x, mx, md⟩), fun ⟨z, mz, q⟩ => ?_⟩) (Bool.eq_false_iff.1 ((L.acc ..).symm.trans h))
    obtain ⟨x', mx', lt, md'⟩ := born_below L c i k1 wc z mz m q
    cases flat_inj (Nodup.of_map _ A.led.mN) mx mx' md md'
    exact Bool.eq_false_iff.1 (af z (mem_filter.2 ⟨mz, by simpa using lt⟩)) ((contains_iff_mem (α := (coreX X).Note)).2 q)
/-- an empty block is accepted while the chain has room (n.chain.length + 1 < 2 ^ P.dH) -/
theorem empty_ok (law : Law o P Hs) (hP : P.Ok) (i : Inv E w G) (hn : w.nodes[t]? = some n) (room : n.chain.length + 1 < 2 ^ P.dH) :
    (tryMine E w t []).isSome = true := by
  have cn := node_chain L i hn
  obtain ⟨s, a⟩ := (cn.spec hP law.toSound).accepts (b := []) (ms := []) hP law ((cn.arch.2.1 ▸ cn.len.trans (L.len _) :) ▸ room) (Nat.zero_le _)
    (by simp) nofun .nil nofun
  exact Option.isSome_iff_exists.2 ⟨_, tryMine_iff.2 ⟨n, [], [], s, hn, rfl, rfl,
    have e : (coreX X).txs (X.mkBlk n.chain []) = [] := congrArg (fun b : Blk W => b.flatten.map Prod.fst) (L.mk0 _).1
    ⟨⟨[], [], (L.mk0 _).2 _ _ a, rfl, nofun⟩, (congrArg (fun l => extOk w n (l.map (coreX X).head)) e).trans rfl,
      (congrArg (coinsOk _) e).trans rfl⟩, rfl⟩⟩
/-- For every word type, hash and coalition, any history slot that meets its law: no collision among the listed calls, no win. -/
theorem live_X [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63)
    (ek : EnvOk o E) (c : Cx o P D) {ms} (r : run E (World.start (coreX X)) ms = some w) {g} (hg : g ∈ lively)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w L) (k : liveC E w (ghost E ms) L N.sc g ⊆ D) : win mde E w g = false := by
  have i := run_inv r
  obtain ⟨k0, k2⟩ := append_subset.1 k
  have k1 : baseC N.sc w ⊆ D := fun _ m => k0 ((mem_append.1 m).elim
    (fun m => mem_append_left _ (mem_append_left _ (mem_append_left _ m))) (mem_append_right _))
  have k2 : ∀ {t : Nat} {n}, w.nodes[t]? = some n → gameC E w (ghost E ms) L N.sc n g ⊆ D :=
    fun hn _ m => k2 (mem_flatMap.2 ⟨_, mem_of_getElem? hn, m⟩)
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨fr, t, n, hn, h⟩ := win_at h
  have lost : fair mde w = true → gameC E w (ghost E ms) L N.sc n .spend ⊆ D → ∀ y, y ∉ lost E w t n := fun fr k y m =>
    let ⟨a, b, _⟩ := lost_read.1 m
    Bool.eq_false_iff.1 b (swept L law d ek hN hw c i fr k1 hn a fun _ q => k (mem_flatMap.2 ⟨y, (held_read.1 a).1, q⟩))
  have void : fair mde w = true → (∀ {t : Nat} {n}, w.nodes[t]? = some n → gameC E w (ghost E ms) L N.sc n .survive ⊆ D) →
      ∀ y, y ∉ voided E w t n := fun fr k y m => by
    obtain ⟨n0, tb, st, v⟩ := voided_read i hn m
    obtain ⟨j, e⟩ := getElem?_of_mem v.mem
    exact not_voided L d c i k1 hn (by have := (fair_room c.ok fr hn).1; omega) v
      fun _ q => k v.tip (mem_flatMap.2 ⟨(y, j), mem_packL.2 (pack?_iff.2 e), q⟩)
  have stall : fair mde w = true → Tmp E w L → gameC E w (ghost E ms) L N.sc n .bump ⊆ D → ∀ rb fs, (∀ c, ∀ f ∈ fs c, f ≤ c) →
      stalled E w rb fs t n ≠ true := fun fr tm k rb fs le m => by
    obtain ⟨j, x, an, dp, a, f, dk, s⟩ := stalled_read i hn m
    exact not_stalled L law d ek tm c i fr k1 hn s (le _ _ s.fee) fun _ q => k (mem_flatMap.2 ⟨(x, j), mem_planL.2 s.get,
      mem_flatMap.2 ⟨f, mem_range.2 (Nat.lt_succ_of_le (le _ _ s.fee)), mem_flatMap.2
        ⟨dp, mem_range.2 (List.getElem?_eq_some_iff.1 s.path).1, q⟩⟩⟩)
  simp only [lively, mem_cons, not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; lost fr (k2 hn) y m
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; lost fr (k2 hn) y m
  · exact Bool.eq_false_iff.1 (no_receive L c r k0 hn (k2 hn)) h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · have := empty_ok L law c.ok i hn (by have := (fair_room c.ok fr hn).1; omega)
      rw [Option.isNone_iff_eq_none.1 h] at this; cases this
    · exact let ⟨y, m, _⟩ := any_eq_true.1 h; void fr k2 y m
  · exact let ⟨y, m, _⟩ := any_eq_true.1 h; void fr k2 y m
  · exact stall fr (tmp (by simp)) (k2 hn) false ([·]) (by simp) h
  · exact stall fr (tmp (by simp)) (k2 hn) true ([·]) (by simp) h
  · exact stall fr (tmp (by simp)) (k2 hn) _ _ (fun _ _ m => Nat.le_of_lt (mem_range.1 m)) h
theorem plan_outs (hP : P.Ok) (i : Inv E w G) {r x} (h : w.plan? r = some x)
    (c : x.closed = true) : x.outs.filterMap id <+~ x.plan.outs := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨_, _, _, j, _⟩ := k.join c
  have e : x.outs = b.x.outs := (k.same.2.2.2.2.1 c).trans (map_id'' (fun y => by cases y <;> rfl) _)
  rw [e, (i.born b mb).align]
  exact (align_sub _ _).trans (part_outs (low := X.low) hP ((L.part ..).symm.trans pt) (fun y m => (funded_pk L hP i fu y m).2.2) j).symm.subperm
theorem no_faithful (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) : win mde E w .faithful = false := LedgerRules.no_faithful
  { plan := fun r x h c => let ⟨_, _, _, _, _, _, _, _, b⟩ := plan_built L hP i h
      ⟨_, _, (Safe.X.sign_put ..).trans <| (L.sign ..).trans (congrArg (Option.map _) (b.sign hP rfl)), shows hP b (plan_outs L hP i h c)⟩
    pack := fun k m r x a h => by
      obtain ⟨b, x', y, e, v⟩ := plan_pack L hP S i m a
      cases h.symm.trans v.get
      rw [show (coreX X).packTxs k.pack = [b] from (L.txs _).trans (congrArg (List.map _) e), v.txid]; rfl }
theorem no_pay [Flo P Hs] (hP : P.Ok) (hw : P.win.toNat < 2 ^ 63) (num : NumInj o) (pk : PkInj (coreX X) E) (i : Inv E w G) {D}
    (c : NC o.H (zero o) D) (cs : payC w ⊆ D) : win mde E w .pay = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨fa, t, n, hn, h⟩ := win_at h
  obtain ⟨cp, lv⟩ := fair_cap (mde := mde) (w := w) (Flo.floors (o := o) (low := X.low) (ar := X.ar)) fa
  simp only [winAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne] at h
  obtain ⟨⟨u, q⟩, m, ⟨⟨⟨⟨⟨⟨⟨rfl, rt⟩, _⟩, _⟩, _⟩, _⟩, bal⟩, dd⟩, sw⟩ := h
  obtain ⟨n', p, dk, co, hn', fu, _, ev, no⟩ := i.refused _ m
  cases hn.symm.trans hn'
  obtain ⟨k1, km, ex, v⟩ := cp q ev
  have fp := funded_pk L hP i fu
  have cz : ∀ z ∈ q.ins, [noteC o z.2, (DomainTagNumber.k, [z.2.rcm, z.2.pk])] ⊆ D :=
    fun z mz y my => cs (List.mem_flatMap.2 ⟨_, m, List.mem_flatMap.2 ⟨z, mz, my⟩⟩)
  have lv := life_lt hP (lv n (List.mem_of_getElem? hn))
  have so := sumO_nat q.outs
  have bal : sumV (q.ins.map (·.2)) = sumO q.outs + q.pub + q.cap := bal
  have v : q.pub.natAbs + q.cap + (q.outs.map (·.2.1)).sum ≤ P.MAX.toNat := v
  have km : q.memo.length ≤ 32768 := km
  have k0 : 0 < q.ins.length + q.outs.length := by
    rcases rt with r | ⟨_, r⟩ <;> have := List.length_pos_iff.2 (List.isEmpty_eq_false_iff.1 r) <;> simp only at this <;> omega
  have nd : (q.ins.map (·.2.cm o)).Nodup := by
    refine List.pairwise_map.2 (((dedup_nodup q.ins).2 dd).imp_of_mem fun {a b} ma mb ne e => ne ?_)
    have e := note_inj c num (cz a ma) (cz b mb) e
    obtain ⟨a1, a2, a3⟩ := fp a ma; obtain ⟨b1, b2, b3⟩ := fp b mb
    refine Prod.ext (pk _ a1 _ b1 ?_) e
    show (ksOf o E a.1.1 a.1).pk o P = (ksOf o E b.1.1 b.1).pk o P
    rw [a2, b2, ← a3, ← b3, e]
  have li : ∀ y ∈ q.ins, (ar n).live o P Hs ((ksOf o E p y.1).mkk o P y.2) = true := fun y my => by
    obtain ⟨rfl, _⟩ := fu y my
    have a : accept o P Hs (ar n) (ksOf o E y.1.1 y.1) y.2 = true :=
      (L.acc ..).symm.trans (sweep_acc hn (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sw y my)).2)
    simp only [accept, hP.on, Bool.false_or, Bool.and_eq_true] at a
    exact a.2
  obtain ⟨pl, pt, jn⟩ := part_some (E := E) (p := p) (ch := ch n) (q := q) (low := X.low) (dk := dk) (co := co) hP (draft_some ⟨k0, k1⟩
    (by show _ + sumO q.outs + _ = sumV (q.ins.map (·.2)); omega) ⟨by omega, by show _ + sumO q.outs ≤ _; omega⟩ nd li (by omega)
    (Nat.lt_of_le_of_lt (Nat.add_lt_add ((L.len n.chain).symm ▸ lv :) hw) (by decide)) ⟨by omega, by omega⟩ (rt.imp List.isEmpty_eq_false_iff.1 (·.1)))
  obtain ⟨ord, sh, e⟩ := no _ ((L.part ..).trans pt)
  cases (congrArg Option.isSome e).symm.trans (jn ord (shuffled_perm sh))
def eleven : List Game := lively ++ [.faithful, .pay, .stateless]
variable (E w G) in
def allC (S : SC o P Hs) : Game → List (Safe.Call W)
  | .pay => acctC o E ++ payC w
  | .faithful | .stateless => []
  | g => liveC E w G L S g
/-- any design like the recursive design, any slot, any words -/
theorem live_like [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (ek : EnvOk o E)
    (ix : IdxInj o E) (c : Cx o P D) {ms} (r : run E (World.start (coreX X)) ms = some w) {g} (hg : g ∈ eleven)
    (tmp : g ∈ [Game.reprove, .refork, .bump] → Tmp E w L) (k : allC E w (ghost E ms) L N.sc g ⊆ D) : win mde E w g = false := by
  rcases mem_append.1 hg with h | h
  · refine live_X L law d hN hw ek c r h tmp ?_
    simp only [lively, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact k
  simp only [mem_cons, not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact no_faithful L c.ok law.toSound (run_inv r)
  · exact no_pay L c.ok hw ek.num (pkInj (Hs := Hs) (low := X.low) c.ok ek.seed ix c.nc (append_subset.1 k).1) (run_inv r) c.nc (append_subset.1 k).2
  · exact no_stateless
omit L
theorem tmp_sym {lt accts roles} {X : Safe.X.Ext (symOps lt) P Hs} (L : Lv X) {w : World (coreX X)} {G} (hP : P.Ok)
    (i : Inv (symEnv accts roles lt) w G) : Tmp (symEnv accts roles lt) w L := fun _ x h a _ => by
  refine ⟨fun q e => ?_, fun m => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, B⟩ := plan_built L hP i h
    obtain ⟨_, _, e1, y, e2⟩ := B.au.resolve_left fun g => g.1 q
    rw [e1, e2] at e
    cases e
  · obtain ⟨_, e⟩ := (L.few _).2 _ m
    cases e
theorem meets_like {two R} (hP : P.Ok) (nv : P.vt.on = false) (hl : two = true → P.lag = 0) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63)
    (Y : Safe.X.Kind P (hGap P two R)) (L : ∀ lt, Lv (Y Term (symOps lt))) (mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo Y.design mde g :=
  fun _ hg lt _ _ _ _ t r => have ev := envOk_sym t
  live_like (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) nv) (L lt) _ ((decl_hGap hP hl (ho := ord_of ev.ord) (hn := ev.num)).any _)
    hN hw ev idxInj_sym ⟨nc_sym lt _, ev.num, hP⟩ r hg (fun _ => tmp_sym _ hP (run_inv r)) (Subset.refl _)
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.meets_like
