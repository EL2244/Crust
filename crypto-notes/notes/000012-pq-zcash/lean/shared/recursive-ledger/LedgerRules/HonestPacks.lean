import LedgerRules.LivenessGames
/-! Honest packs, survival, spending, re-proof, receiving; the games. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.CoreGames
open Safe List
open Safe.X (Ext)
open Safe.X.SignedPlans (coreX disp fin_get)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}
variable (w) in
/-- entry y stands on the last anchor of block j -/
def On (j : Nat) (y : Nat × W) : Prop :=
  ∃ a an, w.nodes[j]? = some a ∧ a.chain.length = y.1 ∧ (ar a).ancs[y.1]? = some an ∧ an.word o P = y.2
theorem look_mem {c : Core W} {tab : Tab c} {f} (m : f ∈ tab.map (·.1)) : ∃ x, LedgerRules.look tab f = some x := by
  obtain ⟨y, my, rfl⟩ := mem_map.1 m
  exact Option.isSome_iff_exists.1 (Option.isSome_map.trans (find?_isSome.2 ⟨y, my, beq_self_eq_true (α := c.Fact) _⟩))
variable (L : Lv X)
variable (w) in
/-- body b is a version of plan x, proved above block u on the anchor y of block j with the host's own V witnesses -/
structure Ver (b : Body W) (r : Nat) (x : PlanRec (coreX X)) (j : Nat) (y : Nat × W) : Prop where
  get : w.plan? r = some x
  txid : x.txid = some (b.m o P)
  ext : ((coreX X).head b).ext = x.req.ext
  size : b.n.toNat ≤ x.req.ins.length + x.req.outs.length
  on : On w j y
  idx : b.x.toNat = P.x y.1
  wit : ∃ (k : Nat) (u : _) (ws : _), w.nodes[k]? = some u ∧ j ∈ u.path ∧ liveOk o P ((ar u).live o P Hs) b.x ws = true ∧
    vOk o P Hs b y.2 ws = true ∧ ws.length = b.As.length ∧
    (∀ (i : Nat) v, ws[i]? = some v → (L.emb (b.vpub o P y.2 i), L.embW (.v [] v.1)) ∈ wits w) ∧ ∀ v ∈ ws, ∀ p ∈ v.1.pos, p.vt = false
abbrev ents (k : PackRec (coreX X)) : List (Ent W) := L.pk k.pack
variable (E w) in
/-- the one-plan account of a deposit and the fresh keys of a version are no accounts of the game -/
def Tmp : Prop := ∀ r x, w.plan? r = some x → ∀ a ∈ E.accts,
  (x.req.ins = [] → vkOf (coreX X) E a ≠ Plan.au x.plan) ∧ vkOf (coreX X) E a ∉ L.keys (x.plan.fin o P)
variable (E w) in
/-- the calls of sweeping note m of account a above n -/
def sweepC (S : SC o P Hs) (n : Node (coreX X)) (a : Acct) (m : Note W) : List (Safe.Call W) :=
  let q : Req (Note W) W := sweepReq (c := coreX X) E a m
  heldC S (kOfA o E a) m (P.x n.chain.length) ++
  ((coreX X).part (ksOf o E a.1) () n.chain q fun i => E.coin w.t (2 * i)).toList.flatMap fun y =>
    ((coreX X).join y.1 [] [0]).toList.flatMap fun pl =>
      versC S (ksOf o E a.1) (nkOf o E a.1) { q with memo := q.memo ++ pl.cc o P } (Plan.dr y.1).ck (Plan.fin o P pl) (ar n) [] 0 (n.chain.length - 0)
variable (E w G) in
/-- the calls of proving plan r above n at fee f and depth dp -/
def stallC (S : SC o P Hs) (n : Node (coreX X)) (r : Nat) (x : PlanRec (coreX X)) (f dp : Nat) : List (Safe.Call W) :=
  w.credits.flatMap (fun y => heldC S (kOfA o E y.1) y.2.1 (P.x n.chain.length)) ++ (G.B.filter (·.r == r)).flatMap fun b =>
    versC S (ksOf o E x.p) (nkOf o E x.p) { x.req with memo := x.req.memo ++ Plan.cc o P x.plan } (Plan.dr b.x.plan).ck (Plan.fin o P x.plan) (ar n) [] f (n.chain.length - dp)
variable (E w) in
/-- the calls of opening what displays and plans pay in the transactions below n -/
def recvC (S : SC o P Hs) (n : Node (coreX X)) : List (Safe.Call W) := n.exec.flatMap fun x =>
  (w.presses.flatMap fun y => (y.2.outs ++ y.2.chg.toList.map ((coreX X).atFee · x.head.fee)).flatMap fun m =>
    E.accts.flatMap fun a => heldC S (kOfA o E a) m (P.x n.chain.length)) ++
  (madeBy w x.head).flatMap fun m => [ChainCircuits.noteC o m, (DomainTagNumber.k, [Note.rcm m, Note.pk m])]
variable (E w G) in
/-- the calls that the win condition of g evaluates above node n -/
def gameC (S : SC o P Hs) (n : Node (coreX X)) : Game → List (Safe.Call W)
  | .spend | .burn => w.credits.flatMap fun y => sweepC E w S n y.1 y.2.1
  | .receive => recvC E w S n
  | .survive | .roadblock => w.packL.flatMap fun k => chainC S ([ents L k.1] :: ch n)
  | _ => w.planL.flatMap fun x => (range (x.1.req.cap + 1)).flatMap fun f => (range n.path.length).flatMap (stallC E w G S n x.2 x.1 f)
variable (E w G) in
def liveC (S : SC o P Hs) (g : Game) : List (Safe.Call W) :=
  Safe.X.SignedPlans.runB S E w G ++ (wits w).flatMap (X.wit S) ++ w.nodes.flatMap fun n => gameC E w G L S n g
include L
theorem node_chain (i : Inv E w G) (hn : w.nodes[t]? = some n) : Chain o P Hs (ch n) n.st := by
  obtain ⟨ls, h⟩ := i.node t n hn
  have e : ch n = (ls.map Safe.X.SignedPlans.toW).map (·.1) :=
    (L.like.chs _).trans (by rw [h.chain_eq]; exact (map_map ..).trans (map_map (f := Safe.X.SignedPlans.toW) (g := Prod.fst) (l := ls)).symm)
  exact e ▸ Safe.X.SignedPlans.wch_chain L.like h
/-- the anchor dp blocks below n is the last anchor of the block path[dp] -/
theorem anchor_at (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {dp j} (h : n.path[dp]? = some j) :
    ∃ a, w.nodes[j]? = some a ∧ a.chain.length = n.chain.length - dp ∧
      (ar n).ancs[n.chain.length - dp]? = (ar a).ancs[n.chain.length - dp]? := by
  obtain ⟨ls, g⟩ := i.node t n hn
  obtain ⟨a, ga, e, _⟩ := g.down h
  have l : a.chain.length = n.chain.length - dp := by rw [e, length_drop]
  exact ⟨a, ga.node, l, ((node_chain L i hn).pre hP S (L.suf (e ▸ drop_suffix _ _))).2 _ (Nat.le_of_eq (l.symm.trans (L.len _).symm))⟩
theorem On.known (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {j y} (h : On w j y) (p : j ∈ n.path) :
    ∃ an, (ar n).ancs[y.1]? = some an ∧ an.word o P = y.2 :=
  let ⟨_, an, ha, l, e, q⟩ := h
  ⟨an, (((node_chain L i hn).pre hP S (L.suf (i.up hn p ha).1)).2 _ (Nat.le_of_eq (l.symm.trans (L.len _).symm))).trans e, q⟩
theorem plan_pack (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) {k r} (m : some k ∈ w.packs) (h : k.plan = some r) :
    ∃ b x y, ents L k = [(b, y)] ∧ Ver w L b r x k.anchor y := by
  obtain ⟨x, u, _, fee, dp, _, st, _, _, hx, tx, hu, pa, _, pv, own⟩ := (i.pack k m).made r h
  obtain ⟨st', pv, em⟩ := L.inv pv
  obtain ⟨an, ws, ha, hw, lv, e1, e2⟩ := prove_inv o P Hs pv
  obtain ⟨a, na, la, q⟩ := anchor_at L hP S i hu pa
  have A := archOk hP S (ch u)
  have o1 := (A.spec.anc.opn _ an ha).1
  obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built L hP i hx
  replace B := L.fin hP B (plan_memo L i hx)
  have nt := B.ok.native (Hs := Hs) (ws := ws) (P.x an.n) fee (by have := (A.small hP (A.spec.anc.le ha)).2; rw [o1]; omega)
  refine ⟨_, x, _, e1, hx, plan_txid L i hx tx, ?_, Nat.le_trans (Nat.le_of_eq B.ok.n.1) B.size.1,
    ⟨a, an, na, la.trans o1.symm, (congrArg ((ar a).ancs[·]?) o1).trans (q.symm.trans ha), rfl⟩, nt.2.2.2,
    _, u, ws, hu, mem_of_getElem? pa, (Bool.and_eq_true_iff.1 lv).1, (Bool.and_eq_true_iff.1 lv).2,
    (B.ok.wits_inv hw).1.trans B.ok.lenAs.symm, fun j v mv => own _ _ (em _ _ ?_), fun v mv p mp => ?_⟩
  · exact congr (congrArg Ext.mk B.hd.2.2.1) B.hd.2.2.2
  · rw [e2]; exact mem_map_of_mem (f := fun y : Fact W × Wit W => Step.own y.1 y.2) ((mem_tabOf o P).2 ⟨j, v, mv, .inl rfl⟩)
  · obtain ⟨j, ej⟩ := getElem?_of_mem mv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := (B.ok.wits_inv hw).2 j v ej
    rcases mem_append.1 mp with mp | mp <;> obtain ⟨_, _, rfl⟩ := mem_map.1 mp <;> rfl
/-- every entry of an honest pack is a version of a plan; its first and its present anchor are recorded -/
theorem hon_src (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) {k} (h : Hon E w k) (m : some k ∈ w.packs) : ∀ y ∈ ents L k,
    (∃ r x j y0, j ∈ k.anchor :: k.was ∧ Ver w L y.1 r x j y0) ∧ ∃ j ∈ k.anchor :: k.was, On w j y.2 := by
  induction h with
  | plan e =>
    obtain ⟨b, x, y0, q, v⟩ := plan_pack L hP S i m e
    intro y my; cases mem_singleton.1 (show y ∈ [(b, y0)] from q ▸ my)
    exact ⟨⟨_, x, _, _, .head _, v⟩, _, .head _, v.on⟩
  | @agg k n op _ _ ks mk _ hn ag an was ih =>
    intro y my
    obtain ⟨⟨k', st'⟩, ag, e⟩ := L.agg ag
    obtain ⟨y', m', e1, e2⟩ := agg_inv ag y (e my)
    obtain ⟨_, mp, m'⟩ := mem_flatten.1 m'
    obtain ⟨_, mq, rfl⟩ := mem_map.1 mp
    obtain ⟨h, mh, rfl⟩ := mem_map.1 mq
    obtain ⟨⟨r, x, j, y0, mj, v⟩, j', mj', on⟩ := ih h mh (mk h mh) y' m'
    have up : ∀ j ∈ h.anchor :: h.was, j ∈ k.anchor :: k.was := fun j q => .tail _ (was.1 ▸ mem_flatMap.2 ⟨h, mh, q⟩)
    refine ⟨⟨r, x, j, y0, up j mj, e1 ▸ v⟩, ?_⟩
    obtain rfl | ⟨d, a0, rfl, q, e3⟩ := e2
    · exact ⟨j', up j' mj', on⟩
    · obtain ⟨a, na, la, q'⟩ := anchor_at L hP S i hn an
      rw [(node_chain L i hn).len.trans (L.len _)] at q e3
      exact ⟨_, .head _, a, a0, na, e3 ▸ la, e3 ▸ q'.symm.trans q, e3 ▸ rfl⟩
variable {L}
/-- the body read on the host's own V witnesses -/
theorem Ver.own (c : Cx o P D) (k : baseC N.sc w ⊆ D) {z : WB W} {r x j y} (v : Ver w L z.b r x j y) (b : BOk box N (fun _ => True) D z) :
    ∃ (i : Nat) (u : _) (z' : WB W), w.nodes[i]? = some u ∧ j ∈ u.path ∧ z'.b = z.b ∧ BOk box N (fun _ => True) D z' ∧
      ∀ i < z.c, ∀ p ∈ (z'.vw i).pos, p.vt = false ∧ ((p.key (val o) P z.b.x).1 = true → (ar u).live o P Hs (p.key (val o) P z.b.x).2.1 = true) := by
  obtain ⟨i, u, ws, hu, pj, lv, ok, l, own, nv⟩ := v.wit
  have g := fun i (q : i < z.c) => getElem?_eq_getElem (show i < ws.length from l ▸ q)
  refine ⟨i, u, { z with vw := fun i => ((ws[i]?).map (·.1)).getD (z.vw i) }, hu, pj, rfl,
    ⟨b.count, b.nodup, b.vbal, b.short, b.hd, fun i q => ?_, b.s⟩, fun i q p m => ?_⟩
  · have r := (vOk_iff o P Hs box).1 ok i _ (g i q)
    simp only [R, unlift, Option.bind_some, Option.ite_none_right_eq_some, Bool.and_eq_true] at r
    have vo := (V_ok c.ok.on r.1.2).2
    simp only [g i q, Option.map_some, Option.getD_some]
    exact ⟨vo.anc (zero o), r.1.1.2, fun _ m => k (mem_append_right _ (mem_flatMap.2 ⟨_, own i _ (g i q), L.wit _ _ _ (mem_append_right _ m)⟩)), vo.xe⟩
  · simp only [g i q, Option.map_some, Option.getD_some] at m
    exact ⟨nv _ (getElem_mem _) p m, fun s => by simpa [s] using all_eq_true.1 (all_eq_true.1 lv _ (getElem_mem _)) p m⟩
theorem Ver.unspent (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {z : WB W} {r x j y a} (v : Ver w L z.b r x j y)
    (b : BOk box N (fun _ => True) D z) (ha : w.nodes[j]? = some a) : ∀ m ∈ (z.mv o P).ins, ¬ spentAt a m := by
  obtain ⟨_, u, z', hu, pj, e, h, g⟩ := v.own c k b
  rw [(c.same_id c b h (e ▸ rfl)).2.1]
  rintro _ q ⟨x', mx, sp⟩
  obtain ⟨a', ma, rfl⟩ := mem_map.1 q
  obtain ⟨m1, s1⟩ := mem_filter.1 ma
  obtain ⟨j, _, p⟩ := h.ap m1
  have := (g j (by have := p.lt; rwa [WB.c, e] at this) _ (of_mem_zip p.mem).2).2
  rw [← e, show a'.p.key (val o) P z'.b.x = _ from p.spk c s1] at this
  exact (at_node L c i k hu).dead h ma ⟨x', (i.up hu pj ha).2.1 ▸ mem_append_left _ mx, sp⟩ (this rfl)
theorem Ver.plain (c : Cx o P D) (k : baseC N.sc w ⊆ D) {b r x j y} (v : Ver w L b r x j y) : Plain N D b := by
  rintro z rfl b _ ⟨a, ma, va, _⟩
  obtain ⟨_, _, z', _, _, e', h, g⟩ := v.own c k b
  obtain ⟨j, mc, p⟩ := b.ap ma
  have : a.key o P ∈ z.ks o P j := by
    obtain ⟨q, mq, e⟩ := mem_filterMap.1 mc
    split at e <;> cases e
    exact mem_map.2 ⟨q, mq, if_pos ‹_›⟩
  rw [((c.same_id c b h (e' ▸ rfl)).2.2.2 j p.lt).2.1] at this
  obtain ⟨q, mq, e⟩ := mem_map.1 this
  have n : q.2.isV (val o) P = false := by unfold Pos.isV; split; exact (g j p.lt _ (of_mem_zip mq).2).1; rfl
  simp only [AP.key, AP.isV, n, (p.ok.kind va).1, show a.p.isV (val o) P = true from va] at e
  (repeat' split at e) <;> simp_all
variable (L)
/-- in the game: no honest version or aggregate is refused inside its life -/
theorem not_voided {ok} (d : Decl law ok) (c : Cx o P D) (i : Inv E w G) (k1 : baseC N.sc w ⊆ D)
    (hn : w.nodes[t]? = some n) (room : n.chain.length + 1 < 2 ^ P.dH) {k n0 tb st} (h : Voided E w n k n0 tb st)
    (k2 : chainC N.sc ([ents L k] :: ch n0) ⊆ D) : False := by
  have hP := c.ok
  have A := at_node L (N := N) c i k1 hn
  have g : ∀ y ∈ k.tab, y ∈ wits w := fun y m => mem_wits.2 (.inr (.inl ⟨k, h.mem, m⟩))
  obtain ⟨eb, ec⟩ : X.blk ((coreX X).mkBlk n0.chain [k.pack]) = [ents L k] ∧
    (coreX X).mkBlk n0.chain [k.pack] = (coreX X).mkBlk n.chain [k.pack] := L.mk1 n0.chain n.chain k.pack
  have f := h.fits; have pl := h.plan; have fr := h.free; have lo := h.lost
  rw [← ec] at lo; rw [← eb] at k2
  generalize (coreX X).mkBlk n0.chain [k.pack] = b at eb f pl fr lo k2
  have src := fun (y : Ent W) (m : y ∈ (X.blk b).flatten) =>
    hon_src L hP N.toSound i ((i.pack k h.mem).hon h.hon) h.mem y (by simpa [eb] using m)
  obtain ⟨rd, ap, fit, one⟩ := fits_ready L c i k1 h.tip (fun y m => let ⟨⟨_, _, _, _, _, v⟩, _⟩ := src y m; v.plain c k1) f g k2
  have due : ∀ {y : Ent W} {r x j y0}, y ∈ (X.blk b).flatten → Ver w L y.1 r x j y0 → Due E w x n := fun m v =>
    let ⟨z, mz, e, _⟩ := mem_link (w := w) (n := n0) (tb := tb) m; (pl z mz).2 _ _ v.get (e ▸ i.id_of v.get v.txid)
  have nat : ∀ {y : Ent W} {j y'}, y ∈ (X.blk b).flatten → j ∈ k.anchor :: k.was → On w j y' → y.1.x.toNat ≤ P.x y'.1 →
      BodyOk o P Hs (ar n).ancs (ar n).views.length (y.1, y') := fun {y _ _} m mj on ix => by
    obtain ⟨⟨r, x, j0, y0, m0, v⟩, _⟩ := src y m
    obtain ⟨_, a, ha, lf⟩ := h.life j0 m0
    obtain ⟨_, _, ha', la, _⟩ := v.on
    cases ha.symm.trans ha'
    have tl : y.1.till.toNat = x.req.ext.till := congrArg Ext.till v.ext
    exact { (rd y m).1.nat with
      idx := ix, known := on.known L hP N.toSound i hn (h.life _ mj).1
      expiry := by rw [A.len]; exact (due m v).till.imp (fun q => UInt64.toNat_inj.1 (tl.trans q)) (tl ▸ ·)
      age := by rw [A.len]; exact v.idx ▸ la ▸ age d lf }
  have nat' := fun y m => let ⟨_, _, mj, on⟩ := src y m; nat m mj on (rd y m).1.nat.idx
  have ok := fun y m => zIn_ok L c A (fits_wd L c i k1 f g).2 (hd_in k2) nat' (y := y) m
  obtain ⟨s', ac⟩ := (archOk hP N.toSound (ch n)).accepts (ms := []) hP law A.guard (fun y => zIn b tb (ar n).views.length y.1)
    (fun y m => by
      obtain ⟨⟨r, x, j, y0, mj, v⟩, _⟩ := src y m
      refine ⟨rfl, rfl, v.plain c k1 _ rfl (ok y m).1, (ok y m).1, (ok y m).2.1, nat' y m, fun u q ⟨z, mz, sp⟩ => ?_,
        Decidable.or_iff_not_imp_left.2 fun q ⟨z, mz, e⟩ => ?_⟩
      · obtain ⟨m0, le⟩ := foldl_min k.was k.anchor
        obtain ⟨p0, a0, h0, _⟩ := h.life _ m0
        obtain ⟨pj, a, ha, _⟩ := h.life j mj
        rcases mem_append.1 ((i.up hn p0 h0).2.1 ▸ mz) with mz | mz
        · exact v.unspent (z := zIn b tb _ y.1) c i k1 (ok y m).1 ha u q
            ⟨z, (i.up ha (i.below hn p0 pj ha (le j mj)) h0).2.1 ▸ mem_append_left _ mz, sp⟩
        · obtain ⟨x', mx, _, e⟩ := mem_link (w := w) (n := n0) (tb := tb) m
          exact fr x' mx u ((e.trans (ok y m).2.2).symm ▸ q) z mz sp
      · have cn : y.1.coin = x.req.ext.coin := congrArg Ext.coin v.ext
        exact ((due m v).coin z mz).elim (fun g => q (cn.trans g)) (· (e.trans cn)))
    ap (A.len ▸ room) (by simpa using fit) one
  obtain ⟨⟨fs, ss, a, re, cl⟩, ex, co⟩ := f
  refine lo tb s' ⟨⟨fs, ss, L.again a (A.st ▸ ac), re, cl⟩, ext_of_due (E := E) ex fun y m => ?_, co⟩
  obtain ⟨_, m1, rfl⟩ := mem_map.1 m
  obtain ⟨y, m2, rfl⟩ := mem_map.1 m1
  obtain ⟨⟨r, x, j, y0, _, v⟩, _⟩ := src y m2
  exact ⟨x, due m2 v, v.ext⟩
/-- ArchOk.version, read in the machine -/
theorem goes (law : Law o P Hs) (d : Decl law (nfIn N D)) (c : Cx o P D) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH)
    {p x q ck pl all f fee dp} (cap : P.x (n.chain.length - dp) ≤ Hs.cap)
    (b : Built o P box (ksOf o E p) (nkOf o E p) x q ck pl all f (∀ y ∈ q.ins, y.2.v ≤ P.MAX)) (mq : q.memo.length ≤ 32768)
    (vD : versC N.sc (ksOf o E p) (nkOf o E p) { q with memo := q.memo ++ pl.cc o P } ck (pl.fin o P) (ar n) [] fee (n.chain.length - dp) ⊆ D)
    (ins : ∀ y ∈ q.ins, y.2.pk = (ksOf o E p y.1).pk o P ∧
      (∃ l ∈ (ar n).leaves.take (n.chain.length - dp), y.2.cm o ∈ l) ∧ ¬ spentAt n y.2)
    (coin : q.ext.coin = 0 ∨ ¬ usedAt n q.ext.coin) (till : q.ext.till = 0 ∨ n.chain.length ≤ q.ext.till)
    (age : n.chain.length ≤ Hs.exp (P.x (n.chain.length - dp))) (win : P.win = 0 ∨ P.x (n.chain.length - dp) ≤ x + P.win.toNat)
    (hfee : fee ≤ q.cap) {ss} (sg : sigOk E w ss (pl.au, X.msg (pl.fin o P).q) = true) (fk : ∀ a ∈ E.accts, vkOf (coreX X) E a ∉ L.keys (pl.fin o P)) (dk co) :
    ∃ (k : X.Pack) (y : Body W) (cl tb st : _), Proves E w n p pl ss dk fee dp co k cl ∧ (coreX X).txs (X.mkBlk n.chain [k]) = [y] ∧
      (∀ cs oks, extOk w n [(coreX X).head y] = true → coinsOk (c := coreX X) oks [y] = true → LedgerRules.Fits E w n (X.mkBlk n.chain [k]) cl tb st cs oks) ∧
      (coreX X).head y = ⟨(pl.fin o P).q.hd.m o P, q.pub, fee, q.memo, q.ext⟩ ∧
      (X.moves (X.mkBlk n.chain [k]) (LedgerRules.look tb) y).ins ~ q.ins.map (·.2) := by
  have a := archOk c.ok N.toSound (ch n)
  obtain ⟨an, e⟩ : ∃ an, (ar n).ancs[n.chain.length - dp]? = some an :=
    ⟨_, getElem?_eq_getElem (by rw [a.spec.anc.len, A.len]; omega)⟩
  obtain ⟨ws, s', B, hw, pv, hR, nd, ap⟩ := a.version law c A.guard A.ancs (L.fin c.ok b mq).range vD e ins coin (A.len ▸ till)
    (fun ps l k => d.cap _ ps (Nat.le_of_eq l.1) cap fun u m s j lt _ g => by
      obtain ⟨y, my, e⟩ := k u m s
      have := P.x_mono (show n.chain.length - dp ≤ (ar n).views.length by rw [A.len]; omega)
      exact vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, mem_append_right _
        (mem_flatMap.2 ⟨j, mem_range.2 (by omega), by rw [e] at g; exact g⟩)⟩))))
    (A.len ▸ age) win hfee (A.len ▸ room) (box_sig _ _)
    fun v m => Nat.le_trans (A.chain.wide c.ok N.toSound v (A.chain.arch.2.1 ▸ m)) d.wide
  obtain ⟨k, st, tb0, fs, r0, ek, r1, r2, r3, r4, r5⟩ := L.goes c.ok (ks := ksOf o E p) ss co dk.2 (sigOk E w ss) B.ok (fin_cc pl) ⟨_, _, hw⟩ ⟨_, rfl⟩ pv hR nd sg
    (fun u mu _ => Bool.or_eq_true_iff.2 (.inr (by
      simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun a m _ e => fk a m (e ▸ mu)))) (A.st ▸ ap)
  obtain ⟨cl, r6⟩ := restrict_of (c := coreX X) fun _ m => look_mem (r2 m)
  obtain ⟨tb, r7⟩ := (restrict_cov r6).restrict fun _ m => r4 m
  have eb := (L.mk1 n.chain n.chain k).1.trans (congrArg ([·]) ek)
  have et : (coreX X).txs (X.mkBlk n.chain [k]) = [(pl.fin o P).body o P Hs (P.x (n.chain.length - dp)) fee ws] :=
    congrArg (fun b : Blk W => b.flatten.map Prod.fst) eb
  refine ⟨k, _, cl, tb, s', ⟨st, (), tb0, r0, (runS_eq w ss st _).trans r1, r6⟩, et,
    fun cs oks x y => ⟨⟨fs, [], r3, r7, nofun⟩, (congrArg (fun l => extOk w n (l.map (coreX X).head)) et).trans x,
      (congrArg (coinsOk oks) et).trans y⟩, ?_, ?_⟩
  · have := B.fee.2.1; have := f.2.2.2.toNat_lt
    refine (congrArg (fun h : Head W => { h with memo := (pl.fin o P).q.hd.rest.memo }) (body_head o P Hs X.low ..)).trans ?_
    rw [B.hd.1, (fin_get pl).2, b.hd.2.1, B.hd.2.2.1, B.hd.2.2.2, Nat.mod_eq_of_lt (by dsimp only at *; omega)]
  · exact (Perm.of_eq (congrArg Moves.ins (((L.like.moves ..).trans (congrArg (moves o P · _ _) eb)).trans (B.ok.moves c.ok hw _ fee (anc := an.word o P) (by simp) fun j y m =>
      ⟨[], r5 _ (fun g u => (look_restrict r7 u).trans (look_restrict r6 (r4 u))) j y m⟩)))).trans B.insPerm
/-- the device signs a built plan; if the plan has inputs, its reply holds the pair (pl.au, msg) -/
theorem pressed (hP : P.Ok) (ek : EnvOk o E) {p x q ck pl all f rg} (b : Built o P box (ksOf o E p) (nkOf o E p) x q ck pl all f rg) (mq : q.memo.length ≤ 32768)
    (pa : ∃ a ∈ E.accts, a.1 = p) : ∃ ss, device (coreX X) E p ((coreX X).sreq pl p) = some (disp o P (pl.fin o P).q, ss) ∧
      (q.ins ≠ [] → (pl.au, X.msg (pl.fin o P).q) ∈ ss) := by
  have s : (coreX X).sign (E.seed p) ((coreX X).sreq pl p) = _ := (Safe.X.SignedPlans.sign_put ..).trans <| congrArg (Option.map _) ((L.sign ..).trans (congrArg (Option.map _) ((L.fin hP b mq).sign hP rfl)))
  refine ⟨_, congrArg (Option.map _) s, fun ne => ?_⟩
  obtain ⟨_, ta, au⟩ := b.au.resolve_right fun h => ne h.1
  obtain ⟨a, ma, rfl⟩ := pa
  refine mem_filter.2 ⟨by simp [show (pl.fin o P).q.tau = none from ta]; rfl, Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨a, ma, ?_⟩))⟩
  simp only [vkOf, ek.pub, au, beq_self_eq_true, Bool.true_and, beq_iff_eq]; rfl

/-- Spendability later: every held note is swept from the seed and public data -/
theorem swept [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (ek : EnvOk o E) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (c : Cx o P D)
    (i : Inv E w G) (fr : fair mde w = true) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {y} (h : y ∈ held w n)
    (k2 : sweepC E w N.sc n y.1 y.2.1 ⊆ D) : sweep E w y.1 y.2.1 t 0 = true := by
  have hP := c.ok
  obtain ⟨k2, k3⟩ := append_subset.1 k2
  obtain ⟨ac, pk, ns, fl⟩ := held_ok L c i k1 hn h k2
  obtain ⟨l, ml, g⟩ := fl t n (i.self hn) (by obtain ⟨_, q⟩ := i.node t n hn; exact q.le.2 _ (held_read.1 h).2.2.2.1) hn
  have A := at_node L (N := N) c i k1 hn
  obtain ⟨room, cap⟩ := fair_room hP fr hn
  have ok := ((archOk hP N.toSound _).accept_iff hP A.guard (A.len.symm ▸ k2)).2 ⟨pk, ⟨l, mem_of_mem_take ml, g⟩, ns⟩
  have sm := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2
  have dv := Nat.div_le_self (n.chain.length - 1) P.E
  have ln : (ch n).length = n.chain.length := L.len _
  have hx : ((ch n).length - 1) / P.E + P.win.toNat + 1 < 2 ^ 64 := by rw [ln]; omega
  obtain ⟨pl, pl', all, f, p1, p2, B⟩ := sweep_built (low := X.low) (E := E) (p := y.1.1) (ch := ch n) (dk := ())
    (co := fun i => E.coin w.t (2 * i)) (q := sweepReq (c := coreX X) E y.1 y.2.1) hP rfl rfl rfl rfl rfl rfl ok
    (A.guard.rng (append_subset.1 k2).1 (mem_of_mem_take ml) g) hN hx
  obtain ⟨ss, dv, sg⟩ := pressed L hP ek B (Nat.zero_le _) ⟨_, ac, rfl⟩
  obtain ⟨all', f', B'⟩ := part_built hP p1 (fun z m => by cases mem_singleton.1 m; exact pk) (.inr ⟨_, _, p2⟩)
  have p1 := (L.part ..).trans p1
  rw [ln] at B'
  obtain ⟨k, z, cl, tb, st, pr, et, ft, hd, mv⟩ := goes L (w := w.signed y.1.1 _ ss) (dp := 0) (fee := 0) law d c A (by omega) (cap _ (by omega)) B' (Nat.zero_le _)
    (fun _ m => k3 (mem_flatMap.2 ⟨_, Option.mem_toList.2 p1, mem_flatMap.2 ⟨_, Option.mem_toList.2 p2, m⟩⟩))
    (fun z m => by cases mem_singleton.1 m; exact ⟨pk, ⟨l, ml, g⟩, ns⟩) (.inl rfl) (.inl rfl) (law.tip _)
    (.inr (Nat.le_trans (Nat.div_le_div_right (Nat.sub_le _ _)) (Nat.le_add_right _ _))) (Nat.le_refl _)
    (Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (sg nofun)))) (by
      have : all.length ≤ 1 := B.size.1
      have := B.ok.n.2.1; have := hP.C.1
      rw [(L.few (Plan.fin o P pl')).1 (by erw [B.ok.len]; rw [show all.length = 1 by omega]; simp [Par.cells, *])]; nofun) (diskOf w y.1.1 0) (E.coin (w.t + 3))
  refine (sweep_iff i hn ac (held_credited h) (Nat.zero_le _)).2 ⟨(L.acc ..).trans ok, pl, (), (), pl', _, ss, k, cl, tb, st, p1, p2, dv, pr,
    ft _ _ ?_ ?_, nofun, z, et.symm ▸ .head _, perm_singleton.1 mv, congrArg Head.pub hd⟩
  · rw [hd]; simp [extOk, sweepReq]
  · exact all_eq_true.2 fun _ m => by cases mem_singleton.1 m; rw [hd]; simp [sweepReq]

/-- Re-proof and bump with no press: same txid, any live anchor above the credits, any fee up to the cap, any branch -/
theorem not_stalled [Flo P Hs] (law : Law o P Hs) (d : Decl law (nfIn N D)) (ek : EnvOk o E) (tmp : Tmp E w L) (c : Cx o P D) (i : Inv E w G)
    (fr : fair mde w = true) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n) {rb fs r x an dp a f dk}
    (h : Stalled E w rb fs n r x an dp a f dk) (hf : f ≤ x.req.cap) (k2 : stallC E w G N.sc n r x f dp ⊆ D) : False := by
  have hP := c.ok
  obtain ⟨k2, k3⟩ := append_subset.1 k2
  obtain ⟨b, mb, br, u, hu, fd, all, g, B⟩ := plan_built L hP i h.get
  have A := at_node L (N := N) c i k1 hn
  obtain ⟨room, cap⟩ := fair_room hP fr hn
  obtain ⟨ls, wc⟩ := i.node t n hn
  obtain ⟨a', wa, ea, _⟩ := wc.down h.path
  cases wa.node.symm.trans h.anchor
  have la : a.chain.length = n.chain.length - dp := by rw [ea, length_drop]
  have tx := plan_txid L i h.get h.pressed
  obtain ⟨_, _, _, po⟩ := i.plan r x h.get
  obtain ⟨_, Dp, pr, _⟩ := po.press _ tx
  obtain ⟨ss, dv, sg⟩ := pressed L hP ek B (plan_memo L i h.get) pr.party
  cases dv.symm.trans pr.sign
  obtain ⟨k, z, cl, tb, st, pv, et, ft, hd, _⟩ := goes L (w := w) (dp := dp) (fee := f) (ss := x.sigs) law d c A (by omega) (cap _ (by omega)) B (plan_memo L i h.get)
    (fun _ m => k3 (mem_flatMap.2 ⟨b, mem_filter.2 ⟨mb, by simp [br]⟩, m⟩))
    (fun z m => by
      obtain ⟨y, hy, e, le, _⟩ := h.ins z m
      obtain ⟨_, _, ns, fl⟩ := held_ok L c i k1 hn hy fun _ q => k2 (mem_flatMap.2 ⟨y, (held_read.1 hy).1, q⟩)
      exact ⟨(funded_pk L hP i fd z m).2.2, la ▸ e ▸ fl an a (mem_of_getElem? h.path) le h.anchor, e ▸ ns⟩)
    (Decidable.or_iff_not_imp_left.2 fun q ⟨y, my, e⟩ => (h.due.coin y my).elim q (· e)) h.due.till
    (h.life.elim (fun e => by subst e; exact law.tip _) fun l => la ▸ age d l)
    (Decidable.or_iff_not_imp_left.2 fun q => by
      obtain ⟨u', hu', le⟩ := h.due.keep _ (if_neg q)
      cases hu.symm.trans hu'
      exact Nat.le_trans (Nat.div_le_div_right (by omega)) le) hf
    (Bool.or_eq_true_iff.2 ((Decidable.em (x.req.ins = [])).symm.imp (fun q => contains_iff_mem.2 (sg q)) fun q => by
      simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun a m _ => (tmp r x h.get a m).1 q)) (fun a m => (tmp r x h.get a m).2) (diskOf w x.p dk) (E.coin w.t)
  have co := h.coin.imp_right approval_ne
  refine h.stuck k cl tb st pv (ft _ _ ?_ ?_) z (et.symm ▸ .head _) (hd ▸ tx.symm) (congrArg Head.fee hd)
  · exact h.due.ext_one i h.get (congrArg Head.ext hd) (hd ▸ tx) (hd ▸ h.lane) (co.imp_right (·.1)) fun D' e => by
      cases dv.symm.trans e; exact (B.disp hP).2.2.2.2.2.2.2.2.1
  · exact all_eq_true.2 fun _ m => by cases mem_singleton.1 m; rw [hd]; rcases co with q | q <;> simp [q, tx]
end LedgerRules.ChainCircuits.Variants.CoreGames
