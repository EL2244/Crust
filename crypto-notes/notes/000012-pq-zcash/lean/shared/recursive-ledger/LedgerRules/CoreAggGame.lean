import LedgerRules.ReceivePayGames
import LedgerRules.NodeAggregation
import LedgerRules.LiveAgg
/-! Game agg for cores like the design. The size clause is either a hypothesis (Sized) or follows from a bound on what a stranger's pack shows (Thin). -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.CoreGames
open Safe List
open Safe.X (Ext)
open Safe.X.SignedPlans (coreX disp fin_get)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}
variable {Q : W → Prop} (L : Lv X)
/-- what a core like the design owes the stranger -/
structure La where
  embF : Fact W → X.Fact
  embO : W × LWit W U Bool → X.Op
  ex : Option Nat
  app : ∀ {s b s'}, apply o P Hs s (X.blk b) = .ok s' → X.apply s b = some (s', ((X.blk b).flatMap (Pack.facts o P)).map embF, [])
  blks : ∀ ch ks, X.blk (X.mkBlk ch ks) ~ ks.map L.pk
  claims : ∀ k, ((L.pk k).facts o P).map embF ⊆ (X.claims k).1
  agg : ∀ {ch op ks y} co, agg o P (arch o P Hs (X.chs ch)) op (ks.map L.pk) = some y → ∃ k,
    X.agg ch op ks co = some (k, y.2.map fun | .own f v => .own (embF f) (L.embW v) | .via a l => .via (embO a) (l.map embF)) ∧ L.pk k ~ y.1 ∧
    (X.claims k).1 ⊆ ((L.pk k).facts o P).map embF ++ ks.flatMap (X.claims · |>.1) ∧
    (∀ e ∈ ex, (X.docPack k).size ≤ 1 + (dPack (L.pk k)).size + e * (L.pk k).length) ∧
    ∀ {Q}, Closed o Q → Q (co 0) → (∀ k ∈ ks, DQ Q (X.docPack k)) → DQ Q (dPack (L.pk k)) → DQ Q (X.docPack k)
  words : (∀ k, (dPack (L.pk k)).words ⊆ (X.docPack k).words) ∧ (∀ b, (dl dPack (X.blk b)).words ⊆ (X.docBlk b).words) ∧
    (∀ a, (X.docOp (embO a)).words ⊆ ((core o P Hs X.low).docOp a).words) ∧ ∀ f, (X.docFact (embF f)).words ⊆ (dFact f).words
  via : ∀ {a x y}, postF o P a [.v x] = some (.v y) → X.postF (embO a) [embF (.v x)] = some (embF (.v y)) ∧
    ((∀ ls v, ∃ u, post o P a [(.v x, .v ls v)] = some (.v y, u) ∧ R o P Hs box (.v y) u = R o P Hs box (.v x) (.v ls v)) →
      ∀ v, (X.R (embF (.v x)) v).isSome = true → ∃ u, X.post (embO a) [(embF (.v x), v)] = some (embF (.v y), u) ∧ X.R (embF (.v y)) u = X.R (embF (.v x)) v)
abbrev bods (k : PackRec (coreX X)) : List (Body W) := (ents L k).map (·.1)
/-- the block of one pack -/
abbrev blk1 (k : PackRec (coreX X)) : (coreX X).Blk := (coreX X).mkBlk [] [k.pack]
variable (N D w) in
/-- bodies L with witnesses z may stand together in a block above n -/
structure Pool (n : Node (coreX X)) (L : List (Body W)) (z : Body W → WB W) : Prop where
  rd : ∀ b ∈ L, ∃ a, Ready box (ar n) N D (spentAt n) (usedAt n) (b, a) (z b)
  ap : L.Pairwise fun b b' => Apart o P (z b) (z b')
  ext : ∀ b ∈ L, extOk w n [(coreX X).head b] = true
  fit : (L.flatMap Body.leaves).length ≤ P.room
variable (N D E w) in
/-- what is known of a pack that mines alone above n -/
structure Sole (n : Node (coreX X)) (k : PackRec (coreX X)) (tb : Tab (coreX X)) : Prop where
  pool : Pool N D w n (bods L k) (zIn (blk1 k) tb (ar n).views.length)
  nat : ∀ y ∈ ents L k, BodyOk o P Hs (ar n).ancs (ar n).views.length y
  mv : ∀ b ∈ bods L k, X.moves (blk1 k) (LedgerRules.look tb) b = (zIn (blk1 k) tb (ar n).views.length b).mv o P
  one : P.one = true → Pack.one (ents L k) = true
  cov : (X.claims k.pack).1 ⊆ k.tab.map (·.1)
  coin : ∀ y ∈ bods L k, y.coin % 2 = 0 ∨ y.m o P ∈ k.oks
variable (w) in
/-- the calls of both blocks and of the ids of plans -/
def aggC (S : SC o P Hs) (n : Node (coreX X)) (ku kv : PackRec (coreX X)) : List (Safe.Call W) :=
  baseC S w ++ chainC S ([ents L ku] :: ch n) ++ chainC S ([ents L kv] :: ch n) ++ w.planL.flatMap fun x => mC o (Plan.fin o P x.1.plan).q.hd
variable (w) in
def aggAll (S : SC o P Hs) : List (Safe.Call W) :=
  w.nodes.flatMap fun n => (w.packs.filterMap id).flatMap fun ku => (w.packs.filterMap id).flatMap (aggC w L S n ku)
include L
theorem to1 (l) (k : PackRec (coreX X)) : (coreX X).mkBlk l [k.pack] = blk1 k ∧ X.blk (blk1 k) = [ents L k] :=
  ⟨(L.mk1 l [] _).2, (L.mk1 [] [] _).1⟩
theorem in_one {k : PackRec (coreX X)} {y} : y ∈ (X.blk (blk1 k)).flatten ↔ y ∈ ents L k := by rw [(to1 L [] k).2]; simp
theorem solo_of (c : Cx o P D) (i : Inv E w G) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n)
    {k tb st cs} (m : some k ∈ w.packs) (h : k.hon = true) (f : LedgerRules.Fits E w n (blk1 k) k.tab tb st cs k.oks)
    (k2 : chainC N.sc ([ents L k] :: ch n) ⊆ D) : Sole N D w L n k tb := by
  obtain ⟨rd, ap, fit, one⟩ := fits_ready L c i k1 hn (fun y q =>
    let ⟨⟨_, _, _, _, _, v⟩, _⟩ := hon_src L c.ok N.toSound i ((i.pack k m).hon h) m y ((in_one L).1 q); v.plain c k1) f (fun y q => mem_wits.2 (.inr (.inl ⟨k, m, q⟩)))
    ((to1 L [] k).2.symm ▸ k2)
  obtain ⟨_, ex, co⟩ := f
  rw [(to1 L [] k).2] at ap fit one
  have up : ∀ {p : Body W → Prop}, (∀ y ∈ (X.blk (blk1 k)).flatten, p y.1) → ∀ b ∈ bods L k, p b := fun h b q =>
    let ⟨y, my, e⟩ := mem_map.1 q; e ▸ h y ((in_one L).2 my)
  refine ⟨⟨up fun y q => ⟨_, (rd y q).1⟩, pairwise_map.2 (by simpa using ap), up fun y q => ext_sub ex (mem_map_of_mem (mem_map_of_mem q)),
    by simpa [Blk.leaves, flatMap_map] using fit⟩, fun y q => (rd y ((in_one L).2 q)).1.nat, up fun y q => (rd y q).2,
    fun q => by simpa [q] using one, fun f q => (i.pack k m).cov.1 ▸ q, up fun y q => ?_⟩
  exact (Bool.or_eq_true_iff.1 (all_eq_true.1 co _ (mem_map_of_mem q))).imp beq_iff_eq.1 contains_iff_mem.1
/-- a plan on the id of a body has its coin, and at least its actions -/
theorem plan_hd (c : Cx o P D) (i : Inv E w G) (k : w.planL.flatMap (fun x => mC o (Plan.fin o P x.1.plan).q.hd) ⊆ D) {y x} {b : Body W}
    (h : planAt w y = some x) (e : y.head.txid = b.m o P) (hd : Safe.hdC o b.toHd ⊆ D) (s : b.short = true) :
    x.req.ext.coin = b.coin ∧ b.n.toNat ≤ x.req.ins.length + x.req.outs.length := by
  obtain ⟨r, g, id⟩ := planAt_some h
  obtain ⟨_, _, _, po⟩ := i.plan r x g
  obtain ⟨_, Dp, ss, sg, tx⟩ := po.of_id id
  obtain ⟨_, _, _, sg, t0⟩ := Safe.X.SignedPlans.sign_fin L.like sg
  replace tx := t0.trans tx
  obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built L c.ok i g
  replace B := L.fin c.ok B (plan_memo L i g)
  have q := c.hd (fun _ m => k (mem_flatMap.2 ⟨_, mem_planL.2 g, m⟩)) (mC_sub hd) (B.ok.short c.ok) s ((sign_txid sg).symm.trans (tx.trans e))
  exact ⟨B.hd.2.2.1.symm.trans (congrArg Hd.coin q), (congrArg (·.n.toNat) q).symm ▸ Nat.le_trans (Nat.le_of_eq B.ok.n.1) B.size.1⟩
theorem alone_eq {k : PackRec (coreX X)} {tb} : alone w n k tb = linkOn w n (blk1 k) tb := congrArg (linkOn w n · tb) (to1 L _ k).1
theorem mem_alone {k : PackRec (coreX X)} {tb b} (s : Sole N D w L n k tb) (m : b ∈ bods L k) : ∃ x ∈ (alone w n k tb).exec,
    x.head = (coreX X).head b ∧ x.mv = (zIn (blk1 k) tb (ar n).views.length b).mv o P :=
  let ⟨_, my, e⟩ := mem_map.1 m
  let ⟨x, mx, a, q⟩ := mem_link (w := w) (n := n) (tb := tb) ((in_one L).2 my)
  ⟨x, (alone_eq L).symm ▸ mx, e ▸ a, (e ▸ q).trans (s.mv b m)⟩
variable {ku kv : PackRec (coreX X)} {tu tv : Tab (coreX X)} {su sv : St W (Hs.S W)}
/-- packs that are apart in the game share no body and may stand together -/
theorem both [Flo P Hs] (c : Cx o P D) (i : Inv E w G) (k : w.planL.flatMap (fun x => mC o (Plan.fin o P x.1.plan).q.hd) ⊆ D)
    (h : LedgerRules.Apart E w n ku kv tu tv su sv) (a : Sole N D w L n ku tu) (b : Sole N D w L n kv tv) (mu : some ku ∈ w.packs)
    (hu : ku.hon = true) : (∀ y ∈ bods L kv, y ∉ bods L ku) ∧ ∃ z, Pool N D w n (bods L ku ++ bods L kv) z := by
  have hd : ∀ {k tb y x r}, Sole N D w L n k tb → y ∈ bods L k → planAt w x = some r → x.head = (coreX X).head y →
      r.req.ext.coin = y.coin ∧ y.leaves.length ≤ 2 * (r.req.ins.length + r.req.outs.length) + 1 := fun {_ _ y _ _} s m p e => by
    obtain ⟨_, r⟩ := s.pool.rd _ m
    have := plan_hd L c i k p (congrArg Head.txid e) r.ok.hd r.nat.short
    have l : y.pairs.length = y.n.toNat := r.nat.count.2.2.1
    exact ⟨this.1, by have := this.2; simp only [Body.leaves, length_append, length_map, length_singleton]; omega⟩
  have cr : ∀ y ∈ bods L ku, ∀ y' ∈ bods L kv,
      Apart o P (zIn (blk1 ku) tu (ar n).views.length y) (zIn (blk1 kv) tv (ar n).views.length y') := fun y m y' m' => by
    obtain ⟨x, mx, e1, e2⟩ := mem_alone L a m
    obtain ⟨x', mx', e1', e2'⟩ := mem_alone L b m'
    obtain ⟨r, p, d⟩ := h.due x' mx'
    have q := d.coin x (mem_append_right _ mx)
    rw [(hd b m' p e1').1, e1] at q
    refine ⟨fun u g g' => h.disj x' mx' x mx u (e2 ▸ g) (e2' ▸ g'), ?_⟩
    have q : y'.coin = 0 ∨ y.coin ≠ y'.coin := q
    show y.coin = 0 ∨ y'.coin ≠ y.coin
    omega
  have dj : ∀ y ∈ bods L kv, y ∉ bods L ku := fun y m' m =>
    let ⟨_, r⟩ := a.pool.rd y m; let ⟨_, r'⟩ := b.pool.rd y m'; not_apart c r.ok r'.ok rfl (cr y m y m')
  refine ⟨dj, fun y => if y ∈ bods L ku then zIn (blk1 ku) tu (ar n).views.length y else zIn (blk1 kv) tv (ar n).views.length y,
    fun y m => ?_, pairwise_append.2 ⟨a.pool.ap.imp_of_mem fun m m' r => by rwa [if_pos m, if_pos m'],
      b.pool.ap.imp_of_mem fun m m' r => by rwa [if_neg (dj _ m), if_neg (dj _ m')],
      fun y m y' m' => by rw [if_pos m, if_neg (dj _ m')]; exact cr y m y' m'⟩,
    fun y m => (mem_append.1 m).elim (a.pool.ext y) (b.pool.ext y), ?_⟩
  · split
    · exact a.pool.rd y ‹_›
    · exact b.pool.rd y ((mem_append.1 m).resolve_left ‹_›)
  · have sm : ∀ {k tb}, Sole N D w L n k tb → (∀ y ∈ bods L k, ∀ x : Exec _, x.head = (coreX X).head y → ∃ r, planAt w x = some r) →
        ((bods L k).flatMap Body.leaves).length ≤ (((alone w n k tb).exec.filterMap (planAt w)).map fun r =>
          2 * (r.req.ins.length + r.req.outs.length) + 1).sum := fun {k tb} s g => by
      have e : bods L k = (X.blk (blk1 k)).flatten.map (·.1) := by rw [(to1 L [] k).2]; simp
      rw [e] at g ⊢; rw [alone_eq L]
      exact sum_plans fun y m => let ⟨r, p⟩ := g y m _ rfl; ⟨r, p, (hd s (e ▸ m) p rfl).2⟩
    have s1 := sm a fun y m x e => by
      obtain ⟨y', my, rfl⟩ := mem_map.1 m
      obtain ⟨⟨_, _, _, _, _, v⟩, _⟩ := hon_src L c.ok N.toSound i ((i.pack ku mu).hon hu) mu y' my
      exact planAt_of v.get (e ▸ i.id_of v.get v.txid)
    have s2 := sm b fun y m x e => by
      obtain ⟨x', mx', e1, _⟩ := mem_alone L b m
      obtain ⟨r, p, _⟩ := h.due x' mx'
      exact ⟨r, by unfold planAt at p ⊢; rwa [e, ← e1]⟩
    have := h.size; have := c.ok.room.1; have := Flo.n (P := P) (Hs := Hs)
    have : (coreX X).maxActs = P.maxN := rfl
    simp only [filterMap_append, map_append, sum_append, flatMap_append, length_append] at *; omega
/-- u is still ready above the block that holds v -/
theorem after_v (c : Cx o P D) (i : Inv E w G) (k1 : baseC N.sc w ⊆ D) (h : LedgerRules.Apart E w n ku kv tu tv su sv)
    (a : Sole N D w L n ku tu) (mu : some ku ∈ w.packs) {n'} (e : n'.exec = n.exec ++ (alone w n kv tv).exec) (A : NodeAt N D n')
    (nat : ∀ y ∈ (X.blk (blk1 ku)).flatten, BodyOk o P Hs (ar n').ancs (ar n').views.length y) (ex : extOk w n' (heads (blk1 ku)) = true) :
    Pool N D w n' (bods L ku) (zIn (blk1 ku) tu (ar n').views.length) := by
  have ok := fun y m => zIn_ok L c A (fits_wd L c i k1 ((to1 L _ ku).1 ▸ h.fu :) fun y q => mem_wits.2 (.inr (.inl ⟨ku, mu, q⟩))).2
    (fun y q => let ⟨_, r⟩ := a.pool.rd _ (mem_map_of_mem ((in_one L).1 q)); r.ok.hd) nat (y := y) m
  refine ⟨fun b m => ?_, a.pool.ap, fun b m => ?_, a.pool.fit⟩ <;> obtain ⟨y, my, rfl⟩ := mem_map.1 m <;> have q := (in_one L).2 my
  · refine ⟨y.2, rfl, rfl, let ⟨_, r⟩ := a.pool.rd _ m; r.real, (ok y q).1, (ok y q).2.1, nat y q, fun u g ⟨x, mx, sp⟩ => ?_,
      Decidable.or_iff_not_imp_left.2 fun z ⟨x, mx, r⟩ =>
        ((extOk_head ex (x := (coreX X).head y.1) (mem_map_of_mem (mem_map_of_mem q))).2.2.1 z).1 x mx r⟩
    rcases mem_append.1 (e ▸ mx) with mx | mx
    · exact let ⟨_, r⟩ := a.pool.rd _ m; r.free u g ⟨x, mx, sp⟩
    · exact let ⟨x', mx', _, e2⟩ := mem_alone L a m; h.disj x mx x' mx' u (e2 ▸ g) sp
  · exact ext_sub ex (mem_map_of_mem (mem_map_of_mem q))

/-- the last anchor of index Y on the path -/
theorem last_of (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {Y dp}
    (h : n.path.findIdx? (fun j => tagAt w j == Y) = some dp) : ∃ j, n.path[dp]? = some j ∧ ∀ k ≤ n.chain.length, Y = some (P.x k) →
      n.chain.length ≤ Hs.exp (P.x k) → k ≤ n.chain.length - dp ∧ P.x (n.chain.length - dp) = P.x k ∧
        P.x n.chain.length * P.E ≤ n.chain.length - dp := by
  obtain ⟨l, a, b⟩ := findIdx?_eq_some_iff_getElem.1 h
  have tg : ∀ d (q : d < n.path.length), tagAt w n.path[d] = some (P.x (n.chain.length - d)) := fun d q => by
    obtain ⟨u, hu, lu, _⟩ := anchor_at L hP S i hn (getElem?_eq_getElem q)
    rw [tagAt, hu, Option.map_some, tag_eq, lu]
  refine ⟨_, getElem?_eq_getElem l, fun k le e lv => ?_⟩
  have a : P.x (n.chain.length - dp) = P.x k := by simpa [tg, e] using a
  have b : ∀ d < dp, P.x (n.chain.length - d) ≠ P.x k := fun d q => by simpa [tg, e] using b d q
  generalize n.chain.length = len at *
  have c : k ≤ len - dp := Nat.le_of_not_lt fun q => b (len - k) (by omega) (by rw [show len - (len - k) = k by omega])
  refine ⟨c, a, ?_⟩
  have lo := P.x_lo len
  by_cases z : len - dp = len
  · omega
  · have b := b (len - (len - dp + 1)) (by omega)
    rw [show len - (len - (len - dp + 1)) = len - dp + 1 by omega] at b
    obtain ⟨u, v⟩ := P.x_turn (len - dp)
    cases q : P.turn (len - dp)
    · simp [q] at u; omega
    · have v := v q; have := S.exp.2 (P.x k)
      have : P.x len < P.x k + 2 := Nat.lt_of_mul_lt_mul_right (a := P.E) (by omega)
      have := Nat.mul_le_mul_right P.E (show P.x len ≤ P.x (len - dp + 1) by simp [q] at u; omega)
      omega
variable {L} (M : La L)
variable (Q) in
/-- pack k holds the bodies B, all on anchor a, with proofs, approvals and well-formed words -/
structure Flat (k : PackRec (coreX X)) (B : List (Body W)) (a : Nat × W) : Prop where
  perm : ents L k ~ B.map (·, a)
  cov : k.tab.map (·.1) = (X.claims k.pack).1
  coin : ∀ y ∈ B, y.coin % 2 = 0 ∨ y.m o P ∈ k.oks
  good : DQ Q (X.docPack k.pack)
  size : ∀ e ∈ M.ex, (X.docPack k.pack).size ≤ 1 + (dPack (ents L k)).size + e * (ents L k).length
variable {M}
theorem Flat.bods {k : PackRec (coreX X)} {B a} (h : Flat Q M k B a) : bods L k ~ B := by simpa [Function.comp_def] using h.perm.map (·.1)
theorem Flat.on {k : PackRec (coreX X)} {B a} (h : Flat Q M k B a) {y} (m : y ∈ ents L k) : y.1 ∈ B ∧ y.2 = a :=
  let ⟨_, q, e⟩ := mem_map.1 (h.perm.subset m); e ▸ ⟨q, rfl⟩
variable (M) in
theorem Pool.fits (hP : P.Ok) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {B z} (h : Pool N D w n B z)
    {b} (p : (X.blk b).flatten.map (·.1) ~ B) (nat : ∀ y ∈ (X.blk b).flatten, BodyOk o P Hs (ar n).ancs (ar n).views.length y)
    (one : (!P.one || (X.blk b).all Pack.one) = true) {tab : Tab (coreX X)} (cv : ∀ f ∈ (X.blk b).flatMap (Pack.facts o P), M.embF f ∈ tab.map (·.1))
    {oks} (co : ∀ y ∈ B, y.coin % 2 = 0 ∨ y.m o P ∈ oks) (cs) : ∃ tb st, LedgerRules.Fits E w n b tab tb st cs oks := by
  have ap := (p.pairwise_iff Apart.symm).2 h.ap
  obtain ⟨s, a⟩ := (archOk hP N.toSound (ch n)).accepts (ms := []) hP law A.guard (fun y => z y.1)
    (fun y m => let ⟨_, r⟩ := h.rd _ (p.subset (mem_map_of_mem m)); { r with nat := nat y m }) ((pairwise_map (f := fun y : Ent W => y.1)).1 ap) (A.len ▸ room)
    (by have := (p.flatMap_right Body.leaves).length_eq; have := h.fit; simp only [Blk.leaves, append_nil, flatMap_map] at *; omega) one
  obtain ⟨tb, re⟩ := restrict_of (tab := tab) (forall_mem_map.2 fun f m => look_mem (cv f m))
  refine ⟨tb, s, ⟨_, [], M.app (A.st ▸ a), re, nofun⟩, ext_all (fun x m => ?_) (pairwise_map.2 (ap.imp_of_mem fun {y y'} m m' r => ?_)),
    all_eq_true.2 fun y m => Bool.or_eq_true_iff.2 ((co y (p.subset m)).imp beq_iff_eq.2 contains_iff_mem.2)⟩
  · obtain ⟨y, my, rfl⟩ := mem_map.1 m; exact h.ext y (p.subset my)
  · obtain ⟨_, u⟩ := h.rd _ (p.subset m); obtain ⟨_, u'⟩ := h.rd _ (p.subset m')
    have := r.2; rw [u.body, u'.body] at this; exact this
theorem Flat.fits (hP : P.Ok) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {k B a z} (h : Flat Q M k B a)
    (p : Pool N D w n B z) (nat : ∀ b ∈ B, BodyOk o P Hs (ar n).ancs (ar n).views.length (b, a)) (cs) :
    ∃ tb st, LedgerRules.Fits E w n ((coreX X).mkBlk n.chain [k.pack]) k.tab tb st cs k.oks := by
  have e := (to1 L [] k).2
  rw [(to1 L _ k).1]
  exact p.fits M hP law A room (by rw [e]; simpa using h.bods) (fun y m => by obtain ⟨u, rfl⟩ := h.on ((in_one L).1 m); exact nat _ u)
    (by rw [e]; simp [one_of fun y m => (h.on m).2]) (fun f m => (Perm.of_eq h.cov).symm.subset (M.claims _ (mem_map_of_mem (by rw [e] at m; simpa using m)))) h.coin cs
omit L in
theorem coin0 (kn : Knows o E Q) {ks τ} : E.knows (aggK E n ks τ) (E.coin τ 0) = true :=
  kn.mem _ _ (mem_append_right _ (mem_map_of_mem (mem_range.2 (by omega)))) (kn.atom.2.1 _ _)
/-- merge and cut pick entries of their arguments -/
theorem pick_ok (kn : Knows o E Q) {ka kb : PackRec (coreX X)} {A B a op pk C τ} (ha : Flat Q M ka A a) (hb : Flat Q M kb B a)
    (ho : op = .merge ∨ op = .cut) (ag : agg o P (ar n) op [ents L ka, ents L kb] = some (pk, [])) (p : pk ~ C.map (·, a)) (sc : op = .cut → C ⊆ A) :
    ∃ k, Aggs E w t n op [ka, kb] τ k ∧ Flat Q M k C a := by
  obtain ⟨k0, g0, p0, c0, s0, d0⟩ := M.agg (ks := [ka.pack, kb.pack]) (E.coin τ) ag
  have sub : ∀ y ∈ L.pk k0, ∃ k ∈ [ka, kb], y ∈ ents L k ∧ ∃ L', Flat Q M k L' a := fun y m => by
    obtain ⟨y', m', _, rfl | ⟨_, _, e, _⟩⟩ := agg_inv ag y (p0.subset m)
    · rcases mem_append.1 m' with q | q
      · exact ⟨ka, .head _, q, _, ha⟩
      · exact ⟨kb, .tail _ (.head _), by simpa using q, _, hb⟩
    · rcases ho with rfl | rfl <;> cases e
  have gd : ∀ k ∈ [ka, kb], DQ Q (X.docPack k.pack) ∧ k.tab.map (·.1) = (X.claims k.pack).1 :=
    forall_mem_cons.2 ⟨⟨ha.good, ha.cov⟩, forall_mem_singleton.2 ⟨hb.good, hb.cov⟩⟩
  have doc : ∀ {Q}, Closed o Q → Q (E.coin τ 0) → (∀ k ∈ [ka, kb], DQ Q (X.docPack k.pack)) → DQ Q (X.docPack k0) := fun c z h =>
    d0 c z (forall_mem_cons.2 ⟨h _ (.head _), forall_mem_singleton.2 (h _ (.tail _ (.head _)))⟩)
      (dq_pack.2 fun y m => let ⟨k, mk, q, _⟩ := sub y m; dq_pack.1 (fun x u => h k mk x (M.words.1 _ u)) y q)
  obtain ⟨k, g, rfl, e2, e3⟩ := aggs_of (E := E) (w := w) (n := n) (t := t) (τ := τ) (j := ka.anchor) (ks := [ka, kb]) (op := op)
    (by rcases ho with rfl | rfl <;> rfl) g0
    (can_iff.2 (doc (kn.cl _) (coin0 kn) fun k m => kn.dq (gd k m).1 fun _ u => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, m, u⟩)))) rfl
    fun f m => by
      obtain ⟨k, mk, u⟩ : ∃ k ∈ [ka, kb], f ∈ (X.claims k.pack).1 := (mem_append.1 (c0 m)).elim (fun m =>
        let ⟨_, m', e⟩ := mem_map.1 m; let ⟨y, my, q⟩ := mem_flatMap.1 m'; let ⟨k, mk, u, _⟩ := sub y my
        ⟨k, mk, e ▸ M.claims _ (mem_map_of_mem (mem_flatMap.2 ⟨y, u, q⟩))⟩) fun m => mem_flatMap.1 (show f ∈ [ka, kb].flatMap (X.claims ·.pack |>.1) from m)
      obtain ⟨x, mx, e⟩ := mem_map.1 ((Perm.of_eq (gd k mk).2).symm.subset u)
      exact mem_map.2 ⟨x, mem_flatMap.2 ⟨k, mk, mx⟩, e⟩
  refine ⟨k, g, p0.trans p, e2, fun y m => ?_, doc kn.good (kn.atom.2.1 _ _) fun k m => (gd k m).1, s0⟩
  have my := (p0.trans p).symm.subset (mem_map_of_mem m)
  have ty := e3 y ((Perm.of_eq (L.txs _)).symm.subset (mem_map_of_mem (f := (·.1)) my))
  rcases ho with rfl | rfl
  · obtain ⟨k', mk, u, _, fl⟩ := sub _ my
    exact (fl.coin _ (fl.on u).1).imp_right (ty k' mk)
  · exact (ha.coin _ (sc rfl m)).imp_right (ty ka (.head _))
theorem merge_ok (kn : Knows o E Q) {ka kb : PackRec (coreX X)} {A B a τ} (ha : Flat Q M ka A a) (hb : Flat Q M kb B a) :
    ∃ k, Aggs E w t n .merge [ka, kb] τ k ∧ Flat Q M k (A ++ B) a :=
  pick_ok kn ha hb (.inl rfl) (pk := flatten [ents L ka, ents L kb])
    (if_pos (Bool.or_eq_true_iff.2 (.inr (one_of fun y m => (mem_append.1 m).elim (fun q => (ha.on q).2) fun q => (hb.on (by simpa using q)).2))))
    (by simpa using ha.perm.append hb.perm) nofun
theorem cut_ok (kn : Knows o E Q) {ka kb : PackRec (coreX X)} {A B a τ} (ha : Flat Q M ka (A ++ B) a) (hb : Flat Q M kb B a)
    (dj : ∀ y ∈ B, y ∉ A) : ∃ k, Aggs E w t n .cut [ka, kb] τ k ∧ Flat Q M k A a := by
  refine pick_ok kn ha hb (.inr rfl) rfl ((ha.perm.filter _).trans (.of_eq ?_)) (fun _ => subset_append_left _ _)
  have e : ∀ y : Body W, (flatten [ents L kb]).any (·.1 == y) = true ↔ y ∈ B := fun y => by
    rw [← hb.bods.mem_iff]; simp
  rw [map_append, filter_append, filter_eq_self.2, filter_eq_nil_iff.2, append_nil] <;> intro y m <;>
    obtain ⟨b, q, rfl⟩ := mem_map.1 m
  · simp only [(e b).2 q]; nofun
  · simpa only [Bool.not_eq_true', ← Bool.not_eq_true, e] using (dj b · q)
variable (M)
include M
theorem chQ {l : List (coreX X).Blk} (g : ClChain Q l) : ∀ b ∈ X.chs l, DQ Q (dl dPack b) := fun _ m =>
  let ⟨b, q, e⟩ := mem_map.1 ((Perm.of_eq (L.like.chs l)).subset m); e ▸ fun x u => g b q x (M.words.2.1 b u)
/-- what a pruned node holds: the state, and the leaves of the tip's index -/
theorem pruned_known (hP : P.Ok) (S : Sound o P Hs) (kn : Knows o E Q) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (cn : Chain o P Hs (ch n) n.st) (g : ClChain Q n.chain) {Kn} (s : pruned _ n ⊆ Kn) :
    AllQ (E.knows Kn · = true) (dSt Hs.doc (ar n).st).words ∧
    ∀ l ∈ (ar n).leaves.drop (P.x (ar n).views.length * P.E), AllQ (E.knows Kn · = true) l := by
  have g' := chQ M g
  have ln : (ch n).length = n.chain.length := L.len _
  refine ⟨kn.dq ((archOk hP S (ch n)).stQ kn.good pl (archQ g').1 (archQ g').2) fun _ m => s (mem_append_left _ (cn.arch.1 ▸ m)),
    cn.recentQ (k := ((n.chain.length - 1) / P.E + 1 - Hs.kept) * P.E) (fun b m => kn.dq (g' b (mem_of_mem_take m)) fun _ u => ?_)
      (Nat.mul_le_mul_right _ ?_)⟩
  · rw [ln, show ch n = _ from L.like.chs _] at m
    obtain ⟨b, q, rfl⟩ := mem_map.1 ((Perm.of_eq map_take).symm.subset m)
    exact s (mem_append_right _ (mem_flatMap.2 ⟨b, q, M.words.2.1 b u⟩))
  have l : (ar n).views.length = n.chain.length := cn.len.trans ln
  rw [l]
  generalize n.chain.length = k
  cases k with
  | zero => simp; omega
  | succ k => have := P.x_born hP (Nat.lt_succ_self k); simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at *; omega
/-- In the game: a pack of one index is lifted to the last anchor of that index, from pruned data -/
theorem lift_pack (hP : P.Ok) (kn : Knows o E Q) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (cl : Clean Q w) (i : Inv E w G)
    (hn : w.nodes[t]? = some n) {k tb dp j an τ} (m : some k ∈ w.packs) (s : Sole N D w L n k tb) (pa : n.path[dp]? = some j)
    (e : (ar n).ancs[(ar n).views.length - dp]? = some an)
    (ix : ∀ y ∈ ents L k, y.2.1 ≤ (ar n).views.length - dp ∧ P.x ((ar n).views.length - dp) = P.x y.2.1 ∧
      P.x (ar n).views.length * P.E ≤ (ar n).views.length - dp) :
    ∃ k', Aggs E w t n (.lift dp) [k] τ k' ∧ Flat Q M k' (bods L k) ((ar n).views.length - dp, an.word o P) := by
  have a : ArchOk o P Hs (ar n) := archOk hP N.toSound (ch n)
  have gq := archQ (o := o) (P := P) (Hs := Hs) (chQ M (cl.node hn))
  have gk : DQ Q (dPack (ents L k)) := fun x u => (cl.packs k m).1 x (M.words.1 _ u)
  obtain ⟨sq, rc⟩ := pruned_known M hP N.toSound kn pl kp (node_chain L i hn) (cl.node hn) (Kn := aggK E n [k] τ)
    fun _ u => mem_append_left _ (mem_append_left _ u)
  have kk := dq_pack.1 (kn.dq (K := aggK E n [k] τ) gk fun _ u => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, .head _, M.words.1 _ u⟩)))
  have lv := fun y q => Nat.le_trans (s.nat y q).age (N.toSound.mono (s.nat y q).idx)
  generalize en : (ar n).views.length - dp = n0 at *
  obtain ⟨sts, hs⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := (ents L k).filter (·.2.1 != n0))
    (g := fun y => ((ar n).lift o P y.2.1 n0).map fun l =>
      (List.range y.1.As.length).map fun j => (Step.via (an.word o P, l) [.v (y.1.vpub o P y.2.2 j)] : Stp W)) fun y q => by
    obtain ⟨q, ne⟩ := mem_filter.1 q
    have := ix y q; have : y.2.1 ≠ n0 := by simpa using ne
    rw [Option.isSome_map]; exact lift_some a.spec.anc (by omega) (by omega) (by omega))
  have ag : agg o P (ar n) (.lift dp) [ents L k] = some ((ents L k).map fun y => (y.1, n0, an.word o P), sts.flatten) := by
    simp only [agg, en, e, hs, bind, Option.bind_some, pure]
  have lr := fun (y : Ent W) (q : y ∈ ents L k) l (g : (ar n).lift o P y.2.1 n0 = some l) j ls x =>
    (s.nat y q).known.elim fun _ u => u.2 ▸ lift_true (Au := box) hP a g u.1 e y.1 j ls x
  have cv : ∀ {f}, f ∈ Pack.facts o P (ents L k) → M.embF f ∈ ([k].flatMap (·.tab)).map (·.1) := fun q =>
    map_subset _ (subset_append_left _ _) (s.cov (M.claims _ (mem_map_of_mem q)))
  obtain ⟨k0, g0, p0, c0, s0, d0⟩ := M.agg (ks := [k.pack]) (E.coin τ) ag
  have vi := fun y q l g j => M.via (lr y q l g j [] (vwOf o (fun _ => none) (y.1.vpub o P y.2.2 j))).1
  obtain ⟨tb', r1, r2, r3⟩ := runSteps_via (c := coreX X) (E := E) (w := w) (Kn := aggK E n [k] τ) (held := [])
    (st := sts.flatten.map _) (tab := [k].flatMap (·.tab))
    (fun y q => let ⟨_, r, _⟩ := i.good y (packs_wits (all_one m) y q); Option.isSome_iff_exists.2 ⟨_, r⟩) <|
    (forall_mem_map (f := fun | .own f v => .own (M.embF f) (L.embW v) | .via a l => .via (M.embO a) (l.map M.embF))).2 fun x q => by
      obtain ⟨_, ml, q'⟩ := mem_flatten.1 q
      obtain ⟨y, my, g'⟩ := mapM_mem hs _ ml
      obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
      obtain ⟨j, mj, rfl⟩ := mem_map.1 q'
      have my := (mem_filter.1 my).1
      have lq := a.liftP (kn.cl _) pl hP N.toSound sq rc g (ix y my).2.2 (lv y my)
      exact ⟨_, _, _, rfl, cv ((facts_iff hP).2 ⟨y, my, j, mem_range.1 mj, .inl rfl⟩),
        can_iff.2 fun x u => (dq_cons (Q := (E.knows (aggK E n [k] τ) · = true))).2 ⟨dq_w.2 (lq.2 an e), dq_lw.2 lq.1⟩ x (M.words.2.2.1 _ u),
        can_iff.2 fun x u => (kn.cl _).vfact (kk y my).1 (kk y my).2 j x (M.words.2.2.2 _ u), (vi y my l g j).1,
        (vi y my l g j).2 fun ls x => ⟨_, (lr y my l g j ls x).2⟩⟩
  have src : ∀ y ∈ L.pk k0, ∃ y' ∈ ents L k, (y'.1, n0, an.word o P) = y := fun y q => mem_map.1 (p0.subset q)
  obtain ⟨k', g, rfl, e2, e3⟩ := aggs_of (E := E) (w := w) (t := t) (τ := τ) (ks := [k]) (op := .lift dp) pa g0
    (can_iff.2 (d0 (kn.cl _) (coin0 kn) (forall_mem_singleton.2 (kn.dq (cl.packs k m).1
      fun _ u => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, .head _, u⟩)))) (dq_pack.2 fun y' q' => by
      obtain ⟨y, q, rfl⟩ := src y' q'
      exact ⟨(kk y q).1, a.heldQ sq (mem_of_getElem? e) (by rw [(a.spec.anc.opn _ _ e).1, (ix y q).2.1]; exact lv y q)⟩))) r1
    fun f q0 => by
      rcases mem_append.1 (c0 q0) with q1 | q1; rotate_left
      · exact map_subset _ r2 (map_subset _ (subset_append_left _ _) (s.cov ((Perm.of_eq (append_nil _)).subset q1)))
      obtain ⟨f, q', rfl⟩ := mem_map.1 q1
      obtain ⟨_, q, j, lj, ef⟩ := (facts_iff hP).1 q'
      obtain ⟨y, my, rfl⟩ := src _ q
      rcases ef with rfl | rfl
      · by_cases z : y.2.1 = n0
        · obtain ⟨_, u, v⟩ := (s.nat y my).known
          cases (z ▸ u).symm.trans e
          exact map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inl (by rw [← v])⟩))
        · obtain ⟨_, ml, g'⟩ := mapM_of hs (mem_filter.2 ⟨my, by simpa using z⟩)
          obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
          exact r3 _ _ _ (mem_map_of_mem (mem_flatten.2 ⟨_, ml, mem_map_of_mem (mem_range.2 lj)⟩)) (vi y my l g j).1
      · exact map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inr rfl⟩))
  have pm : ents L k' ~ (bods L k).map (·, n0, an.word o P) := p0.trans (.of_eq (by simp))
  refine ⟨k', g, pm, e2,
    fun y q => (s.coin y q).imp_right (e3 y ((Perm.of_eq (L.txs _)).symm.subset (mem_map_of_mem (f := (·.1)) (pm.symm.subset (mem_map_of_mem q)))) k (.head _)),
    d0 kn.good (kn.atom.2.1 _ _) (forall_mem_singleton.2 (cl.packs k m).1) (dq_pack.2 fun y' q' => ?_), s0⟩
  obtain ⟨y, q, rfl⟩ := src y' q'
  exact ⟨(dq_pack.1 gk y q).1, a.wordQ kn.good pl gq.1 gq.2 (mem_of_getElem? e)⟩
omit M L in
theorem two_le {B : List (Body W)} (h : ∀ y ∈ B, 0 < y.pairs.length) : 2 * B.length ≤ (B.flatMap Body.leaves).length := by
  induction B with
  | nil => simp
  | cons a r ih =>
    have := h a (.head _); have := ih fun y m => h y (.tail _ m)
    simp only [flatMap_cons, length_append, Body.leaves, length_map, length_cons, length_nil] at *; omega
omit M L in
variable (E w) in
/-- the size clause alone: two lifts and a merge give a short pack -/
def Sized : Prop := ∀ t n dp ku kv p1 p2 p3, some ku ∈ w.packs → some kv ∈ w.packs → Aggs E w t n (.lift dp) [ku] w.t p1 →
  Aggs E w t n (.lift dp) [kv] (w.t + 1) p2 → Aggs E w t n .merge [p1, p2] (w.t + 2) p3 →
  slim (c := coreX X) E (X.docPack p3.pack) ((X.packTxs p3.pack).map dBody) = true
omit M in
variable (L) in
/-- a stranger's pack shows its entries in wire order and nothing else -/
def Thin : Prop := ∀ {ch op ks co k st}, X.agg ch op ks co = some (k, st) →
  (X.docPack k).words = (dPackS o P (L.pk k)).words ∧ (X.docPack k).size ≤ 16 + (dPackS o P (L.pk k)).size
omit M L in
theorem dups_one {l : List W} {a} (h : ∀ x ∈ l, x = a) : l.eraseDups.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons b r => rw [eraseDups_cons, filter_eq_nil_iff.2 fun x m => by simp [h x (.tail _ m), h b (.head _)]]; simp
omit M L in
theorem count_S {k : Pack W} (h : ∀ y ∈ k, y.2.1 < 2 ^ 64) : let all := (k.map (·.1)).map dBody; let ws := all.flatMap (·.words)
    (dPackS o P k).words.length = ws.length + 2 * k.length ∧ k.length ≤ ws.length ∧ (dPackS o P k).size + k.length = (all.map (2 + ·.size)).sum + 2 * k.length := by
  show (Doc.list _).words.length = _ ∧ _ ∧ (Doc.list _).size + _ = _
  induction k with
  | nil => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | cons y r ih =>
    have ih := ih fun y m => h y (.tail _ m)
    have : 0 < (dBody y.1).size := Nat.lt_of_lt_of_le (Nat.le_max_left 1 _) (Nat.le_add_right _ _)
    have : 0 < (dBody y.1).words.length := length_pos_of_mem (a := y.1.cmF) (by simp [dBody, Doc.list, Doc.words])
    have e : (Doc.cons (.w (y.1.m o P)) (dEnt y)).size = 3 + (dBody y.1).size := by
      show max 1 1 + (max 1 (dBody y.1).size + (max 1 (Doc.n y.2.1 : Doc W).size + (max 1 1 + 0))) = _
      rw [size_nat (h y (.head _))]; omega
    have e' : (Doc.cons (.w (y.1.m o P)) (dEnt y)).words.length = 2 + (dBody y.1).words.length := by
      simp only [dEnt, Doc.list, Doc.words, length_append, length_cons, length_nil]; omega
    simp only [map_cons, flatMap_cons, length_append, length_cons, sum_cons]
    rw [Doc.list, Doc.size, Doc.words, length_append, e, e']; omega
omit M L in
/-- the words of a pack on one anchor follow from its bodies, but for the anchor -/
theorem new_S (kn : Knows o E Q) {k : Pack W} {a} (on : ∀ y ∈ k, y.2 = a) (g : DQ Q (dPack k)) :
    ∀ x ∈ (dPackS o P k).words, E.knows (((k.map (·.1)).map dBody).flatMap (·.words)) x = true ∨ x = a.2 := by
  refine dq_dl.2 fun y m => ?_
  have b := kn.dq (K := ((k.map (·.1)).map dBody).flatMap (·.words)) (dq_pack.1 g y m).1 fun _ u => mem_flatMap.2 ⟨_, mem_map_of_mem (mem_map_of_mem m), u⟩
  exact dq_cons.2 ⟨dq_w.2 (.inl ((kn.cl _).m (dq_body.1 b).1)), dq_cons.2 ⟨fun x u => .inl (b x u), dq_cons.2 ⟨dq_n, dq_cons.2 ⟨dq_w.2 (.inr (on y m ▸ rfl)), nofun⟩⟩⟩⟩
omit M L in
theorem slim_of {c : Core W} (kn : Knows o E Q) {k : Pack W} {a d} (on : ∀ y ∈ k, y.2 = a) (h : a.1 < 2 ^ 64) (g : DQ Q (dPack k))
    (e : d.words = (dPackS o P k).words) (s : d.size ≤ 16 + (dPackS o P k).size) (b1 : 16 ≤ c.bound.1) (b2 : c.bound.2 = 8) :
    slim (c := c) E d ((k.map (·.1)).map dBody) = true := by
  have := count_S (o := o) (P := P) (k := k) fun y m => on y m ▸ h
  have := dups_one (l := d.words.filter (!E.knows (((k.map (·.1)).map dBody).flatMap (·.words)) ·)) (a := a.2) fun x m =>
    (new_S kn on g x (e ▸ (mem_filter.1 m).1)).resolve_left (by simpa using (mem_filter.1 m).2)
  simp only [slim, Bool.and_eq_true, decide_eq_true_eq, b2, e] at *; omega
/-- GAME agg. Honest packs that are apart mine together; a stranger lifts, merges and cuts them from pruned data. -/
theorem not_agg [Flo P Hs] (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) (cl : Clean Q w)
    (i : Inv E w G) (fr : fair mde w = true) (hn : w.nodes[t]? = some n)
    (sm : Sized E w ∨ Thin L)
    (c : ∀ ku kv, some ku ∈ w.packs → some kv ∈ w.packs → Cx o P (aggC w L N.sc n ku kv)) : winAt E w t n .agg = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨u, v, ku, kv, tu, tv, su, sv, hu, hv, _, ou, ov, ap, h⟩ := agg_read i hn h
  have mu := pack?_mem hu; have mv := pack?_mem hv
  have c := c ku kv mu mv
  have hP := c.ok
  obtain ⟨k, k4⟩ := append_subset.1 (Subset.refl (aggC w L N.sc n ku kv))
  obtain ⟨k, k3⟩ := append_subset.1 k
  obtain ⟨k1, k2⟩ := append_subset.1 k
  have A := at_node L c i k1 hn
  have a := solo_of L c i k1 hn mu ou ((to1 L _ ku).1 ▸ ap.fu :) k2
  have b := solo_of L c i k1 hn mv ov ((to1 L _ kv).1 ▸ ap.fv :) k3
  obtain ⟨dj, z, p⟩ := both L c i k4 ap a b mu ou
  have room := (fair_room hP fr hn).1
  rcases h with h | ⟨tg, dp, hd, h⟩
  · have hk : [u, v].mapM w.pack? = some [ku, kv] := by simp [hu, hv]
    have pm : X.blk ((coreX X).mkBlk n.chain [ku.pack, kv.pack]) ~ [ents L ku, ents L kv] := M.blks _ _
    obtain ⟨tb, st, f⟩ := p.fits (E := E) M hP law A (by omega) ((pm.flatten.map _).trans (.of_eq (by simp)))
      (fun y m => (mem_append.1 (pm.flatten.subset m)).elim (a.nat y) fun q => b.nat y (by simpa using q))
      (by rw [pm.all_eq]; cases q : P.one <;> simp [a.one, b.one, q]) (tab := [ku, kv].flatMap (·.tab)) (oks := [ku, kv].flatMap (·.oks))
      (fun f m => (mem_append.1 ((pm.flatMap_right _).subset m)).elim
        (fun q => map_subset _ (subset_append_left _ _) (a.cov (M.claims _ (mem_map_of_mem q)))) fun q =>
        map_subset _ (fun _ r => mem_append_right _ (mem_append_left _ r)) (b.cov (M.claims _ (mem_map_of_mem (by simpa using q)))))
      (fun y m => (mem_append.1 m).elim (fun q => (a.coin y q).imp_right (mem_append_left _)) fun q =>
        (b.coin y q).imp_right fun r => mem_append_right _ (mem_append_left _ r)) _
    cases h.symm.trans (tryMine_iff.2 ⟨n, _, tb, st, hn, i.mixOk hk (by simp [ou, ov]), hk, f, rfl⟩)
  obtain ⟨j, pa, la⟩ := last_of L hP N.toSound i hn hd
  rw [← A.len] at la
  have s : ArchOk o P Hs (ar n) := archOk hP N.toSound (ch n)
  obtain ⟨an, e⟩ : ∃ an, (ar n).ancs[(ar n).views.length - dp]? = some an :=
    ⟨_, getElem?_eq_getElem (by rw [s.spec.anc.len]; omega)⟩
  have ix : ∀ {k tb}, Sole N (aggC w L N.sc n ku kv) w L n k tb → some k ∈ w.packs → k.hon = true → (∀ j ∈ k.anchor :: k.was, tagAt w j = tagAt w ku.anchor) →
      ∀ y ∈ ents L k, y.2.1 ≤ (ar n).views.length - dp ∧ P.x ((ar n).views.length - dp) = P.x y.2.1 ∧
        P.x (ar n).views.length * P.E ≤ (ar n).views.length - dp := fun {k _} g m o q y my => by
    obtain ⟨_, j, mj, x, _, hx, lx, _⟩ := hon_src L hP N.toSound i ((i.pack k m).hon o) m y my
    obtain ⟨_, kw, _⟩ := (g.nat y my).known
    exact la y.2.1 (s.spec.anc.le kw) (by rw [← q j mj, tagAt, hx, Option.map_some, tag_eq, lx])
      (Nat.le_trans (g.nat y my).age (N.toSound.mono (g.nat y my).idx))
  have iu := ix a mu ou (forall_mem_cons.2 ⟨rfl, fun j m => tg j (.tail _ (mem_append_left _ m))⟩)
  have iv := ix b mv ov (forall_mem_cons.2 ⟨tg _ (.head _), fun j m => tg j (.tail _ (mem_append_right _ m))⟩)
  obtain ⟨p1, a1, f1⟩ := lift_pack M (τ := w.t) hP kn pl kp cl i hn mu a pa e iu
  obtain ⟨p2, a2, f2⟩ := lift_pack M (τ := w.t + 1) hP kn pl kp cl i hn mv b pa e iv
  obtain ⟨p3, a3, f3⟩ := merge_ok (w := w) (n := n) (t := t) (τ := w.t + 2) kn f1 f2
  obtain ⟨p4, a4, f4⟩ := cut_ok (w := w) (n := n) (t := t) (τ := w.t + 3) kn f3 f2 dj
  have nu : ∀ {k as t}, (∀ y ∈ ents L k, BodyOk o P Hs as t y) → (∀ y ∈ ents L k, y.2.1 ≤ (ar n).views.length - dp) →
      as[(ar n).views.length - dp]? = some an → ∀ y ∈ bods L k,
      BodyOk o P Hs as t (y, (ar n).views.length - dp, an.word o P) :=
    fun g l e y m => let ⟨y', q, r⟩ := mem_map.1 m; r ▸ (g y' q).lift (l y' q) e
  have n1 := nu a.nat (fun y m => (iu y m).1) e
  obtain ⟨tb3, st3, g3⟩ := f3.fits (E := E) hP law A (by omega) p
    (fun y m => (mem_append.1 m).elim (n1 y) (nu b.nat (fun y m => (iv y m).1) e y)) _
  obtain ⟨tb4, st4, g4⟩ := f4.fits (E := E) hP law A (by omega) a.pool n1 _
  have tx : ∀ k : PackRec (coreX X), (coreX X).packTxs k.pack = bods L k := fun k => L.txs _
  refine Bool.eq_false_iff.1 h (aggOk_of i hn hu hv ou ov a1 a2 a3 a4 (same_iff.2 ?_) (same_iff.2 ?_) ?_ g3 (same_iff.2 ?_) g4 ap.fv rfl
    fun tb st f => ?_)
  · rw [tx, tx, tx]; exact (f3.bods.map dBody).trans (.of_eq map_append)
  · rw [tx, tx]; exact f4.bods.map dBody
  · obtain sm | sm := sm
    · exact sm _ _ _ _ _ _ _ _ mu mv a1 a2 a3
    have := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2; have := A.len
    obtain ⟨_, _, _, ag, _⟩ := a3
    rw [tx]
    exact slim_of kn (fun y m => (f3.on m).2) (by show _ - dp < _; omega) (fun x u => f3.good x (M.words.1 _ u)) (sm ag).1 (sm ag).2 (Nat.le_add_left _ _) rfl
  · rw [tx, (to1 L _ p3).1]
    exact .of_eq (congrArg (List.map dBody) ((congrArg (fun b : Blk W => b.flatten.map Prod.fst) (to1 L [] p3).2).trans (by simp)))
  · have A' := at_child L c i k1 hn ap.fv (fun y q => mem_wits.2 (.inr (.inl ⟨kv, mv, q⟩))) ((L.mk1 n.chain [] kv.pack).1.symm ▸ k3 :)
    rw [(to1 L _ ku).1] at f
    obtain ⟨⟨_, _, ac, _⟩, ex, _⟩ := f
    have ac := L.like.apply ac
    have nat := ((archOk hP N.toSound _).spec.apply_inv hP N.toSound (A'.st.symm ▸ ac :)).1
    obtain ⟨p5, a5, f5⟩ := cut_ok (w := w) (n := child w n (alone w n kv tv) sv) (t := w.nodes.length) (τ := w.t + 5) kn f3 f2 dj
    obtain ⟨tb5, st5, g5⟩ := f5.fits (E := E) hP law A' room (after_v L c i k1 ap a mu rfl A' nat ex)
      (nu (fun y m => nat y ((in_one L).2 m)) (fun y m => (iu y m).1)
        (((A'.chain.pre hP N.toSound (L.suf (suffix_cons _ _))).2 _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq A.chain.len))).trans e)) _
    exact ⟨p5, tb5, st5, a5, same_iff.2 (by rw [tx, tx]; exact f5.bods.map dBody), g5⟩
theorem no_agg [Flo P Hs] (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) (cl : Clean Q w) (i : Inv E w G)
    (sm : Sized E w ∨ Thin L)
    (c : Cx o P (aggAll w L N.sc)) : win mde E w .agg = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨fr, t, n, hn, h⟩ := win_at h
  refine Bool.eq_false_iff.1 (not_agg M (N := N) law pl kp kn cl i fr hn sm fun ku kv mu mv => ⟨c.nc.mono fun _ m => ?_, c.num, c.ok⟩) h
  exact mem_flatMap.2 ⟨n, mem_of_getElem? hn, mem_flatMap.2 ⟨ku, mem_filterMap.2 ⟨_, mu, rfl⟩,
    mem_flatMap.2 ⟨kv, mem_filterMap.2 ⟨_, mv, rfl⟩, m⟩⟩⟩
end LedgerRules.ChainCircuits.Variants.CoreGames
