import LedgerRules.ProfileAggGame
import LedgerRules.WireOrderAgg
import LedgerRules.NodeGames
import LedgerRules.AggregationGame
/-! Game agg for the node, all clauses but size (with a door on stamps and an order on blocks): what honest strangers
    lift, merge and cut passes the door. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.PartlessAgg
open Safe List
open Safe.X (Ext coreX)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Safe.X.Ext o P Hs} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (coreX X)} {G : Ghost (coreX X)} {n : Node (coreX X)} {t : Nat} {law : Law o P Hs}
variable {Q : W → Prop} (L : Lv X)
/-- what a core like the design owes the stranger -/
structure La where
  embF : Fact W → X.Fact
  embO : W × LWit W U Bool → X.Op
  ex : Option Nat
  dr : Pack W → Prop
  em : Prop
  ne : ∀ {k}, dr k → em → k ≠ []
  app : ∀ {ch ks s b s'}, b = X.mkBlk ch ks → (∀ k ∈ ks, dr (L.pk k)) → ((X.blk b).flatten.map (·.1.m o P)).Nodup → apply o P Hs s (X.blk b) = .ok s' → X.apply s b = some (s', ((X.blk b).flatMap (Pack.facts o P)).map embF, [])
  blks : ∀ ch ks, X.blk (X.mkBlk ch ks) ~ ks.map L.pk
  claims : ∀ k, dr (L.pk k) → ((L.pk k).facts o P).map embF ⊆ (X.claims k).1
  agg : ∀ {ch op ks y} co, agg o P (arch o P Hs (X.chs ch)) op (ks.map L.pk) = some y → (em → y.1 ≠ []) → ∃ k, dr (L.pk k) ∧
    X.agg ch op ks co = some (k, y.2.map fun | .own f v => .own (embF f) (L.embW v) | .via a l => .via (embO a) (l.map embF)) ∧ L.pk k ~ y.1 ∧
    (X.claims k).1 ⊆ ((L.pk k).facts o P).map embF ++ ks.flatMap (X.claims · |>.1) ∧
    (∀ e ∈ ex, (X.docPack k).size ≤ 1 + (dPack (L.pk k)).size + e * (L.pk k).length) ∧
    ∀ {Q}, Closed o Q → Q (co 0) → (∀ k ∈ ks, DQ Q (X.docPack k)) → DQ Q (dPack (L.pk k)) → DQ Q (X.docPack k)
  words : (∀ k, (dPack (L.pk k)).words ⊆ (X.docPack k).words) ∧ (∀ b, (dl dPack (X.blk b)).words ⊆ (X.docBlk b).words) ∧
    (∀ a, (X.docOp (embO a)).words ⊆ ((core o P Hs X.low).docOp a).words) ∧ ∀ f, (X.docFact (embF f)).words ⊆ (dFact f).words
  via : ∀ {a x y}, postF o P a [.v x] = some (.v y) → X.postF (embO a) [embF (.v x)] = some (embF (.v y)) ∧
    ((∀ ls v, ∃ u, post o P a [(.v x, .v ls v)] = some (.v y, u) ∧ R o P Hs box (.v y) u = R o P Hs box (.v x) (.v ls v)) →
      ∀ v, (X.R (embF (.v x)) v).isSome = true → ∃ u, X.post (embO a) [(embF (.v x), v)] = some (embF (.v y), u) ∧ X.R (embF (.v y)) u = X.R (embF (.v x)) v)
include L
variable {L} (M : La L)
variable (Q) in
/-- pack k holds the bodies B, all on anchor a, with proofs, approvals and well-formed words -/
structure Flat (k : PackRec (coreX X)) (B : List (Body W)) (a : Nat × W) : Prop where
  perm : ents L k ~ B.map (·, a)
  cov : k.tab.map (·.1) = (X.claims k.pack).1
  coin : ∀ y ∈ B, y.coin % 2 = 0 ∨ y.m o P ∈ k.oks
  dr : M.dr (ents L k)
  good : DQ Q (X.docPack k.pack)
  size : ∀ e ∈ M.ex, (X.docPack k.pack).size ≤ 1 + (dPack (ents L k)).size + e * (ents L k).length
variable {M}
theorem Flat.bods {k : PackRec (coreX X)} {B a} (h : Flat Q M k B a) : bods L k ~ B := by simpa [Function.comp_def] using h.perm.map (·.1)
theorem Flat.on {k : PackRec (coreX X)} {B a} (h : Flat Q M k B a) {y} (m : y ∈ ents L k) : y.1 ∈ B ∧ y.2 = a :=
  let ⟨_, q, e⟩ := mem_map.1 (h.perm.subset m); e ▸ ⟨q, rfl⟩
theorem Flat.ne {k : PackRec (coreX X)} {B a} (h : Flat Q M k B a) (e : M.em) : B ≠ [] := fun z => M.ne h.dr e (by subst z; exact h.perm.eq_nil)
omit L in
theorem not_apart (c : Cx o P D) {Sg z z'} (h : BOk box N Sg D z) (h' : BOk box N Sg D z') (e : z.b.m o P = z'.b.m o P) : ¬ Apart o P z z' := fun a => by
  obtain ⟨_, g, _, _, m⟩ := h.rho c (h.cells c).1
  rcases mem_append.1 m with m | m
  · obtain ⟨y, my, _⟩ := mem_map.1 m
    exact a.1 _ (mem_map_of_mem my) ((c.same_id c h h' e).2.1 ▸ mem_map_of_mem my)
  · unfold WB.us at m; split at m
    · cases m
    · exact a.2.elim ‹_› (· (congrArg Hd.coin (c.same_id c h h' e).1).symm)
variable (M) in
theorem pfits (c : Cx o P D) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {B z} (h : Pool N D w n B z)
    {l ks b} (eb : b = (coreX X).mkBlk l ks) (dr : ∀ k ∈ ks, M.dr (L.pk k)) (p : (X.blk b).flatten.map (·.1) ~ B) (nat : ∀ y ∈ (X.blk b).flatten, BodyOk o P Hs (ar n).ancs (ar n).views.length y)
    (one : (!P.one || (X.blk b).all Pack.one) = true) {tab : Tab (coreX X)} (cv : ∀ f ∈ (X.blk b).flatMap (Pack.facts o P), M.embF f ∈ tab.map (·.1))
    {oks} (co : ∀ y ∈ B, y.coin % 2 = 0 ∨ y.m o P ∈ oks) (cs) : ∃ tb st, LedgerRules.Fits E w n b tab tb st cs oks := by
  have ap := (p.pairwise_iff Apart.symm).2 h.ap
  have hP := c.ok
  have nd : ((X.blk b).flatten.map (·.1.m o P)).Nodup := pairwise_map.2 ((pairwise_map.1 ap).imp_of_mem fun m m' r e =>
    let ⟨_, u⟩ := h.rd _ (p.subset (mem_map_of_mem m)); let ⟨_, u'⟩ := h.rd _ (p.subset (mem_map_of_mem m'))
    not_apart c u.ok u'.ok (by rw [u.body, u'.body]; exact e) r)
  obtain ⟨s, a⟩ := (archOk hP N.toSound (ch n)).accepts (ms := []) hP law A.guard (fun y => z y.1)
    (fun y m => let ⟨_, r⟩ := h.rd _ (p.subset (mem_map_of_mem m)); { r with nat := nat y m }) ((pairwise_map (f := fun y : Ent W => y.1)).1 ap) (A.len ▸ room)
    (by have := (p.flatMap_right Body.leaves).length_eq; have := h.fit; simp only [Blk.leaves, append_nil, flatMap_map] at *; omega) one
  obtain ⟨tb, re⟩ := restrict_of (tab := tab) (forall_mem_map.2 fun f m => look_mem (cv f m))
  refine ⟨tb, s, ⟨_, [], M.app eb dr nd (A.st ▸ a), re, nofun⟩, ext_all (fun x m => ?_) (pairwise_map.2 (ap.imp_of_mem fun {y y'} m m' r => ?_)),
    all_eq_true.2 fun y m => Bool.or_eq_true_iff.2 ((co y (p.subset m)).imp beq_iff_eq.2 contains_iff_mem.2)⟩
  · obtain ⟨y, my, rfl⟩ := mem_map.1 m; exact h.ext y (p.subset my)
  · obtain ⟨_, u⟩ := h.rd _ (p.subset m); obtain ⟨_, u'⟩ := h.rd _ (p.subset m')
    have := r.2; rw [u.body, u'.body] at this; exact this
theorem Flat.fits (c : Cx o P D) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {k B a z} (h : Flat Q M k B a)
    (p : Pool N D w n B z) (nat : ∀ b ∈ B, BodyOk o P Hs (ar n).ancs (ar n).views.length (b, a)) (cs) :
    ∃ tb st, LedgerRules.Fits E w n ((coreX X).mkBlk n.chain [k.pack]) k.tab tb st cs k.oks := by
  have e := (to1 L [] k).2
  rw [(to1 L _ k).1]
  exact pfits M c law A room p (b := blk1 k) rfl (forall_mem_singleton.2 h.dr) (by rw [e]; simpa using h.bods) (fun y m => by obtain ⟨u, rfl⟩ := h.on ((in_one L).1 m); exact nat _ u)
    (by rw [e]; simp [one_of fun y m => (h.on m).2]) (fun f m => (Perm.of_eq h.cov).symm.subset (M.claims _ h.dr (mem_map_of_mem (by rw [e] at m; simpa using m)))) h.coin cs
/-- merge and cut pick entries of their arguments -/
theorem pick_ok (kn : Knows o E Q) {ka kb : PackRec (coreX X)} {A B a op pk C τ} (ha : Flat Q M ka A a) (hb : Flat Q M kb B a)
    (ho : op = .merge ∨ op = .cut) (ag : agg o P (ar n) op [ents L ka, ents L kb] = some (pk, [])) (p : pk ~ C.map (·, a)) (sc : op = .cut → C ⊆ A) (nC : M.em → C ≠ []) :
    ∃ k, Aggs E w t n op [ka, kb] τ k ∧ Flat Q M k C a := by
  obtain ⟨k0, r0, g0, p0, c0, s0, d0⟩ := M.agg (ks := [ka.pack, kb.pack]) (E.coin τ) ag fun e z => nC e (map_eq_nil_iff.1 ((show pk = [] from z) ▸ p).symm.eq_nil)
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
        let ⟨_, m', e⟩ := mem_map.1 m; let ⟨y, my, q⟩ := mem_flatMap.1 m'; let ⟨k, mk, u, _, fl⟩ := sub y my
        ⟨k, mk, e ▸ M.claims _ fl.dr (mem_map_of_mem (mem_flatMap.2 ⟨y, u, q⟩))⟩) fun m => mem_flatMap.1 (show f ∈ [ka, kb].flatMap (X.claims ·.pack |>.1) from m)
      obtain ⟨x, mx, e⟩ := mem_map.1 ((Perm.of_eq (gd k mk).2).symm.subset u)
      exact mem_map.2 ⟨x, mem_flatMap.2 ⟨k, mk, mx⟩, e⟩
  refine ⟨k, g, p0.trans p, e2, fun y m => ?_, r0, doc kn.good (kn.atom.2.1 _ _) fun k m => (gd k m).1, s0⟩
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
    (by simpa using ha.perm.append hb.perm) nofun fun e z => ha.ne e (append_eq_nil_iff.1 z).1
theorem cut_ok (kn : Knows o E Q) {ka kb : PackRec (coreX X)} {A B a τ} (ha : Flat Q M ka (A ++ B) a) (hb : Flat Q M kb B a)
    (dj : ∀ y ∈ B, y ∉ A) (nA : M.em → A ≠ []) : ∃ k, Aggs E w t n .cut [ka, kb] τ k ∧ Flat Q M k A a := by
  refine pick_ok kn ha hb (.inr rfl) rfl ((ha.perm.filter _).trans (.of_eq ?_)) (fun _ => subset_append_left _ _) nA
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
    (hn : w.nodes[t]? = some n) {k tb dp j an τ} (m : some k ∈ w.packs) (s : Sole N D w L n k tb) (dr : M.dr (ents L k)) (pa : n.path[dp]? = some j)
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
    map_subset _ (subset_append_left _ _) (s.cov (M.claims _ dr (mem_map_of_mem q)))
  obtain ⟨k0, r0, g0, p0, c0, s0, d0⟩ := M.agg (ks := [k.pack]) (E.coin τ) ag fun e z => M.ne dr e (map_eq_nil_iff.1 z)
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
    fun y q => (s.coin y q).imp_right (e3 y ((Perm.of_eq (L.txs _)).symm.subset (mem_map_of_mem (f := (·.1)) (pm.symm.subset (mem_map_of_mem q)))) k (.head _)), r0,
    d0 kn.good (kn.atom.2.1 _ _) (forall_mem_singleton.2 (cl.packs k m).1) (dq_pack.2 fun y' q' => ?_), s0⟩
  obtain ⟨y, q, rfl⟩ := src y' q'
  exact ⟨(dq_pack.1 gk y q).1, a.wordQ kn.good pl gq.1 gq.2 (mem_of_getElem? e)⟩
omit M in
variable (Q E w L) in
/-- the size clause sl holds on the merge of the lifts of two honest packs: all entries on one anchor -/
def Meet (sl : X.Pack → List (Doc W) → Bool) : Prop := ∀ {t n dp ku kv p1 p2 p3 a}, w.nodes[t]? = some n → some ku ∈ w.packs → some kv ∈ w.packs → ku.hon = true → kv.hon = true →
  Aggs E w t n (.lift dp) [ku] w.t p1 → Aggs E w t n (.lift dp) [kv] (w.t + 1) p2 → Aggs E w t n .merge [p1, p2] (w.t + 2) p3 →
  (∀ y ∈ ents L p3, y.2 = a) → a.1 < 2 ^ 64 → DQ Q (dPack (ents L p3)) → sl p3.pack ((bods L p3).map dBody) = true
omit M in
theorem Meet.thin (kn : Knows o E Q) (h : Thin L) : Meet E w Q L fun k => slim (c := coreX X) E (X.docPack k) :=
  fun _ _ _ _ _ _ _ ⟨_, _, _, ag, _⟩ a b c => slim_of kn a b c (h ag).1 (h ag).2 (Nat.le_add_left _ _) rfl
/-- GAME agg. Honest packs that are apart mine together; a stranger lifts, merges and cuts them from pruned data. -/
theorem not_agg [Flo P Hs] (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) (cl : Clean Q w)
    (i : Inv E w G) (fr : fair mde w = true) (hn : w.nodes[t]? = some n)
    (hd : ∀ k s r, some k ∈ w.packs → k.hon = true → X.apply s (blk1 k) = some r → M.dr (ents L k))
    {sl} (sm : Meet E w Q L sl)
    (c : ∀ ku kv, some ku ∈ w.packs → some kv ∈ w.packs → Cx o P (aggC w L N.sc n ku kv)) : winAgg (c := coreX X) sl E w t n = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨u, v, ku, kv, tu, tv, su, sv, hu, hv, _, ou, ov, ap, h⟩ := aggG_read i hn h
  have mu := pack?_mem hu; have mv := pack?_mem hv
  have c := c ku kv mu mv
  have hP := c.ok
  obtain ⟨k, k4⟩ := append_subset.1 (Subset.refl (aggC w L N.sc n ku kv))
  obtain ⟨k, k3⟩ := append_subset.1 k
  obtain ⟨k1, k2⟩ := append_subset.1 k
  have A := at_node L c i k1 hn
  have a := solo_of L c i k1 hn mu ou ((to1 L _ ku).1 ▸ ap.fu :) k2
  have b := solo_of L c i k1 hn mv ov ((to1 L _ kv).1 ▸ ap.fv :) k3
  have du := let ⟨_, _, f, _⟩ := ap.fu.app; hd ku _ _ mu ou ((to1 L _ ku).1 ▸ f :)
  have dv := let ⟨_, _, f, _⟩ := ap.fv.app; hd kv _ _ mv ov ((to1 L _ kv).1 ▸ f :)
  obtain ⟨dj, z, p⟩ := both L c i k4 ap a b mu ou
  have room := (fair_room hP fr hn).1
  rcases h with h | ⟨tg, dp, hd, h⟩
  · have hk : [u, v].mapM w.pack? = some [ku, kv] := by simp [hu, hv]
    have pm : X.blk ((coreX X).mkBlk n.chain [ku.pack, kv.pack]) ~ [ents L ku, ents L kv] := M.blks _ _
    obtain ⟨tb, st, f⟩ := pfits (E := E) M c law A (by omega) p rfl (forall_mem_cons.2 ⟨du, forall_mem_singleton.2 dv⟩) ((pm.flatten.map _).trans (.of_eq (by simp)))
      (fun y m => (mem_append.1 (pm.flatten.subset m)).elim (a.nat y) fun q => b.nat y (by simpa using q))
      (by rw [pm.all_eq]; cases q : P.one <;> simp [a.one, b.one, q]) (tab := [ku, kv].flatMap (·.tab)) (oks := [ku, kv].flatMap (·.oks))
      (fun f m => (mem_append.1 ((pm.flatMap_right _).subset m)).elim
        (fun q => map_subset _ (subset_append_left _ _) (a.cov (M.claims _ du (mem_map_of_mem q)))) fun q =>
        map_subset _ (fun _ r => mem_append_right _ (mem_append_left _ r)) (b.cov (M.claims _ dv (mem_map_of_mem (by simpa using q)))))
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
  obtain ⟨p1, a1, f1⟩ := lift_pack M (τ := w.t) hP kn pl kp cl i hn mu a du pa e iu
  obtain ⟨p2, a2, f2⟩ := lift_pack M (τ := w.t + 1) hP kn pl kp cl i hn mv b dv pa e iv
  obtain ⟨p3, a3, f3⟩ := merge_ok (w := w) (n := n) (t := t) (τ := w.t + 2) kn f1 f2
  obtain ⟨p4, a4, f4⟩ := cut_ok (w := w) (n := n) (t := t) (τ := w.t + 3) kn f3 f2 dj f1.ne
  have nu : ∀ {k as t}, (∀ y ∈ ents L k, BodyOk o P Hs as t y) → (∀ y ∈ ents L k, y.2.1 ≤ (ar n).views.length - dp) →
      as[(ar n).views.length - dp]? = some an → ∀ y ∈ bods L k,
      BodyOk o P Hs as t (y, (ar n).views.length - dp, an.word o P) :=
    fun g l e y m => let ⟨y', q, r⟩ := mem_map.1 m; r ▸ (g y' q).lift (l y' q) e
  have n1 := nu a.nat (fun y m => (iu y m).1) e
  obtain ⟨tb3, st3, g3⟩ := f3.fits (E := E) c law A (by omega) p
    (fun y m => (mem_append.1 m).elim (n1 y) (nu b.nat (fun y m => (iv y m).1) e y)) _
  obtain ⟨tb4, st4, g4⟩ := f4.fits (E := E) c law A (by omega) a.pool n1 _
  have tx : ∀ k : PackRec (coreX X), (coreX X).packTxs k.pack = bods L k := fun k => L.txs _
  refine Bool.eq_false_iff.1 h (aggOkG_of i hn hu hv ou ov a1 a2 a3 a4 (same_iff.2 ?_) (same_iff.2 ?_) ?_ g3 (same_iff.2 ?_) g4 ap.fv rfl
    fun tb st f => ?_)
  · rw [tx, tx, tx]; exact (f3.bods.map dBody).trans (.of_eq map_append)
  · rw [tx, tx]; exact f4.bods.map dBody
  · have := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2; have := A.len
    rw [tx]
    exact sm hn mu mv ou ov a1 a2 a3 (fun y m => (f3.on m).2) (by show _ - dp < _; omega) fun x u => f3.good x (M.words.1 _ u)
  · rw [tx, (to1 L _ p3).1]
    exact .of_eq (congrArg (List.map dBody) ((congrArg (fun b : Blk W => b.flatten.map Prod.fst) (to1 L [] p3).2).trans (by simp)))
  · have A' := at_child L c i k1 hn ap.fv (fun y q => mem_wits.2 (.inr (.inl ⟨kv, mv, q⟩))) ((L.mk1 n.chain [] kv.pack).1.symm ▸ k3 :)
    rw [(to1 L _ ku).1] at f
    obtain ⟨⟨_, _, ac, _⟩, ex, _⟩ := f
    have ac := L.like.apply ac
    have nat := ((archOk hP N.toSound _).spec.apply_inv hP N.toSound (A'.st.symm ▸ ac :)).1
    obtain ⟨p5, a5, f5⟩ := cut_ok (w := w) (n := child w n (alone w n kv tv) sv) (t := w.nodes.length) (τ := w.t + 5) kn f3 f2 dj f1.ne
    obtain ⟨tb5, st5, g5⟩ := f5.fits (E := E) c law A' room (after_v L c i k1 ap a mu rfl A' nat ex)
      (nu (fun y m => nat y ((in_one L).2 m)) (fun y m => (iu y m).1)
        (((A'.chain.pre hP N.toSound (L.suf (suffix_cons _ _))).2 _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq A.chain.len))).trans e)) _
    exact ⟨p5, tb5, st5, a5, same_iff.2 (by rw [tx, tx]; exact f5.bods.map dBody), g5⟩
theorem no_agg [Flo P Hs] (law : Law o P Hs) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (kn : Knows o E Q) (cl : Clean Q w) (i : Inv E w G)
    (hd : ∀ k s r, some k ∈ w.packs → k.hon = true → X.apply s (blk1 k) = some r → M.dr (ents L k))
    {sl} (sm : fair mde w = true → Meet E w Q L sl)
    (c : Cx o P (aggAll w L N.sc)) : wonAgg (c := coreX X) sl mde E w = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  obtain ⟨fr, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨n, t⟩, hn, h⟩ := any_eq_true.1 h
  have hn := mem_zipIdx_iff_getElem?.1 hn
  refine Bool.eq_false_iff.1 (not_agg M (N := N) law pl kp kn cl i fr hn hd (sm fr) fun ku kv mu mv => ⟨c.nc.mono fun _ m => ?_, c.num, c.ok⟩) h
  exact mem_flatMap.2 ⟨n, mem_of_getElem? hn, mem_flatMap.2 ⟨ku, mem_filterMap.2 ⟨_, mu, rfl⟩,
    mem_flatMap.2 ⟨kv, mem_filterMap.2 ⟨_, mv, rfl⟩, m⟩⟩⟩
omit M L
open PoolPackProfiles (Up up_sortOn)
open Safe.X (extV appV appV')
variable {em : Bool} {low : W → U} {cap : Option Nat} (tt : StrictTotal o.lt)
theorem rises_of : ∀ {l : List W}, l.Pairwise (o.lt · · = true) → rises o l = true
  | [], _ | [_], _ => rfl
  | _ :: _ :: _, h => Bool.and_eq_true_iff.2 ⟨rel_of_pairwise_cons h (.head _), rises_of h.of_cons⟩
theorem door_of {k : Pack W} (h : Up o.lt (dE o P) k ∧ (em = true → k ≠ [])) : Pack.door o P em k = true :=
  Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (mergeSort_of_pairwise h.1), by have := h.2; cases em <;> simpa using this⟩
include tt
/-- stamps that pass the door, with distinct ids, make a block that passes -/
theorem pass_mk {b : Blk W} (s : Up o.lt (dPackS o P) b) (d : ∀ k ∈ b, Up o.lt (dE o P) k ∧ (em = true → k ≠ []))
    (n : (b.flatten.map (·.1.m o P)).Nodup) : Blk.pass o P em b = true := by
  rw [map_flatten] at n; obtain ⟨n1, n2⟩ := pairwise_flatten.1 n
  have k : ∀ {x y : Ent W}, Doc.cmp o.lt (dE o P x) (dE o P y) ≠ .gt → x.1.m o P ≠ y.1.m o P → o.lt (x.1.m o P) (y.1.m o P) = true :=
    fun h g => ((tt.2.2 _ _).resolve_left g).resolve_right fun e => h (cmp_gt tt e)
  refine Bool.and_eq_true_iff.2 ⟨Bool.or_eq_true_iff.2 (.inr (Bool.and_eq_true_iff.2 ⟨all_eq_true.2 fun x m => rises_of (pairwise_map.2
    (((d x m).1.and (pairwise_map.1 (n1 _ (mem_map_of_mem m)))).imp fun h => k (bne_iff_ne.1 h.1) h.2)),
    rises_of (pairwise_filterMap.2 ((s.and (pairwise_map.1 n2)).imp fun {x y} ⟨h, g⟩ u mu v mv => ?a))⟩)), ?b⟩
  case a =>
    cases x; cases mu; cases y; cases mv; cases mu; cases mv
    exact k (fun e => bne_iff_ne.1 h (congrArg (Ordering.then · _) e)) (g _ (.head _) _ (.head _))
  case b => cases em; rfl; exact all_eq_true.2 fun k m => by simpa using (d k m).2 rfl
def laN : La ((lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)).prof cap) :=
  let M := (laS (o := o) (P := P) (Hs := Hs) (low := low)).prof cap
  { embF := id, embO := id, ex := none, dr k := Up o.lt (dE o P) k ∧ (em = true → k ≠ []), em := em = true, ne h := h.2
    blks := M.blks, words := M.words, via := @M.via
    app e d n h := by
      subst e
      exact (appV' (low := low) (ar := arch o P Hs) (pass_mk tt (up_sortOn tt _ _) (fun _ m =>
        let ⟨k, u, q⟩ := mem_map.1 (mem_sortOn.1 m); q ▸ d k u) n)).trans (M.app h)
    claims k d := (Perm.of_eq ((map_id _).trans (if_pos (door_of d)).symm)).subset
    agg := fun {_ _ _ y} co h n => by
      obtain ⟨k, a, b, _, d⟩ := M.agg co h
      have u : Up o.lt (dE o P) k.1 ∧ (em = true → k.1 ≠ []) := ⟨by
        obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e1
        rw [← (Prod.mk.inj q).1]; exact up_sortOn tt _ _, fun e z => n e ((show k.1 ~ y.1 from b).symm.trans (.of_eq z)).eq_nil⟩
      exact ⟨k, u, a.trans (congrArg (fun l => some (k, l)) (map_congr_left fun s _ => by cases s <;> rfl)), b,
        fun _ m => mem_append_left _ ((Perm.of_eq ((if_pos (door_of u)).trans (map_id _).symm)).subset m), d⟩ }
omit tt
/-- the node loses agg on size only -/
theorem no_aggN [Flo P Hs] {w : World (PrivateDiskNode.cQ o P em Hs low cap)} (ev : EnvOk o E) (law : Law o P Hs) (vp : VirtPub o P) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (kn : Knows o E Q) {ms} (r : run E (World.start _) ms = some w) {sl} (sm : fair mde w = true → Meet E w Q (lvV.prof cap) sl) (c : Cx o P (aggAll w (lvV.prof cap) N.sc)) :
    wonAgg (c := PrivateDiskNode.cQ o P em Hs low cap) sl mde E w = false := have i := run_inv r
  no_agg (laN ev.ord) law pl kp kn (PrivateDiskNode.run_wf kn pl vp c.ok N.toSound r) i (fun k _ _ m h a => ⟨by
    cases (i.pack k m).hon h with
    | plan a =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _⟩ := (i.pack _ m).made _ a
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, _, _, ek, _⟩ := prove_mem (k := y.1) (st := y.2) e
      show Up _ _ k.pack.1
      rw [← (Prod.mk.inj q).1]; exact ek ▸ pairwise_singleton ..
    | agg _ _ _ e =>
      obtain ⟨_, e1, q⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 e1
      show Up _ _ k.pack.1
      rw [← (Prod.mk.inj q).1]; exact up_sortOn ev.ord _ _, fun e z => by
    have p := (congrArg (Blk.pass o P em) ((PrivateDiskNode.mk_one [] k.pack).trans (congrArg ([·]) z))).symm.trans (appV (low := low) (ar := arch o P Hs) a).1
    subst e; cases (Bool.and_eq_true_iff.1 p).2⟩) sm c
end LedgerRules.ChainCircuits.Variants.PartlessAgg
namespace LedgerRules.ChainCircuits.Nd
open Safe
variable {P : Par} {two em : Bool} {d m R : Nat} {cap : Option Nat}
/-- agg on free terms: every clause but size, for hGap; hQuad is agg_butQuad -/
theorem agg_but (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) (mde) {lt a b ms w} (t : StrictTotal lt)
    (r : run (symEnv a b lt) (World.start (node P (hGap P two R) em cap Term (symOps lt))) ms = some w) [Flo P (hGap P two R)] :
    wonAgg (fun _ _ => true) mde (symEnv a b lt) w = false := have ev := envOk_sym t
  Variants.PartlessAgg.no_aggN (N := .plain (hGap_sound _ two hP R (ord_of ev.ord) ev.num hl) (by rw [nv]; rfl)) ev (hGap_law _ two hP R (ord_of ev.ord) ev.num hl)
    (virtPub_empty nv) (hGap_pub two R) (Nat.le_add_right _ _) knows_sym r (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ⟨nc_sym lt _, ev.num, hP⟩
theorem agg_butQuad (h : P.QuadOk two false d m R) (mde) {lt a b ms w} (t : StrictTotal lt)
    (r : run (symEnv a b lt) (World.start (node P (hQuad P two false d m R) em cap Term (symOps lt))) ms = some w) [Flo P (hQuad P two false d m R)] :
    wonAgg (fun _ _ => true) mde (symEnv a b lt) w = false :=
  have ev := envOk_sym t; have ho := ord_of ev.ord; have sp := split_plain (symOps lt) P; have ⟨hl, hm, hw, _⟩ := hQuad_start h.start
  Variants.PartlessAgg.no_aggN (N := slotQuad h ev sp (nc_sym lt [])) ev (hQuad_law _ h.ok hl d m R ho ev.num sp hm hw) (virtPub_empty h.live.vt) (hQuad_pub ..)
    (hQuad_sync (R := R) (d := d) (m := m) h.ok ho hl sp h.wid.2).kept.1 knows_sym r (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ⟨nc_sym lt _, ev.num, h.ok⟩
end LedgerRules.ChainCircuits.Nd
#print axioms LedgerRules.ChainCircuits.Nd.agg_but
#print axioms LedgerRules.ChainCircuits.Nd.agg_butQuad
