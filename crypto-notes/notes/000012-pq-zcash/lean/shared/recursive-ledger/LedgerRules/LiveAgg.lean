import LedgerRules.HonestPackSources
import LedgerRules.LiveDuty
import LedgerRules.RecursiveGames
/-! Game agg: a stranger with pruned data lifts, merges and cuts honest packs; the results mine. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {n : Node c}
theorem ext_sub {hs : List (Head W)} (h : extOk w n hs = true) {x} (m : x ∈ hs) : extOk w n [x] = true := by
  have := all_eq_true.1 h x m
  simp only [extOk, all_cons, all_nil, Bool.and_true, filter_cons, beq_self_eq_true, ite_true, filter_nil, length_singleton]
  split at this <;> simp_all
theorem once_of {α} {f : α → Nat} {l : List α} (p : l.Pairwise fun x y => f x = 0 ∨ f y ≠ f x) {x} (m : x ∈ l) (z : f x ≠ 0) :
    (l.filter (f · == f x)).length = 1 := by
  induction l with
  | nil => cases m
  | cons a r ih =>
    obtain ⟨p1, p2⟩ := pairwise_cons.1 p
    rcases mem_cons.1 m with rfl | m
    · rw [filter_cons_of_pos (by simp), filter_eq_nil_iff.2 fun y q => by simpa using (p1 y q).resolve_left z]; rfl
    · rw [filter_cons_of_neg (by have := p1 x m; simp; omega), ih p2 m]
theorem ext_all {hs : List (Head W)} (h : ∀ x ∈ hs, extOk w n [x] = true)
    (p : hs.Pairwise fun x y => x.ext.coin = 0 ∨ y.ext.coin ≠ x.ext.coin) : extOk w n hs = true := by
  refine all_eq_true.2 fun x m => ?_
  have := all_eq_true.1 (h x m) x (.head _)
  by_cases z : x.ext.coin = 0
  · simpa [z] using this
  · simpa [z, once_of p m z] using this
/-- steps that each derive one statement from a true proof at hand -/
theorem runSteps_via {Kn held} : ∀ {st : Steps c} {tab : Tab c}, (∀ y ∈ tab, (c.R y.1 y.2).isSome = true) →
    (∀ s ∈ st, ∃ op f g, s = .via op [f] ∧ f ∈ tab.map (·.1) ∧ can E Kn (c.docOp op) = true ∧ can E Kn (c.docFact f) = true ∧
      c.postF op [f] = some g ∧ ∀ x, (c.R f x).isSome = true → ∃ y, c.post op [(f, x)] = some (g, y) ∧ c.R g y = c.R f x) →
    ∃ tb, runSteps E w (some Kn) held tab st = some tb ∧ tab ⊆ tb ∧
      ∀ op f g, .via op [f] ∈ st → c.postF op [f] = some g → g ∈ tb.map (·.1)
  | [], tab, _, _ => ⟨tab, rfl, fun _ => id, nofun⟩
  | _ :: r, tab, T, h => by
    obtain ⟨op, f, g, rfl, m, a, b, p, q⟩ := h _ (.head _)
    obtain ⟨z, mz, rfl⟩ := mem_map.1 m
    obtain ⟨x, l⟩ := look_of_mem mz
    have tx := T _ (look_mem l)
    obtain ⟨y, e1, e2⟩ := q x tx
    obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 tx
    obtain ⟨tb, k1, k2, k3⟩ := runSteps_via (Kn := Kn) (held := held) (st := r) (tab := (g, y) :: tab)
      (forall_mem_cons.2 ⟨e2 ▸ tx, T⟩) fun s ms =>
        let ⟨op, f, g, e, m, k⟩ := h s (.tail _ ms); ⟨op, f, g, e, .tail _ m, k⟩
    refine ⟨tb, ?_, fun _ u => k2 (.tail _ u), fun op' f' g' u v => ?_⟩
    · simp only at es
      simp [runSteps, a, b, l, e1, e2, es, p, guard, k1]
    · rcases mem_cons.1 u with u | u
      · cases u; cases p.symm.trans v; exact mem_map_of_mem (f := (·.1)) (k2 (.head _))
      · exact k3 _ _ _ u v
variable (E) in
abbrev aggK (n : Node c) (ks : List (PackRec c)) (τ : Nat) : List W := pruned c n ++ ks.flatMap (fun k => (c.docPack k.pack).words) ++
  (List.range (16 + (ks.map fun k => (c.docPack k.pack).size).sum)).map (E.coin τ)
theorem mem_oksIn {k : c.Pack} {y l} (m : y ∈ c.packTxs k) (h : (c.head y).txid ∈ l) : (c.head y).txid ∈ oksIn k l :=
  mem_filter.2 ⟨h, any_eq_true.2 ⟨y, m, by simp⟩⟩
theorem aggs_of {t τ j : Nat} {ks : List (PackRec c)} {pk st tb} {op : AggOp} (an : (match op with | .lift dp => n.path[dp]? | _ => ks.head?.map (·.anchor)) = some j)
    (ag : c.agg n.chain op (ks.map (·.pack)) (E.coin τ) = some (pk, st)) (kn : can E (aggK E n ks τ) (c.docPack pk) = true)
    (rs : runSteps E w (some (aggK E n ks τ)) [] (ks.flatMap (·.tab)) st = some tb) (cv : ∀ f ∈ (c.claims pk).1, f ∈ tb.map (·.1)) :
    ∃ k, Aggs E w t n op ks τ k ∧ k.pack = pk ∧ k.tab.map (·.1) = (c.claims pk).1 ∧
      ∀ y ∈ c.packTxs k.pack, ∀ k' ∈ (if op == .merge then ks else ks.take 1), (c.head y).txid ∈ k'.oks → (c.head y).txid ∈ k.oks :=
  let ⟨cl, re⟩ := restrict_of fun f m => let ⟨_, q, e⟩ := mem_map.1 (cv f m); e ▸ look_of_mem q
  ⟨⟨pk, cl, none, t, j, _, _, _, ((ks.find? fun x => c.docPack x.pack == c.docPack pk).map (·.rel)).getD τ⟩,
    ⟨st, tb, by cases op <;> exact an, ag, kn, rs, re, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, restrict_fst re,
    fun _ m k' u v => mem_oksIn m (mem_flatMap.2 ⟨k', u, v⟩)⟩
theorem planAt_of {r x} {y : Exec c} (h : w.plan? r = some x) (e : x.id = some y.head.txid) : ∃ x', planAt w y = some x' := by
  unfold planAt
  cases q : planOf w y.head.txid with
  | none => have := findIdx?_eq_none_iff.1 q _ (mem_of_getElem? (Option.join_eq_some_iff.1 h)); simp [e] at this
  | some j => exact let ⟨x', g, _⟩ := planOf_some q; ⟨x', g⟩
end
namespace ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs} {Q : W → Prop}

theorem Apart.symm {z z' : WB W} (h : Apart o P z z') : Apart o P z' z :=
  ⟨fun m a b => h.1 m b a, by have := h.2; omega⟩
/-- a body has a root, so it is not apart from itself -/
theorem not_apart (c : Cx o P D) {Sg z z'} (h : BOk box N Sg D z) (h' : BOk box N Sg D z') (e : z.b = z'.b) : ¬ Apart o P z z' := fun a => by
  obtain ⟨_, g, _, _, m⟩ := h.rho c (h.cells c).1
  rcases mem_append.1 m with m | m
  · obtain ⟨y, my, _⟩ := mem_map.1 m
    exact a.1 _ (mem_map_of_mem my) ((c.same_id c h h' (by rw [e])).2.1 ▸ mem_map_of_mem my)
  · unfold WB.us at m; split at m
    · cases m
    · exact a.2.elim ‹_› (· (by rw [e]))
variable (N D w) in
/-- bodies L with witnesses z may stand together in a block above n -/
structure Pool (n : Node (core o P Hs low)) (L : List (Body W)) (z : Body W → WB W) : Prop where
  rd : ∀ b ∈ L, ∃ a, Ready box (ar n) N D (spentAt n) (usedAt n) (b, a) (z b)
  ap : L.Pairwise fun b b' => Apart o P (z b) (z b')
  ext : ∀ b ∈ L, extOk w n [(core o P Hs low).head b] = true
  fit : (L.flatMap Body.leaves).length ≤ P.room
theorem Pool.fits (hP : P.Ok) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {L z} (h : Pool N D w n L z)
    {b : Blk W} (p : b.flatten.map (·.1) ~ L) (nat : ∀ y ∈ b.flatten, BodyOk o P Hs (ar n).ancs (ar n).views.length y)
    (one : (!P.one || b.all Pack.one) = true) {tab : Tab (core o P Hs low)} (cv : ∀ f ∈ b.flatMap (Pack.facts o P), f ∈ tab.map (·.1))
    {oks} (co : ∀ y ∈ L, y.coin % 2 = 0 ∨ y.m o P ∈ oks) (cs) : ∃ tb st, LedgerRules.Fits E w n b tab tb st cs oks := by
  have ap := (p.pairwise_iff Apart.symm).2 h.ap
  obtain ⟨s, a⟩ := (archOk hP N.toSound n.chain).accepts (ms := []) hP law A.guard (fun y => z y.1)
    (fun y m => let ⟨_, r⟩ := h.rd _ (p.subset (mem_map_of_mem m)); { r with nat := nat y m }) ((pairwise_map (f := fun y : Ent W => y.1)).1 ap) (A.len ▸ room)
    (by have := (p.flatMap_right Body.leaves).length_eq; have := h.fit; simp only [Blk.leaves, append_nil, flatMap_map] at *; omega) one
  obtain ⟨tb, re⟩ := restrict_of (tab := tab) fun f m => let ⟨_, q, e⟩ := mem_map.1 (cv f m); e ▸ look_of_mem q
  refine ⟨tb, s, fits_iff.2 ⟨A.st ▸ a, re, ext_all (fun x m => ?_) (pairwise_map.2 (ap.imp_of_mem fun {y y'} m m' r => ?_)),
    all_eq_true.2 fun y m => Bool.or_eq_true_iff.2 ((co y (p.subset m)).imp beq_iff_eq.2 contains_iff_mem.2)⟩⟩
  · obtain ⟨y, my, rfl⟩ := mem_map.1 m; exact h.ext y (p.subset my)
  · obtain ⟨_, u⟩ := h.rd _ (p.subset m); obtain ⟨_, u'⟩ := h.rd _ (p.subset m')
    have := r.2; rw [u.body, u'.body] at this; exact this
abbrev bods (k : PackRec (core o P Hs low)) : List (Body W) := (ents k).map (·.1)
theorem in_one {k : PackRec (core o P Hs low)} {y} : y ∈ flatten [ents k] ↔ y ∈ ents k := by simp
variable (N D E w) in
/-- what is known of a pack that mines alone above n -/
structure Sole (n : Node (core o P Hs low)) (k : PackRec (core o P Hs low)) (tb : Tab (core o P Hs low)) : Prop where
  pool : Pool N D w n (bods k) (zIn [ents k] tb (ar n).views.length)
  nat : ∀ y ∈ ents k, BodyOk o P Hs (ar n).ancs (ar n).views.length y
  mv : ∀ b ∈ bods k, moves o P [ents k] (LedgerRules.look tb) b = (zIn [ents k] tb (ar n).views.length b).mv o P
  one : P.one = true → Pack.one (ents k) = true
  cov : ∀ f ∈ Pack.facts o P (ents k), f ∈ k.tab.map (·.1)
  coin : ∀ y ∈ bods k, y.coin % 2 = 0 ∨ y.m o P ∈ k.oks
theorem solo_of (c : Cx o P D) (i : Inv E w G) (k1 : baseC N.sc w ⊆ D) (hn : w.nodes[t]? = some n)
    {k tb st cs} (m : some k ∈ w.packs) (h : k.hon = true) (f : LedgerRules.Fits E w n [k.pack] k.tab tb st cs k.oks)
    (k2 : chainC N.sc ([k.pack] :: n.chain) ⊆ D) : Sole N D w n k tb := by
  obtain ⟨rd, ap, fit, one⟩ := fits_ready' c i k1 hn (b := [ents k]) (hon_plain c i k1 m h) f (fun y q => mem_wits.2 (.inr (.inl ⟨k, m, q⟩))) k2
  obtain ⟨_, _, ex, co⟩ := fits_iff.1 f
  have up : ∀ {p : Body W → Prop}, (∀ y ∈ flatten [ents k], p y.1) → ∀ b ∈ bods k, p b := fun h b q =>
    let ⟨y, my, e⟩ := mem_map.1 q; e ▸ h y (in_one.2 my)
  refine ⟨⟨up fun y q => ⟨_, (rd y q).1⟩, pairwise_map.2 (by simpa using ap), up fun y q => ext_sub ex (mem_map_of_mem (mem_map_of_mem q)),
    by simpa [Blk.leaves, flatMap_map] using fit⟩, fun y q => (rd y (in_one.2 q)).1.nat, up fun y q => (rd y q).2,
    fun q => by simpa [q] using one, fun f q => (i.pack k m).cov.1 ▸ q, up fun y q => ?_⟩
  exact (Bool.or_eq_true_iff.1 (all_eq_true.1 co _ (mem_map_of_mem q))).imp beq_iff_eq.1 contains_iff_mem.1
theorem sign_txid {Au chk sd q y} (h : sign o P Au chk sd q = some y) : y.1.txid = q.hd.m o P := by
  unfold sign at h; split at h <;> cases h; rfl
/-- a plan on the id of a body has its coin, and at least its actions -/
theorem plan_hd (c : Cx o P D) (i : Inv E w G) (k : w.planL.flatMap (fun x => mC o (Plan.q x.1.plan).hd) ⊆ D) {y x} {b : Body W}
    (h : planAt w y = some x) (e : y.head.txid = b.m o P) (hd : hdC o b.toHd ⊆ D) (s : b.short = true) :
    x.req.ext.coin = b.coin ∧ b.n.toNat ≤ x.req.ins.length + x.req.outs.length := by
  obtain ⟨r, g, id⟩ := planAt_some h
  obtain ⟨_, _, _, po⟩ := i.plan r x g
  obtain ⟨_, Dp, ss, sg, tx⟩ := po.of_id id
  obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built c.ok i g
  have q := c.hd (fun _ m => k (mem_flatMap.2 ⟨_, mem_planL.2 g, m⟩)) (mC_sub hd) (B.ok.short c.ok) s ((sign_txid sg).symm.trans (tx.trans e))
  exact ⟨B.hd.2.2.1.symm.trans (congrArg Hd.coin q), (congrArg (·.n.toNat) q).symm ▸ Nat.le_trans (Nat.le_of_eq B.ok.n.1) B.size.1⟩
theorem sum_plans {α β γ} {L : List α} {g : α → β} {p : β → Option γ} {f : γ → Nat} {s : α → List W}
    (h : ∀ b ∈ L, ∃ r, p (g b) = some r ∧ (s b).length ≤ f r) : (L.flatMap s).length ≤ (((L.map g).filterMap p).map f).sum := by
  induction L with
  | nil => simp
  | cons a r ih =>
    obtain ⟨x, e, l⟩ := h a (.head _)
    have := ih fun b m => h b (.tail _ m)
    simp only [flatMap_cons, length_append, map_cons, filterMap_cons, e, sum_cons]; omega
variable (w) in
/-- the calls of both blocks and of the ids of plans -/
def aggC (S : SC o P Hs) (n : Node (core o P Hs low)) (ku kv : PackRec (core o P Hs low)) : List (Safe.Call W) :=
  baseC S w ++ chainC S ([ku.pack] :: n.chain) ++ chainC S ([kv.pack] :: n.chain) ++ w.planL.flatMap fun x => mC o (Plan.q x.1.plan).hd

theorem facts_iff (hP : P.Ok) {k : Pack W} {f} : f ∈ k.facts o P ↔
    ∃ y ∈ k, ∃ j < y.1.As.length, f = .v (y.1.vpub o P y.2.2 j) ∨ f = .s (y.1.spub o P j) := by
  simp [Pack.facts, Body.facts, hP.on]
theorem mapM_of {α β : Type} {f : α → Option β} {l : List α} {r} (h : l.mapM f = some r) {a} (m : a ∈ l) : ∃ b ∈ r, f a = some b := by
  obtain ⟨e, g⟩ := mapM_idx h
  obtain ⟨k, hk⟩ := getElem?_of_mem m
  have q := getElem?_eq_getElem (show k < r.length from e ▸ (List.getElem?_eq_some_iff.1 hk).1)
  obtain ⟨a', u, v⟩ := g k _ q
  cases hk.symm.trans u; exact ⟨_, mem_of_getElem? q, v⟩
variable (Q) in
/-- pack k holds the bodies L, all on anchor a, with proofs, approvals and well-formed words -/
structure Flat (k : PackRec (core o P Hs low)) (L : List (Body W)) (a : Nat × W) : Prop where
  perm : ents k ~ L.map (·, a)
  cov : k.tab.map (·.1) = Pack.facts o P (ents k)
  coin : ∀ y ∈ L, y.coin % 2 = 0 ∨ y.m o P ∈ k.oks
  good : DQ Q (dPack k.pack)
theorem Flat.bods {k : PackRec (core o P Hs low)} {L a} (h : Flat Q k L a) : bods k ~ L := by simpa [Function.comp_def] using h.perm.map (·.1)
theorem one_of {k : Pack W} {a} (h : ∀ y ∈ k, y.2 = a) : Pack.one k = true := by
  cases k with
  | nil => rfl
  | cons b r => exact all_eq_true.2 fun y m => by simp [h y m, h b (.head _)]
theorem Flat.on {k : PackRec (core o P Hs low)} {L a} (h : Flat Q k L a) {y} (m : y ∈ ents k) : y.1 ∈ L ∧ y.2 = a :=
  let ⟨_, q, e⟩ := mem_map.1 (h.perm.subset m); e ▸ ⟨q, rfl⟩
theorem Flat.fits (hP : P.Ok) (law : Law o P Hs) (A : NodeAt N D n) (room : n.chain.length + 1 < 2 ^ P.dH) {k L a z} (h : Flat Q k L a)
    (p : Pool N D w n L z) (nat : ∀ b ∈ L, BodyOk o P Hs (ar n).ancs (ar n).views.length (b, a)) (cs) :
    ∃ tb st, LedgerRules.Fits E w n [k.pack] k.tab tb st cs k.oks :=
  p.fits hP law A room (b := [ents k]) (by simpa using h.bods) (fun y m => by obtain ⟨u, rfl⟩ := h.on (in_one.1 m); exact nat _ u)
    (by simp [one_of fun y m => (h.on m).2]) (fun f m => h.cov ▸ by simpa using m) h.coin cs
/-- merge and cut pick entries of their arguments -/
theorem pick_ok (kn : Knows o E Q) {ka kb : PackRec (core o P Hs low)} {La Lb a op pk L τ} (ha : Flat Q ka La a) (hb : Flat Q kb Lb a)
    (ho : op = .merge ∨ op = .cut) (ag : agg o P (ar n) op [ents ka, ents kb] = some (pk, [])) (p : pk ~ L.map (·, a)) (sc : op = .cut → L ⊆ La) :
    ∃ k, Aggs E w t n op [ka, kb] τ k ∧ Flat Q k L a := by
  have sub : ∀ y ∈ Doc.sortOn o.lt (kS o P) pk, ∃ k ∈ [ka, kb], y ∈ ents k ∧ ∃ L', Flat Q k L' a := fun y m => by
    obtain ⟨y', m', _, rfl | ⟨_, _, e, _⟩⟩ := agg_inv ag y (mem_sortOn.1 m)
    · rcases mem_append.1 m' with q | q
      · exact ⟨ka, .head _, q, _, ha⟩
      · exact ⟨kb, .tail _ (.head _), in_one.1 q, _, hb⟩
    · rcases ho with rfl | rfl <;> cases e
  obtain ⟨k, g, e1, e2, e3⟩ := aggs_of (E := E) (w := w) (n := n) (t := t) (τ := τ) (j := ka.anchor) (ks := [ka, kb]) (op := op)
    (by rcases ho with rfl | rfl <;> rfl) (congrArg (Option.map _) ag)
    (can_iff.2 (dq_pack.2 fun y m => let ⟨k, mk, q, _, f⟩ := sub y m
      dq_pack.1 (kn.dq f.good fun _ u => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, mk, u⟩))) y q)) rfl
    fun f m => by
      obtain ⟨y, my, q⟩ := mem_flatMap.1 m
      obtain ⟨k, mk, u, _, fl⟩ := sub y my
      obtain ⟨x, mx, rfl⟩ := mem_map.1 (fl.cov ▸ mem_flatMap.2 ⟨y, u, q⟩ : f ∈ k.tab.map (·.1))
      exact mem_map_of_mem (mem_flatMap.2 ⟨k, mk, mx⟩)
  have pm : ents k ~ L.map (·, a) := (Perm.of_eq e1).trans ((mergeSort_perm _ _).trans p)
  refine ⟨k, g, pm, e2.trans (congrArg (Pack.facts o P) e1.symm), fun y m => ?_, dq_pack.2 fun y m => ?_⟩
  · have ty := e3 y (mem_map_of_mem (f := (·.1)) (pm.symm.subset (mem_map_of_mem m)))
    rcases ho with rfl | rfl
    · obtain ⟨k', mk, u, _, fl⟩ := sub _ (mem_sortOn.2 (p.symm.subset (mem_map_of_mem m)))
      exact (fl.coin _ (fl.on u).1).imp_right (ty k' mk)
    · exact (ha.coin _ (sc rfl m)).imp_right (ty ka (.head _))
  · obtain ⟨k', _, u, _, fl⟩ := sub y ((Perm.of_eq e1).subset m)
    exact dq_pack.1 fl.good y u
theorem merge_ok (kn : Knows o E Q) {ka kb : PackRec (core o P Hs low)} {La Lb a τ} (ha : Flat Q ka La a) (hb : Flat Q kb Lb a) :
    ∃ k, Aggs E w t n .merge [ka, kb] τ k ∧ Flat Q k (La ++ Lb) a :=
  pick_ok kn ha hb (.inl rfl) (pk := flatten [ents ka, ents kb])
    (if_pos (Bool.or_eq_true_iff.2 (.inr (one_of fun y m => (mem_append.1 m).elim (fun q => (ha.on q).2) fun q => (hb.on (in_one.1 q)).2))))
    (by simpa using ha.perm.append hb.perm) nofun
theorem cut_ok (kn : Knows o E Q) {ka kb : PackRec (core o P Hs low)} {La Lb a τ} (ha : Flat Q ka (La ++ Lb) a) (hb : Flat Q kb Lb a)
    (dj : ∀ y ∈ Lb, y ∉ La) : ∃ k, Aggs E w t n .cut [ka, kb] τ k ∧ Flat Q k La a := by
  refine pick_ok kn ha hb (.inr rfl) rfl ((ha.perm.filter _).trans (.of_eq ?_)) fun _ => subset_append_left _ _
  have e : ∀ y : Body W, (flatten [ents kb]).any (·.1 == y) = true ↔ y ∈ Lb := fun y => by
    rw [← hb.bods.mem_iff]; simp
  rw [map_append, filter_append, filter_eq_self.2, filter_eq_nil_iff.2, append_nil] <;> intro y m <;>
    obtain ⟨b, q, rfl⟩ := mem_map.1 m
  · simp only [(e b).2 q]; nofun
  · simpa only [Bool.not_eq_true', ← Bool.not_eq_true, e] using (dj b · q)
/-- what a pruned node holds: the state, and the leaves of the tip's index -/
theorem pruned_known (hP : P.Ok) (S : Sound o P Hs) (kn : Knows o E Q) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept)
    (ch : Chain o P Hs n.chain n.st) (g : ClChain Q n.chain) {Kn} (s : pruned _ n ⊆ Kn) :
    AllQ (E.knows Kn · = true) (dSt Hs.doc (ar n).st).words ∧
    ∀ l ∈ (ar n).leaves.drop (P.x (ar n).views.length * P.E), AllQ (E.knows Kn · = true) l := by
  refine ⟨kn.dq ((archOk hP S n.chain).stQ kn.good pl (archQ g).1 (archQ g).2) fun _ m => s (mem_append_left _ (ch.arch.1 ▸ m)),
    ch.recentQ (fun b m => kn.dq (g b (mem_of_mem_take m)) fun _ u => s (mem_append_right _ (mem_flatMap.2 ⟨b, m, u⟩)))
      (Nat.mul_le_mul_right _ ?_)⟩
  show (n.chain.length - 1) / P.E + 1 - Hs.kept ≤ P.x (ar n).views.length
  have l : (ar n).views.length = n.chain.length := ch.len
  rw [l]
  generalize n.chain.length = k
  cases k with
  | zero => simp; omega
  | succ k => have := P.x_born hP (Nat.lt_succ_self k); simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at *; omega
/-- In the game: a pack of one index is lifted to the last anchor of that index, from pruned data -/
theorem lift_pack (hP : P.Ok) (kn : Knows o E Q) (pl : PubLaw o P Hs) (kp : 2 ≤ Hs.kept) (cl : Clean Q w) (i : Inv E w G)
    (hn : w.nodes[t]? = some n) {k tb dp j an τ} (m : some k ∈ w.packs) (s : Sole N D w n k tb) (pa : n.path[dp]? = some j)
    (e : (ar n).ancs[(ar n).views.length - dp]? = some an)
    (ix : ∀ y ∈ ents k, y.2.1 ≤ (ar n).views.length - dp ∧ P.x ((ar n).views.length - dp) = P.x y.2.1 ∧
      P.x (ar n).views.length * P.E ≤ (ar n).views.length - dp) :
    ∃ k', Aggs E w t n (.lift dp) [k] τ k' ∧ Flat Q k' (bods k) ((ar n).views.length - dp, an.word o P) := by
  have a : ArchOk o P Hs (ar n) := archOk hP N.toSound n.chain
  have gq := archQ (o := o) (P := P) (Hs := Hs) (cl.node hn)
  have gk : DQ Q (dPack (ents k)) := (cl.packs k m).1
  obtain ⟨sq, rc⟩ := pruned_known hP N.toSound kn pl kp (node_chain i hn) (cl.node hn) (Kn := aggK E n [k] τ)
    fun _ u => mem_append_left _ (mem_append_left _ u)
  have kk := dq_pack.1 (kn.dq (K := aggK E n [k] τ) gk fun _ u => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, .head _, u⟩)))
  have lv := fun y q => Nat.le_trans (s.nat y q).age (N.toSound.mono (s.nat y q).idx)
  generalize en : (ar n).views.length - dp = n0 at *
  obtain ⟨sts, hs⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := (ents k).filter (·.2.1 != n0))
    (g := fun y => ((ar n).lift o P y.2.1 n0).map fun l =>
      (List.range y.1.As.length).map fun j => (Step.via (an.word o P, l) [.v (y.1.vpub o P y.2.2 j)] : Stp W)) fun y q => by
    obtain ⟨q, ne⟩ := mem_filter.1 q
    have := ix y q; have : y.2.1 ≠ n0 := by simpa using ne
    rw [Option.isSome_map]; exact lift_some a.spec.anc (by omega) (by omega) (by omega))
  have ag : agg o P (ar n) (.lift dp) [ents k] = some ((ents k).map fun y => (y.1, n0, an.word o P), sts.flatten) := by
    simp only [agg, en, e, hs, bind, Option.bind_some, pure]
  have lr := fun (y : Ent W) (q : y ∈ ents k) l (g : (ar n).lift o P y.2.1 n0 = some l) j ls x =>
    (s.nat y q).known.elim fun _ u => u.2 ▸ lift_true (Au := box) hP a g u.1 e y.1 j ls x
  have cv : ∀ {f}, f ∈ Pack.facts o P (ents k) → f ∈ ([k].flatMap (·.tab)).map (·.1) := fun q => by simpa using s.cov _ q
  obtain ⟨tb', r1, r2, r3⟩ := runSteps_via (c := core o P Hs low) (E := E) (w := w) (Kn := aggK E n [k] τ) (held := [])
    (st := sts.flatten) (tab := [k].flatMap (·.tab))
    (fun y q => let ⟨_, r, _⟩ := i.good y (packs_wits (all_one m) y q); Option.isSome_iff_exists.2 ⟨_, r⟩) fun x q => by
      obtain ⟨_, ml, q'⟩ := mem_flatten.1 q
      obtain ⟨y, my, g'⟩ := mapM_mem hs _ ml
      obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
      obtain ⟨j, mj, rfl⟩ := mem_map.1 q'
      have my := (mem_filter.1 my).1
      have lq := a.liftP (kn.cl _) pl hP N.toSound sq rc g (ix y my).2.2 (lv y my)
      refine ⟨_, _, _, rfl, cv ((facts_iff hP).2 ⟨y, my, j, mem_range.1 mj, .inl rfl⟩),
        can_iff.2 (dq_cons.2 ⟨dq_w.2 (lq.2 an e), dq_lw.2 lq.1⟩), can_iff.2 ((kn.cl _).vfact (kk y my).1 (kk y my).2 j),
        (lr y my l g j [] (vwOf o (fun _ => none) (y.1.vpub o P y.2.2 j))).1, fun x r => ?_⟩
      cases x with
      | v ls x => exact ⟨_, (lr y my l g j ls x).2⟩
      | s => cases r
      | d => cases r
  have src : ∀ y ∈ Doc.sortOn o.lt (kS o P) ((ents k).map fun y => (y.1, n0, an.word o P)), ∃ y' ∈ ents k, (y'.1, n0, an.word o P) = y :=
    fun y q => mem_map.1 (mem_sortOn.1 q)
  obtain ⟨k', g, e1, e2, e3⟩ := aggs_of (E := E) (w := w) (t := t) (τ := τ) (ks := [k]) (op := .lift dp) pa (congrArg (Option.map _) ag)
    (can_iff.2 (dq_pack.2 fun y' q' => by
      obtain ⟨y, q, rfl⟩ := src y' q'
      exact ⟨(kk y q).1, a.heldQ sq (mem_of_getElem? e) (by rw [(a.spec.anc.opn _ _ e).1, (ix y q).2.1]; exact lv y q)⟩)) r1
    fun f q' => by
      obtain ⟨_, q, j, lj, ef⟩ := (facts_iff hP).1 q'
      obtain ⟨y, my, rfl⟩ := src _ q
      rcases ef with rfl | rfl
      · by_cases z : y.2.1 = n0
        · obtain ⟨_, u, v⟩ := (s.nat y my).known
          cases (z ▸ u).symm.trans e
          exact map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inl (by rw [← v])⟩))
        · obtain ⟨_, ml, g'⟩ := mapM_of hs (mem_filter.2 ⟨my, by simpa using z⟩)
          obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
          exact r3 _ _ _ (mem_flatten.2 ⟨_, ml, mem_map_of_mem (mem_range.2 lj)⟩)
            (lr y my l g j [] (vwOf o (fun _ => none) (y.1.vpub o P y.2.2 j))).1
      · exact map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inr rfl⟩))
  have pm : ents k' ~ (bods k).map (·, n0, an.word o P) := (Perm.of_eq e1).trans ((mergeSort_perm _ _).trans (.of_eq (by simp)))
  refine ⟨k', g, pm, e2.trans (congrArg (Pack.facts o P) e1.symm),
    fun y q => (s.coin y q).imp_right (e3 y (mem_map_of_mem (f := (·.1)) (pm.symm.subset (mem_map_of_mem q))) k (.head _)), dq_pack.2 fun y' q' => ?_⟩
  obtain ⟨y, q, rfl⟩ := src y' ((Perm.of_eq e1).subset q')
  exact ⟨(dq_pack.1 gk y q).1, a.wordQ kn.good pl gq.1 gq.2 (mem_of_getElem? e)⟩
theorem size_pack {k : Pack W} (h : ∀ y ∈ k, y.2.1 < 2 ^ 64) : (dPack k).size = (((k.map (·.1)).map dBody).map (2 + ·.size)).sum := by
  show (Doc.list _).size = _
  rw [size_list, map_map, map_map, map_map]
  refine congrArg _ (map_congr_left fun y m => ?_)
  have : 0 < (dBody y.1).size := Nat.lt_of_lt_of_le (Nat.le_max_left 1 _) (Nat.le_add_right _ _)
  show max 1 (max 1 (dBody y.1).size + (max 1 (Doc.n y.2.1 : Doc W).size + (max 1 1 + 0))) = 2 + (dBody y.1).size
  rw [size_nat (h y m)]; omega
/-- the last anchor of index X on the path -/
theorem last_of (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {X dp}
    (h : n.path.findIdx? (fun j => tagAt w j == X) = some dp) : ∃ j, n.path[dp]? = some j ∧ ∀ k ≤ n.chain.length, X = some (P.x k) →
      n.chain.length ≤ Hs.exp (P.x k) → k ≤ n.chain.length - dp ∧ P.x (n.chain.length - dp) = P.x k ∧
        P.x n.chain.length * P.E ≤ n.chain.length - dp := by
  obtain ⟨l, a, b⟩ := findIdx?_eq_some_iff_getElem.1 h
  have tg : ∀ d (q : d < n.path.length), tagAt w n.path[d] = some (P.x (n.chain.length - d)) := fun d q => by
    obtain ⟨u, hu, lu, _⟩ := anchor_at hP S i hn (getElem?_eq_getElem q)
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
end ChainCircuits
end LedgerRules
