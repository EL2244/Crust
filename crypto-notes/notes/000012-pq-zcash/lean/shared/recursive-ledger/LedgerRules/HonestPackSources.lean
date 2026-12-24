import LedgerRules.LiveTreeNode
import LedgerRules.LiveBorn
import LedgerRules.SafeAuth
/-! Honest packs: where their entries come from. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Safe.Call W)}
  {mde : Mode} {E : Env W} {w : World (core o P Hs low)} {G : Ghost (core o P Hs low)} {n : Node (core o P Hs low)} {t : Nat}
  {law : Law o P Hs}

theorem node_chain (i : Inv E w G) (hn : w.nodes[t]? = some n) : Chain o P Hs n.chain n.st := by
  obtain ⟨ls, h⟩ := i.node t n hn
  have e : n.chain = (ls.map toW).map (·.1) := by rw [h.chain_eq, map_map]; rfl
  exact e ▸ wch_chain h
/-- the anchor dp blocks below n is the last anchor of the block path[dp] -/
theorem anchor_at (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {dp j} (h : n.path[dp]? = some j) :
    ∃ a, w.nodes[j]? = some a ∧ a.chain.length = n.chain.length - dp ∧
      (ar n).ancs[n.chain.length - dp]? = (ar a).ancs[n.chain.length - dp]? := by
  obtain ⟨ls, g⟩ := i.node t n hn
  obtain ⟨a, ga, e, _⟩ := g.down h
  have l : a.chain.length = n.chain.length - dp := by rw [e, length_drop]
  exact ⟨a, ga.node, l, ((node_chain i hn).pre hP S (e ▸ drop_suffix _ _)).2 _ (Nat.le_of_eq l.symm)⟩
variable (w) in
/-- entry y stands on the last anchor of block j -/
def On (j : Nat) (y : Nat × W) : Prop :=
  ∃ a an, w.nodes[j]? = some a ∧ a.chain.length = y.1 ∧ (ar a).ancs[y.1]? = some an ∧ an.word o P = y.2
theorem On.known (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) (hn : w.nodes[t]? = some n) {j y} (h : On w j y) (p : j ∈ n.path) :
    ∃ an, (ar n).ancs[y.1]? = some an ∧ an.word o P = y.2 :=
  let ⟨_, an, ha, l, e, q⟩ := h
  ⟨an, (((node_chain i hn).pre hP S (i.up hn p ha).1).2 _ (Nat.le_of_eq l.symm)).trans e, q⟩
variable (w) in
/-- body b is a version of plan x, proved above block u on the anchor y of block j with the host's own witnesses ws -/
structure Ver (b : Body W) (r : Nat) (x : PlanRec (core o P Hs low)) (j : Nat) (y : Nat × W) : Prop where
  get : w.plan? r = some x
  txid : x.txid = some (b.m o P)
  ext : ((core o P Hs low).head b).ext = x.req.ext
  size : b.n.toNat ≤ x.req.ins.length + x.req.outs.length
  on : On w j y
  idx : b.x.toNat = P.x y.1
  wit : ∃ (k : Nat) (u : _) (ws : _), w.nodes[k]? = some u ∧ j ∈ u.path ∧ liveOk o P ((ar u).live o P Hs) b.x ws = true ∧
    b.facts o P y.2 = (tabOf o P b y.2 ws).map (·.1) ∧ (∀ z ∈ tabOf o P b y.2 ws, z ∈ wits w) ∧ ∀ v ∈ ws, ∀ p ∈ v.1.pos, p.vt = false
theorem plan_pack (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) {k r} (m : some k ∈ w.packs) (h : k.plan = some r) :
    ∃ b x y, k.pack = [(b, y)] ∧ Ver w b r x k.anchor y := by
  obtain ⟨x, u, _, fee, dp, _, st, _, _, hx, tx, hu, pa, _, pv, own⟩ := (i.pack k m).made r h
  obtain ⟨⟨k', st'⟩, pv, e⟩ := Option.map_eq_some_iff.1 pv
  obtain ⟨an, ws, ha, hw, lv, e1, e2⟩ := prove_inv o P Hs pv
  obtain ⟨a, na, la, q⟩ := anchor_at hP S i hu pa
  have A := archOk hP S u.chain
  have o1 := (A.spec.anc.opn _ an ha).1
  obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built hP i hx
  have fc := B.ok.facts (Hs := Hs) hP hw (P.x an.n) fee an.n (an.word o P)
  simp only [Pack.facts, flatMap_cons, flatMap_nil, append_nil] at fc
  have e3 : k' = k.pack := congrArg Prod.fst e
  have e4 : st' = st := congrArg (·.2.1) e
  have nt := B.ok.native (Hs := Hs) (ws := ws) (P.x an.n) fee (by have := (A.small hP (A.spec.anc.le ha)).2; rw [o1]; omega)
  refine ⟨_, x, _, e3.symm.trans e1, hx, plan_txid i hx tx, ?_, Nat.le_trans (Nat.le_of_eq B.ok.n.1) B.size.1,
    ⟨a, an, na, la.trans o1.symm, (congrArg ((ar a).ancs[·]?) o1).trans (q.symm.trans ha), rfl⟩, nt.2.2.2,
    _, u, ws, hu, mem_of_getElem? pa, (Bool.and_eq_true_iff.1 lv).1, fc, fun z mz => own _ _ ?_, fun v mv p mp => ?_⟩
  · exact congr (congrArg Ext.mk B.hd.2.2.1) B.hd.2.2.2
  · rw [← e4, e2]; exact mem_map_of_mem mz
  · obtain ⟨j, ej⟩ := getElem?_of_mem mv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := (B.ok.wits_inv hw).2 j v ej
    rcases mem_append.1 mp with mp | mp <;> obtain ⟨_, _, rfl⟩ := mem_map.1 mp <;> rfl
abbrev ents (k : PackRec (core o P Hs low)) : List (Ent W) := k.pack
theorem agg_inv {X} {a : Arch W X} {op ks k st} (h : agg o P a op ks = some (k, st)) : ∀ y ∈ k, ∃ y' ∈ ks.flatten, y'.1 = y.1 ∧
    (y' = y ∨ ∃ d an, op = .lift d ∧ a.ancs[a.views.length - d]? = some an ∧ y.2 = (a.views.length - d, an.word o P)) := by
  intro y m
  unfold agg at h; split at h
  · split at h <;> cases h; exact ⟨y, m, rfl, .inl rfl⟩
  · cases h; exact ⟨y, mem_append_left _ (mem_filter.1 m).1, rfl, .inl rfl⟩
  · obtain ⟨an, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨y', m', rfl⟩ := mem_map.1 m
    exact ⟨y', mem_append_left _ m', rfl, .inr ⟨_, an, rfl, e, rfl⟩⟩
  · cases h
/-- every entry of an honest pack is a version of a plan; its first and its present anchor are recorded -/
theorem hon_src (hP : P.Ok) (S : Sound o P Hs) (i : Inv E w G) {k} (h : Hon E w k) (m : some k ∈ w.packs) : ∀ y ∈ ents k,
    (∃ r x j y0, j ∈ k.anchor :: k.was ∧ Ver w y.1 r x j y0) ∧ ∃ j ∈ k.anchor :: k.was, On w j y.2 := by
  induction h with
  | plan e =>
    obtain ⟨b, x, y0, q, v⟩ := plan_pack hP S i m e
    intro y my; cases mem_singleton.1 (show y ∈ [(b, y0)] from q ▸ my)
    exact ⟨⟨_, x, _, _, .head _, v⟩, _, .head _, v.on⟩
  | @agg k n op _ _ ks mk _ hn ag an was ih =>
    intro y my
    obtain ⟨⟨k', st'⟩, ag, e⟩ := Option.map_eq_some_iff.1 ag
    obtain ⟨y', m', e1, e2⟩ := agg_inv ag y ((mergeSort_perm _ _).subset ((show Doc.sortOn o.lt (kS o P) k' = ents k from congrArg Prod.fst e) ▸ my))
    obtain ⟨_, mp, m'⟩ := mem_flatten.1 m'
    obtain ⟨h, mh, rfl⟩ := mem_map.1 mp
    obtain ⟨⟨r, x, j, y0, mj, v⟩, j', mj', on⟩ := ih h mh (mk h mh) y' m'
    have up : ∀ j ∈ h.anchor :: h.was, j ∈ k.anchor :: k.was := fun j q => .tail _ (was.1 ▸ mem_flatMap.2 ⟨h, mh, q⟩)
    refine ⟨⟨r, x, j, y0, up j mj, e1 ▸ v⟩, ?_⟩
    obtain rfl | ⟨d, a0, rfl, q, e3⟩ := e2
    · exact ⟨j', up j' mj', on⟩
    · obtain ⟨a, na, la, q'⟩ := anchor_at hP S i hn an
      rw [(node_chain i hn).len] at q e3
      exact ⟨_, .head _, a, a0, na, e3 ▸ la, e3 ▸ q'.symm.trans q, e3 ▸ rfl⟩
/-- the host tested its inputs unspent above the first anchor -/
theorem Ver.unspent (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) (A : NodeAt N D n) {z : WB W} {r x j y a}
    (v : Ver w z.b r x j y) (b : BOk box N (fun _ => True) D z) (nat : BodyOk o P Hs (ar n).ancs (ar n).views.length (z.b, y))
    (ha : w.nodes[j]? = some a) : ∀ m ∈ (z.mv o P).ins, ¬ spentAt a m := by
  obtain ⟨_, u, ws, hu, pj, lv, fc, own, _⟩ := v.wit
  have s := archOk c.ok N.toSound n.chain
  have lk := fun f (m : f ∈ z.b.facts o P y.2) => lookIn_some (fc ▸ m)
  obtain ⟨an, kn, _⟩ := nat.known
  have h := (wb_ok (id := 0) c s.spec.anc (s.spec.n ▸ s.spec.room) A.ancs s.root nat (s.spec.anc.le kn) b.hd
    fun f m => let ⟨_, l, q⟩ := lk f m; wd_tab i k l (own _ q)).1
  rw [(c.same_id c b h rfl).2.1]
  rintro _ q ⟨x', mx, sp⟩
  obtain ⟨a', ma, rfl⟩ := mem_map.1 q
  refine (at_node c i k hu).dead h ma ⟨x', (i.up hu pj ha).2.1 ▸ mem_append_left _ mx, sp⟩ ?_
  obtain ⟨m1, s1⟩ := mem_filter.1 ma
  obtain ⟨j, _, p⟩ := h.ap m1
  obtain ⟨_, l, q⟩ := lk _ (mem_facts c.ok p.lt).1
  obtain ⟨_, y', my, e | e⟩ := (mem_tabOf o P).1 q
  · have mp := (of_mem_zip p.mem).2
    have l : lookIn (tabOf o P z.b y.2 ws) (.v (z.b.vpub o P y.2 j)) = some (.v [] y'.1) := l.trans (congrArg some (Prod.mk.inj e).2)
    simp only [wbOf, vwOf, l] at mp
    have := all_eq_true.1 (all_eq_true.1 lv y' (mem_of_getElem? my)) _ mp
    have k : a'.p.key (val o) P z.b.x = _ := p.spk c s1
    simpa [k] using this
  · cases e
/-- the id binds the kind of every action, and honest plans hold no virtual one -/
theorem Ver.plain (c : Cx o P D) (i : Inv E w G) (k : baseC N.sc w ⊆ D) {b r x j y} (v : Ver w b r x j y) : Plain N D b := by
  rintro z rfl b _ ⟨a, ma, va, _⟩
  obtain ⟨_, _, ws, _, _, _, fc, own, nv⟩ := v.wit
  have lk := fun f (m : f ∈ z.b.facts o P y.2) => lookIn_some (fc ▸ m)
  have wd := fun f m => (let ⟨_, l, q⟩ := lk f m; wd_tab i k l (own _ q) : Wd box N (fun _ => True) D (lookIn (tabOf o P z.b y.2 ws)) f)
  have h : BOk box N (fun _ => True) D (wbOf o P (lookIn (tabOf o P z.b y.2 ws)) z.b y.2 0 0) :=
    ⟨b.count, b.nodup, b.vbal, b.short, b.hd, fun k l => let ⟨_, _, _, _, sh, ok, _, c2⟩ := (wd _ (mem_facts c.ok l).1).v
      let vo := (V_ok c.ok.on ok).2; ⟨vo.anc (zero o), sh, c2, vo.xe⟩,
      fun k l => let s := (wd _ (mem_facts c.ok l).2).s; ⟨S_ok c.ok.on s.1, s.2⟩⟩
  obtain ⟨j, mc, p⟩ := b.ap ma
  have : a.key o P ∈ z.ks o P j := by
    obtain ⟨q, mq, e⟩ := mem_filterMap.1 mc
    split at e <;> cases e
    exact mem_map.2 ⟨q, mq, if_pos ‹_›⟩
  rw [((c.same_id c b h rfl).2.2.2 j p.lt).2.1] at this
  obtain ⟨q, mq, e⟩ := mem_map.1 this
  obtain ⟨_, l, t⟩ := lk _ (mem_facts c.ok p.lt).1
  obtain ⟨_, y', my, u | u⟩ := (mem_tabOf o P).1 t
  · have mp := (of_mem_zip mq).2
    have l : lookIn (tabOf o P z.b y.2 ws) (.v (z.b.vpub o P y.2 j)) = some (.v [] y'.1) := l.trans (congrArg some (Prod.mk.inj u).2)
    simp only [wbOf, vwOf, l] at mp
    have n : q.2.isV (val o) P = false := by unfold Pos.isV; split; exact nv y' (mem_of_getElem? my) _ mp; rfl
    simp only [AP.key, AP.isV, n, (p.ok.kind va).1, show a.p.isV (val o) P = true from va] at e
    (repeat' split at e) <;> simp_all
  · cases u
theorem hon_plain (c : Cx o P D) (i : Inv E w G) (k1 : baseC N.sc w ⊆ D) {k} (m : some k ∈ w.packs) (h : k.hon = true) :
    ∀ y ∈ flatten [ents k], Plain N D y.1 := fun y q =>
  let ⟨⟨_, _, _, _, _, v⟩, _⟩ := hon_src c.ok N.toSound i ((i.pack k m).hon h) m y (by simpa using q); v.plain c i k1
theorem foldl_min (l : List Nat) (a : Nat) : l.foldl min a ∈ a :: l ∧ ∀ j ∈ a :: l, l.foldl min a ≤ j := by
  induction l generalizing a with
  | nil => simp
  | cons b r ih =>
    obtain ⟨p, q⟩ := ih (min a b)
    have := q _ (.head _)
    simp only [foldl_cons, mem_cons, forall_eq_or_imp] at *
    exact ⟨by rcases p with p | p; omega; simp [p], by omega, by omega, q.2⟩
end LedgerRules.ChainCircuits
