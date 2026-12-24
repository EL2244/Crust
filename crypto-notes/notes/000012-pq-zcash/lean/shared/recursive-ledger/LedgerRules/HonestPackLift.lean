import LedgerRules.CoalitionCreditsMail
import LedgerRules.TwinCoalitionBlocks
/-! Active runs with objects of the coalition follow the ledger: lift, merge, cut of honest packs (pend = false). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
theorem agg_step {a t op} {args : List Nat} (nt : args.any w.taint.contains = false) (h : step E w (.agg a t op args) = some v) : ∃ n, ∃ res : Option (PackRec c), w.nodes[t]? = some n ∧
    v.ev = .agg w.packs.length a t op args res.isSome :: w.ev ∧ v.packs = w.packs ++ [res] ∧
    v.taint = w.taint ∧
    ∀ k, res = some k ↔ ∃ ks, args.mapM w.pack? = some ks ∧ Aggs E w t n op ks w.t k := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  have e : ({ w with taint := (if args.any w.taint.contains then [w.packs.length] else []) ++ w.taint } : World c) = w := by
    rw [nt]; rfl
  rw [e] at h
  cases h
  refine ⟨n, _, hn, rfl, rfl, rfl, fun k => ⟨fun r => ?_, ?_⟩⟩
  · obtain ⟨ks, a, r⟩ := bind_some r
    refine ⟨ks, a, ?_⟩
    cases op <;>
    · replace r := bind_some r; obtain ⟨an, b, r⟩ := r
      replace r := bind_some r; obtain ⟨⟨k, st⟩, d, r⟩ := r
      replace r := bind_some r; obtain ⟨_, f, r⟩ := r
      replace r := bind_some r; obtain ⟨cl, g, r⟩ := r
      obtain ⟨tb, g1, g2⟩ := Option.bind_eq_some_iff.1 g
      cases r; exact ⟨st, tb, b, d, LedgerRules.guard_some.1 f, g1, g2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨kp, kt, k1, k2, ka, k3, k5, k6, k4⟩ := k
    rintro ⟨ks, hk, st, tb, ha, pr, cn, rs, re, e1, e2, e3, e5, e6, e4⟩
    dsimp only at *
    subst e1 e2 e3 e4 e5 e6
    cases op <;> simp only [hk, ha, pr, cn, rs, re, guard, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
end
def Idx (g : CoreLeakView.Dial) (s : CoreLeakView.S) : Prop := ∀ u, (s.t.pack u).1.own = [] → (s.t.pack u).2 = 0 → ∀ y ∈ CoreLeakView.ents s u, Ix g s y
def One (w : World (cD lt P two Kc)) : Prop := ∀ u k, w.pack? u = some k → u ∉ w.taint → ∀ y ∈ ents k, ∀ z ∈ ents k, y.2 = z.2
theorem Idx.add (h : Idx g s) (n : s.anc.length = s.t.packs.length) {l rel own no z e o} (k : no = 0 → ∀ y ∈ l, Ix g s y) :
    Idx g (CoreLeakView.put (CoreLeakView.addPack s l rel own no) z e o) := by
  intro u
  have := h u
  show ((CoreLeakView.addPack s l rel own no).t.pack u).1.own = [] → ((CoreLeakView.addPack s l rel own no).t.pack u).2 = 0 →
    ∀ y ∈ CoreLeakView.ents (CoreLeakView.addPack s l rel own no) u, Ix g s y
  simp only [CoreLeakView.ents, CoreLeakView.addPack, Tab.pack, List.getD_eq_getElem?_getD, DeliverySim.get_snoc, n] at this ⊢
  split
  · simpa only [Option.getD_some, List.zip_map', List.map_id'] using fun _ => k
  · exact this
theorem One.add (h : One w) {z} (t : w.taint ⊆ v.taint) (p : v.packs = w.packs ++ [z])
    (q : ∀ k, z = some k → w.packs.length ∉ v.taint → ∀ y ∈ ents k, ∀ x ∈ ents k, y.2 = x.2) : One v := fun u k e n => by
  rcases LedgerRules.get_snoc (p ▸ pack?_iff.1 e) with e' | ⟨rfl, e'⟩
  · exact h u k (pack?_iff.2 e') fun m => n (t m)
  · exact q k e'.symm n
theorem agg_no (u a tip op) (args : List Nat) (b) (o' : ∀ u ∈ args, (s.t.pack u).1.own = []) : (CoreLeakView.lowerEv g s (.agg u a tip op args b)).ok.head? =
    some (some (why [(aggB g s tip b op args, 64)] (args.map fun v => (s.t.pack v).2) == 0)) := by
  have pu : ∀ l : List Nat, (l.map fun _ => ([] : List Int)).all (·.isEmpty) = true := fun l => by simp
  have o : (args.map fun v => (s.t.pack v).1.own) = args.map fun _ => [] := List.map_congr_left o'
  clear o'; simp only [CoreLeakView.lowerEv, o, pu args, ite_true]
  cases op <;> rcases args with _ | ⟨_, _ | ⟨_, r⟩⟩ <;> rfl
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem pm {u k} (h : w.pack? u = some k ∧ (s.t.pack u).1.own = []) : BG (FM w s) (CoreLeakView.ents s u) (ents k) := (c.sim.k.yes u k h.1 h.2).2.1.2.2.2.2
omit c in
theorem anc_iff (hb : ClsInj w s) {y e y' e'} (a : FM w s y e) (b : FM w s y' e') (r : Ix g s y) (r' : Ix g s y') : y.2 = y'.2 ↔ e.2 = e'.2 := by
  obtain ⟨_, _, _, _, _, _, _, p⟩ := a; obtain ⟨_, _, _, _, _, _, _, q⟩ := b
  exact ⟨fun u => Option.some.inj (p.symm.trans (u ▸ q)), fun u => r.2.symm.trans ((hb _ _ _ p (u ▸ q)).trans r'.2)⟩
theorem cells {y e} (a : FM w s y e) : 0 < e.1.As.length := by
  obtain ⟨_, x, _, cl, _, _, p, _⟩ := a
  obtain ⟨_, _, _, _, B, _⟩ := c.built cl
  rw [show e.1.As = x.plan.q.hd.As from congrArg Hd.As p.hd.1, B.ok.lenAs]; exact (B.ok.cells_pos c.d.ok).1
theorem same_pk (hb : ClsInj w s) {a b ka kb} (p : BG (FM w s) a ka) (q : BG (FM w s) b kb) (sa : ka.Pairwise (leE P lt)) (sb : kb.Pairwise (leE P lt))
    (ra : ∀ y ∈ a, Ix g s y) (rb : ∀ y ∈ b, Ix g s y) : CoreLeakView.samePack a b = (dPack ka == dPack kb) := by
  replace p := Cv.bg_and p ra; replace q := Cv.bg_and q rb
  have len : ∀ {a ka}, BG (fun y e => FM w s y e ∧ Ix g s y) a ka → a.length = ka.length := fun ⟨_, u, v⟩ => (DeliverySim.all2_len u).trans v.length_eq
  have cnt : ∀ {y e a ka}, FM w s y e ∧ Ix g s y → BG (fun y e => FM w s y e ∧ Ix g s y) a ka →
      a.countP (fun z => CoreLeakView.same y.1 z.1 && y.2 = z.2) = ka.count e := fun f u => by
    rw [List.count, List.countP_eq_length_filter, List.countP_eq_length_filter]
    refine len (u.filter fun z e' f' => ?_)
    rw [DeliverySim.same_iff c.sim.p c.uq f.1 f'.1, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, anc_iff hb f.1 f'.1 f.2 f'.2]
    exact ⟨fun u => Prod.ext u.1 u.2.symm, fun u => u ▸ ⟨rfl, rfl⟩⟩
  rw [Bool.eq_iff_iff, beq_iff_eq, Laws.pack, CoreLeakView.samePack, len p, len q]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun ⟨l, k⟩ => List.Perm.eq_of_pairwise (fun x y _ _ u t => (Laws.ent x y).1 (Doc.cons.inj (dcmp_eq (a := kS (symOps lt) P x) (b := kS (symOps lt) P y) c.dl.ord ?_)).2) sa sb
    ((List.subperm_ext_iff.2 fun e m => ?_).perm_of_length_le (Nat.le_of_eq l.symm)), fun e => ⟨e ▸ rfl, fun y m => ?_⟩⟩
  · unfold leE at u t; rw [dcmp_swap c.dl.ord] at t
    generalize Doc.cmp lt (kS (symOps lt) P x) (kS (symOps lt) P y) = z at u t; revert u t; cases z <;> decide
  · obtain ⟨y, my, f⟩ := p.r e m; rw [← cnt f p, ← cnt f q]; exact Nat.le_of_eq (k y my)
  · obtain ⟨_, _, f⟩ := p.l y m; rw [cnt f p, cnt f q, e]
/-- the anchors of a branch -/
theorem on_chain (hb : ClsInj w s) {a : Nat} {n y z} (h : w.nodes[a]? = some n) (e : anc w y = some z) (r : CoreLeakView.cls s y = y) :
    (s.t.chain a).any (·.cls = y) = true ↔ ∃ an, (DeliverySim.ar n).ancs[z.1]? = some an ∧ an.word oo P = z.2 := by
  have k := (c.sim.k.node a n h).2.1
  simp only [Tab.chain, (c.sim.k.node a n h).1, List.any_map, List.any_eq_true, List.mem_reverse, Function.comp, decide_eq_true_eq]
  refine ⟨fun ⟨j, m, q⟩ => ?_, fun ⟨an, p, q⟩ => ?_⟩
  · obtain ⟨d, m⟩ := List.getElem?_of_mem m
    rw [← show CoreLeakView.cls s j = y from q, (rep c.sim.k hb (k.up d j m).1).1] at e
    obtain ⟨an, p, rfl⟩ := Option.map_eq_some_iff.1 ((k.up d _ m).2.symm.trans e)
    exact ⟨an, p, rfl⟩
  · have l : z.1 ≤ n.chain.length := Nat.le_of_lt_succ (k.len.1 ▸ (List.getElem?_eq_some_iff.1 p).1 :)
    have m := List.getElem?_eq_getElem (show n.chain.length - z.1 < n.path.length by rw [k.len.2.2]; omega)
    have u := k.up _ _ m
    rw [Nat.sub_sub_self l, p] at u
    exact ⟨_, List.getElem_mem _, (hb _ _ _ (u.2.trans (by rw [Option.map_some, q])) e).trans r⟩
theorem cov {k f} (m : some k ∈ w.packs) (q : f ∈ Pack.facts oo P (ents k)) : f ∈ k.tab.map (·.1) := (c.inv.pack k m).cov.1 ▸ q
theorem pick_any (cl : Clean word w) {t n op ks k0 pk} (hk : ∀ k ∈ k0 :: ks, some k ∈ w.packs) (ho : op = .merge ∨ op = .cut)
    (ag : agg oo P (DeliverySim.ar n) op ((k0 :: ks).map (·.pack)) = some (pk, [])) : ∃ k, Aggs EE w t n op (k0 :: ks) w.t k := by
  have sub : ∀ y ∈ Doc.sortOn lt (kS (symOps lt) P) pk, ∃ k ∈ k0 :: ks, y ∈ ents k := fun y m => by
    obtain ⟨y', m', _, rfl | ⟨_, _, e, _⟩⟩ := agg_inv ag y (mem_sortOn.1 m)
    · exact List.mem_flatMap.1 m'
    · rcases ho with rfl | rfl <;> cases e
  obtain ⟨k, u, _⟩ := aggs_of (E := EE) (w := w) (n := n) (t := t) (τ := w.t) (j := k0.anchor) (op := op)
    (by rcases ho with rfl | rfl <;> rfl) (congrArg (Option.map _) ag) (can_iff.2 (dq_pack.2 fun y m => let ⟨k, m1, q⟩ := sub y m
      dq_pack.1 (knows_sym.dq (cl.packs k (hk k m1)).1 fun _ u => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, m1, u⟩))) y q)) rfl
    fun f m => by
      obtain ⟨y, my, q⟩ := List.mem_flatMap.1 m
      obtain ⟨k, mk, u⟩ := sub y my
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 (c.cov (hk k mk) (List.mem_flatMap.2 ⟨y, u, q⟩))
      exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨k, mk, mx⟩)
  exact ⟨k, u⟩
theorem lift_any (cl : Clean word w) {t : Nat} {n k dp j an n0} (hn : w.nodes[t]? = some n) (m : some k ∈ w.packs) (pa : n.path[dp]? = some j)
    (en : (DeliverySim.ar n).views.length - dp = n0) (e : (DeliverySim.ar n).ancs[n0]? = some an)
    (ix : ∀ y ∈ ents k, (∃ a0, (DeliverySim.ar n).ancs[y.2.1]? = some a0 ∧ a0.word oo P = y.2.2) ∧ (y.2.1 ≠ n0 → y.2.1 < n0 ∧ P.x n0 ≤ P.x y.2.1 + 1 ∧
      P.x (DeliverySim.ar n).views.length * P.E ≤ n0 ∧ (DeliverySim.ar n).views.length ≤ P.exp two (P.x y.2.1))) : ∃ k', Aggs EE w t n (.lift dp) [k] w.t k' := by
  have a := (c.node hn).1
  have hP := c.d.ok
  have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
  obtain ⟨sq, rc⟩ := pruned_known hP c.law.toSound kn (hGap_pub two Kc) (Nat.le_add_right ..) (c.node hn).2.1 (cl.node hn) (Kn := aggK EE n [k] w.t)
    fun _ u => List.mem_append_left _ (List.mem_append_left _ u)
  have kk := dq_pack.1 (kn.dq (K := aggK EE n [k] w.t) (cl.packs k m).1
    fun _ u => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, .head _, u⟩)))
  obtain ⟨sts, hs⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := (ents k).filter (·.2.1 != n0))
    (g := fun y => ((DeliverySim.ar n).lift oo P y.2.1 n0).map fun l =>
      (List.range y.1.As.length).map fun j => (Step.via (an.word oo P, l) [.v (y.1.vpub oo P y.2.2 j)] : Stp Term)) fun y q => by
    obtain ⟨q, ne⟩ := List.mem_filter.1 q
    have := (ix y q).2 (by simpa using ne)
    rw [Option.isSome_map]; exact lift_some a.spec.anc this.1 (by omega) this.2.1)
  have ag : agg oo P (DeliverySim.ar n) (.lift dp) [ents k] = some ((ents k).map fun y => (y.1, n0, an.word oo P), sts.flatten) := by
    simp only [agg, en, e, hs, bind, Option.bind_some, pure]
  have lr := fun (y : Ent Term) (q : y ∈ ents k) l (g : (DeliverySim.ar n).lift oo P y.2.1 n0 = some l) j ls x =>
    (ix y q).1.elim fun _ u => u.2 ▸ lift_true (Au := box) hP a g u.1 e y.1 j ls x
  have lq := fun (y : Ent Term) (q : y ∈ ents k) l (g : (DeliverySim.ar n).lift oo P y.2.1 n0 = some l) z =>
    a.liftP (kn.cl _) (hGap_pub two Kc) hP c.law.toSound sq rc g ((ix y q).2 z).2.2.1 ((ix y q).2 z).2.2.2
  have cv : ∀ {f}, f ∈ Pack.facts oo P (ents k) → f ∈ ([k].flatMap (·.tab)).map (·.1) := fun q => by
    rw [List.flatMap_singleton]; exact c.cov m q
  obtain ⟨tb', r1, r2, r3⟩ := runSteps_via (c := cD lt P two Kc) (E := EE) (w := w) (Kn := aggK EE n [k] w.t) (held := [])
    (st := sts.flatten) (tab := [k].flatMap (·.tab))
    (fun y q => let ⟨_, r, _⟩ := c.inv.good y (packs_wits (all_one m) y q); Option.isSome_iff_exists.2 ⟨_, r⟩) fun x q => by
      obtain ⟨_, ml, q'⟩ := List.mem_flatten.1 q
      obtain ⟨y, my, g'⟩ := LedgerRules.mapM_mem hs _ ml
      obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
      obtain ⟨j, mj, rfl⟩ := List.mem_map.1 q'
      obtain ⟨my, ne⟩ := List.mem_filter.1 my
      have lq := lq y my l g (by simpa using ne)
      refine ⟨_, _, _, rfl, cv ((facts_iff hP).2 ⟨y, my, j, List.mem_range.1 mj, .inl rfl⟩),
        can_iff.2 (dq_cons.2 ⟨dq_w.2 (lq.2 an e), dq_lw.2 lq.1⟩), can_iff.2 ((kn.cl _).vfact (kk y my).1 (kk y my).2 j),
        (lr y my l g j [] (Safe.vwOf oo (fun _ => none) (y.1.vpub oo P y.2.2 j))).1, fun x r => ?_⟩
      cases x with
      | v ls x => exact ⟨_, (lr y my l g j ls x).2⟩
      | s => cases r
      | d => cases r
  have tw : ∀ y ∈ ents k, an.word oo P = y.2.2 ∨ y.2.1 ≠ n0 ∧ ∃ l, (DeliverySim.ar n).lift oo P y.2.1 n0 = some l ∧ ∀ j < y.1.As.length,
      Step.via (an.word oo P, l) [.v (y.1.vpub oo P y.2.2 j)] ∈ sts.flatten := fun y my => by
    by_cases z : y.2.1 = n0
    · obtain ⟨_, u, v⟩ := (ix y my).1
      cases (z ▸ u).symm.trans e; exact .inl v
    · obtain ⟨_, ml, g'⟩ := mapM_of hs (List.mem_filter.2 ⟨my, by simpa using z⟩)
      obtain ⟨l, g, rfl⟩ := Option.map_eq_some_iff.1 g'
      exact .inr ⟨z, l, g, fun j lj => List.mem_flatten.2 ⟨_, ml, List.mem_map_of_mem (List.mem_range.2 lj)⟩⟩
  obtain ⟨k', g, _⟩ := aggs_of (E := EE) (w := w) (t := t) (τ := w.t) (ks := [k]) (op := .lift dp) pa (congrArg (Option.map _) ag)
    (can_iff.2 (dq_pack.2 fun y' q' => by
      obtain ⟨y, q, rfl⟩ := List.mem_map.1 (mem_sortOn.1 q')
      exact ⟨(kk y q).1, (tw y q).elim (fun u => u ▸ (kk y q).2) fun ⟨z, l, g, _⟩ => (lq y q l g z).2 an e⟩)) r1
    fun f q' => by
      obtain ⟨_, q, j, lj, ef⟩ := (facts_iff hP).1 q'
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 (mem_sortOn.1 q)
      rcases ef with rfl | rfl
      · rcases tw y my with v | ⟨_, l, g, u⟩
        · exact List.map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inl (by rw [← v])⟩))
        · exact r3 _ _ _ (u j lj) (lr y my l g j [] (Safe.vwOf oo (fun _ => none) (y.1.vpub oo P y.2.2 j))).1
      · exact List.map_subset _ r2 (cv ((facts_iff hP).2 ⟨y, my, j, lj, .inr rfl⟩))
  exact ⟨k', g⟩
end Cw
end LedgerRules.Criterion.CoalitionObjects
