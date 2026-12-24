import LedgerRules.VerdictPlanMoves
import LedgerRules.LiveAgg
import LedgerRules.DelegGameWireOrder
import LedgerRules.DesignLaws
/-! The moves lift, merge and cut (pend = false). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c}
theorem agg_step {a t op args} (nt : w.taint = []) (h : step E w (.agg a t op args) = some v) : ∃ n, ∃ res : Option (PackRec c), w.nodes[t]? = some n ∧
    v.ev = .agg w.packs.length a t op args res.isSome :: w.ev ∧ v.packs = w.packs ++ [res] ∧
    (v.nodes = w.nodes ∧ v.credits = w.credits ∧ v.inbox = w.inbox) ∧
    ∀ k, res = some k ↔ ∃ ks, args.mapM w.pack? = some ks ∧ Aggs E w t n op ks w.t k := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  have e : ({ w with taint := (if args.any w.taint.contains then [w.packs.length] else []) ++ w.taint } : World c) = w := by
    rw [nt]; simp only [List.contains_nil, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false, List.append_nil]; rw [← nt]
  rw [e] at h
  cases h
  refine ⟨n, _, hn, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun k => ⟨fun r => ?_, ?_⟩⟩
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
theorem runSteps_post {Kn held op ps} : ∀ {st : Steps c} {tab tb}, runSteps E w Kn held tab st = some tb → .via op ps ∈ st →
    (c.postF op ps).isSome = true
  | .own .. :: r, _, _, h, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    exact runSteps_post h ((List.mem_cons.1 m).resolve_left nofun)
  | .via .. :: r, _, _, h, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨_, _⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [beq_iff_eq.1 (Bool.and_eq_true_iff.1 (LedgerRules.guard_some.1 g)).1]; rfl
    · exact runSteps_post h m
theorem lift_idx {o : Ops W} {X} {a : Arch W X} {n0 n l} (g : a.lift o P n0 n = some l) : P.x n ≤ P.x n0 + 1 := by
  replace g := bind_some g; obtain ⟨_, -, g⟩ := g
  dsimp only at g
  split at g
  · omega
  replace g := bind_some g; obtain ⟨i, e, g⟩ := g
  obtain ⟨lt, p, _⟩ := List.findIdx?_eq_some_iff_getElem.1 e
  have := (List.mem_filter.1 (List.getElem_mem lt)).2
  simp only [decide_eq_true_eq] at p this
  rw [p] at this; omega
end
theorem all_head {α β} {f : α → β} {l : List α} : (∀ y ∈ l, ∀ z, l.head? = some z → f z = f y) ↔ ∀ y ∈ l, ∀ z ∈ l, f y = f z :=
  ⟨fun h y a z b => by cases l with | nil => cases a | cons => exact (h y a _ rfl).symm.trans (h z b _ rfl),
    fun h y a z b => h z (List.mem_of_head? b) y a⟩
theorem one_all {k : Pack Term} : k.one = true ↔ ∀ y ∈ k, ∀ z ∈ k, y.2 = z.2 := by
  rw [← all_head]; cases k <;> simp [Pack.one]
def aggB (g : CoreLeakView.Dial) (s : CoreLeakView.S) (tip : Nat) (core : Bool) : AggOp → List Nat → Bool
  | .lift d, [u] => let a := (s.t.node tip).path.getD d 0; let mv := (CoreLeakView.ents s u).filter (·.2 != CoreLeakView.cls s a)
    d ≤ CoreLeakView.ht s tip && mv.all (fun y => (s.t.chain a).any (·.cls = y.2) && g.x (CoreLeakView.ht s a) ≤ g.x (CoreLeakView.ht s y.2) + 1) &&
      (core || mv.all fun y => CoreLeakView.ht s tip ≤ g.exp (g.x (CoreLeakView.ht s y.2)) && g.x (CoreLeakView.ht s a) = g.x (CoreLeakView.ht s tip))
  | .merge, u :: r => g.pend || CoreLeakView.oneAnc ((u :: r).flatMap (CoreLeakView.ents s))
  | .cut, _ :: _ => true
  | _, _ => false
theorem agg_no (o : ∀ u, (s.t.pack u).1.own = []) (u a tip op args b) : (CoreLeakView.lowerEv g s (.agg u a tip op args b)).ok.head? =
    some (some (why [(aggB g s tip b op args, 64)] (args.map fun v => (s.t.pack v).2) == 0)) := by
  have pu : ∀ l : List Nat, (l.map fun _ => ([] : List Int)).all (·.isEmpty) = true := fun l => by simp
  simp only [CoreLeakView.lowerEv, o, pu args, ite_true]
  cases op <;> rcases args with _ | ⟨_, _ | ⟨_, r⟩⟩ <;> rfl
abbrev leE (P : Par) (lt : Term → Term → Bool) (a b : Ent Term) : Prop := (Doc.cmp lt (kS (symOps lt) P a) (kS (symOps lt) P b) != .gt) = true
theorem sort_leE (h : StrictTotal lt) (l : Pack Term) : (Doc.sortOn lt (kS (symOps lt) P) l).Pairwise (leE P lt) := by
  refine List.pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) l
  · cases p : Doc.cmp lt (kS (symOps lt) P a) (kS (symOps lt) P b) <;> cases q : Doc.cmp lt (kS (symOps lt) P b) (kS (symOps lt) P c) <;> simp only [p, q, reduceCtorEq, bne_self_eq_false] at x y
    · rw [dcmp_trans h p q]; rfl
    · rw [← dcmp_eq h q, p]; rfl
    · rw [dcmp_eq h p, q]; rfl
    · rw [dcmp_eq h p, q]; rfl
  · rw [dcmp_swap h (kS (symOps lt) P a)]; cases Doc.cmp lt (kS (symOps lt) P a) (kS (symOps lt) P b) <;> rfl
theorem runSteps_tab1 {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {Kn held} : ∀ {st : Steps c} {tab tb}, runSteps E w Kn held tab st = some tb →
    ∀ y ∈ tb, y ∈ tab ∨ ∃ x ∈ st, ∀ op ps, x = .via op ps → c.postF op ps = some y.1
  | [], _, _, h, y, m => by cases h; exact .inl m
  | .own .. :: r, _, _, h, y, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    rcases runSteps_tab1 h y m with (_ | ⟨_, q⟩) | ⟨x, q, k⟩
    · exact .inr ⟨_, .head _, nofun⟩
    · exact .inl q
    · exact .inr ⟨x, .tail _ q, k⟩
  | .via .. :: r, _, _, h, y, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨_, _⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    rcases runSteps_tab1 h y m with (_ | ⟨_, q⟩) | ⟨x, q, k⟩
    · exact .inr ⟨_, .head _, fun _ _ e => by cases e; exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 (LedgerRules.guard_some.1 g)).1⟩
    · exact .inl q
    · exact .inr ⟨x, .tail _ q, k⟩
/-- request test (CoalitionObjects.once): a pack that is lifted holds no body (change note and index) on two anchors -/
def onceLift (s : CoreLeakView.S) : Ev → Bool
  | .agg _ _ _ (.lift _) args _ => args.all fun u => (s.t.pack u).2 != 0 || (CoreLeakView.ents s u).all fun y => (CoreLeakView.ents s u).all fun z =>
      y.1.chg.id != z.1.chg.id || y.1.e != z.1.e || y.2 == z.2
  | _ => true
/-- newest first -/
def onces (g : CoreLeakView.Dial) : List Ev → Bool | [] => true | e :: l => onceLift (CoreLeakView.run g l.reverse) e && onces g l
/-- packs are in wire order and, with pend off, stand on one anchor -/
def Pk (w : World (cD lt P two Kc)) : Prop := ∀ k, some k ∈ w.packs → (ents k).Pairwise (leE P lt) ∧ (P.pend = false → ∀ y ∈ ents k, ∀ z ∈ ents k, y.2 = z.2)
namespace Cv
variable (c : Cv accts roles g w s τ G)
include c
omit c in
theorem bg_and {α β} {R : α → β → Prop} {Q : α → Prop} {l m} (h : BG R l m) (q : ∀ a ∈ l, Q a) : BG (fun a b => R a b ∧ Q a) l m :=
  let ⟨u, a, b⟩ := h; ⟨u, all2_imp (all2_mem a) fun x _ y => ⟨y.2, q x y.1⟩, b⟩
theorem pm {u k} (h : w.pack? u = some k) : BG (FM w s) (CoreLeakView.ents s u) (ents k) := (c.sim.k.yes u k h).2.1.2.2.2.2
theorem anc_iff {y e y' e'} (a : FM w s y e) (b : FM w s y' e') (r : Ix g s y) (r' : Ix g s y') : y.2 = y'.2 ↔ e.2 = e'.2 := by
  obtain ⟨_, _, _, _, _, _, _, p⟩ := a; obtain ⟨_, _, _, _, _, _, _, q⟩ := b
  exact ⟨fun u => Option.some.inj (p.symm.trans (u ▸ q)), fun u => r.2.symm.trans ((c.one_cls p (u ▸ q)).trans r'.2)⟩
theorem cells {y e} (a : FM w s y e) : 0 < e.1.As.length := by
  obtain ⟨_, x, _, cl, _, _, p, _⟩ := a
  obtain ⟨_, _, _, _, B, _⟩ := c.built cl
  rw [show e.1.As = x.plan.q.hd.As from congrArg Hd.As p.hd.1, B.ok.lenAs]; exact (B.ok.cells_pos c.d.ok).1
theorem last_cell {y e y' e' a a' j} (f : FM w s y e) (f' : FM w s y' e') (q : e.1.vpub oo P a (e.1.As.length - 1) = e'.1.vpub oo P a' j) :
    y.1.chg.id = y'.1.chg.id ∧ y.1.e = y'.1.e := by
  have ce := c.cells f
  have l : (e.1.As.length - 1 + 1 == e.1.As.length) = true := beq_iff_eq.2 (by omega)
  have l' : (j + 1 == e'.1.As.length) = true := (congrArg VPub.last q).symm.trans l
  have k := congrArg VPub.cmF q
  simp only [Body.vpub, l, l', ite_true] at k
  obtain ⟨m, u, t⟩ := (c.body f).chg; obtain ⟨m', u', t'⟩ := (c.body f').chg
  exact ⟨(c.id_iff u u').2 (Key.cm_inj (t.symm.trans (k.trans t'))), (c.body f).num.1.symm.trans ((congrArg (·.x.toNat) q).trans (c.body f').num.1)⟩
theorem same_pack {a b ka kb} (p : BG (FM w s) a ka) (q : BG (FM w s) b kb) (sa : ka.Pairwise (leE P lt)) (sb : kb.Pairwise (leE P lt))
    (ra : ∀ y ∈ a, Ix g s y) (rb : ∀ y ∈ b, Ix g s y) : CoreLeakView.samePack a b = (dPack ka == dPack kb) := by
  replace p := bg_and p ra; replace q := bg_and q rb
  have len : ∀ {a ka}, BG (fun y e => FM w s y e ∧ Ix g s y) a ka → a.length = ka.length := fun ⟨_, u, v⟩ => (all2_len u).trans v.length_eq
  have cnt : ∀ {y e a ka}, FM w s y e ∧ Ix g s y → BG (fun y e => FM w s y e ∧ Ix g s y) a ka →
      a.countP (fun z => CoreLeakView.same y.1 z.1 && y.2 = z.2) = ka.count e := fun f u => by
    rw [List.count, List.countP_eq_length_filter, List.countP_eq_length_filter]
    refine len (u.filter fun z e' f' => ?_)
    rw [same_iff c.sim.p c.uq f.1 f'.1, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, c.anc_iff f.1 f'.1 f.2 f'.2]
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
theorem on_chain {a : Nat} {n y z} (h : w.nodes[a]? = some n) (e : anc w y = some z) (r : CoreLeakView.cls s y = y) :
    (s.t.chain a).any (·.cls = y) = true ↔ ∃ an, (ar n).ancs[z.1]? = some an ∧ an.word oo P = z.2 := by
  have k := (c.sim.k.node a n h).2.1
  simp only [Tab.chain, (c.sim.k.node a n h).1, List.any_map, List.any_eq_true, List.mem_reverse, Function.comp, decide_eq_true_eq]
  refine ⟨fun ⟨j, m, q⟩ => ?_, fun ⟨an, p, q⟩ => ?_⟩
  · obtain ⟨d, m⟩ := List.getElem?_of_mem m
    rw [← show CoreLeakView.cls s j = y from q, (c.rep (k.up d j m).1).1] at e
    obtain ⟨an, p, rfl⟩ := Option.map_eq_some_iff.1 ((k.up d _ m).2.symm.trans e)
    exact ⟨an, p, rfl⟩
  · have l : z.1 ≤ n.chain.length := Nat.le_of_lt_succ (k.len.1 ▸ (List.getElem?_eq_some_iff.1 p).1 :)
    have m := List.getElem?_eq_getElem (show n.chain.length - z.1 < n.path.length by rw [k.len.2.2]; omega)
    have u := k.up _ _ m
    rw [Nat.sub_sub_self l, p] at u
    exact ⟨_, List.getElem_mem _, (c.one_cls (u.2.trans (by rw [Option.map_some, q])) e).trans r⟩
theorem cov {k f} (m : some k ∈ w.packs) (q : f ∈ Pack.facts oo P (ents k)) : f ∈ k.tab.map (·.1) := (c.inv.pack k m).cov.1 ▸ q
theorem pick_any (cl : Clean word w) {t n op ks k0 pk} (hk : ∀ k ∈ k0 :: ks, some k ∈ w.packs) (ho : op = .merge ∨ op = .cut)
    (ag : agg oo P (ar n) op ((k0 :: ks).map (·.pack)) = some (pk, [])) : ∃ k, Aggs EE w t n op (k0 :: ks) w.t k := by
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
    (en : (ar n).views.length - dp = n0) (e : (ar n).ancs[n0]? = some an)
    (ix : ∀ y ∈ ents k, (∃ a0, (ar n).ancs[y.2.1]? = some a0 ∧ a0.word oo P = y.2.2) ∧ (y.2.1 ≠ n0 → y.2.1 < n0 ∧ P.x n0 ≤ P.x y.2.1 + 1 ∧
      P.x (ar n).views.length * P.E ≤ n0 ∧ (ar n).views.length ≤ P.exp two (P.x y.2.1))) : ∃ k', Aggs EE w t n (.lift dp) [k] w.t k' := by
  have a := (c.node hn).1
  have hP := c.d.ok
  have kn := knows_sym (accts := accts) (roles := roles) (lt := lt)
  obtain ⟨sq, rc⟩ := pruned_known hP c.law.toSound kn (hGap_pub two Kc) (Nat.le_add_right ..) (c.node hn).2.1 (cl.node hn) (Kn := aggK EE n [k] w.t)
    fun _ u => List.mem_append_left _ (List.mem_append_left _ u)
  have kk := dq_pack.1 (kn.dq (K := aggK EE n [k] w.t) (cl.packs k m).1
    fun _ u => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, .head _, u⟩)))
  obtain ⟨sts, hs⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := (ents k).filter (·.2.1 != n0))
    (g := fun y => ((ar n).lift oo P y.2.1 n0).map fun l =>
      (List.range y.1.As.length).map fun j => (Step.via (an.word oo P, l) [.v (y.1.vpub oo P y.2.2 j)] : Stp Term)) fun y q => by
    obtain ⟨q, ne⟩ := List.mem_filter.1 q
    have := (ix y q).2 (by simpa using ne)
    rw [Option.isSome_map]; exact lift_some a.spec.anc this.1 (by omega) this.2.1)
  have ag : agg oo P (ar n) (.lift dp) [ents k] = some ((ents k).map fun y => (y.1, n0, an.word oo P), sts.flatten) := by
    simp only [agg, en, e, hs, bind, Option.bind_some, pure]
  have lr := fun (y : Ent Term) (q : y ∈ ents k) l (g : (ar n).lift oo P y.2.1 n0 = some l) j ls x =>
    (ix y q).1.elim fun _ u => u.2 ▸ lift_true (Au := box) hP a g u.1 e y.1 j ls x
  have lq := fun (y : Ent Term) (q : y ∈ ents k) l (g : (ar n).lift oo P y.2.1 n0 = some l) z =>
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
  have tw : ∀ y ∈ ents k, an.word oo P = y.2.2 ∨ y.2.1 ≠ n0 ∧ ∃ l, (ar n).lift oo P y.2.1 n0 = some l ∧ ∀ j < y.1.As.length,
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
theorem v_agg {a tip op args} (cl : Clean word w) (pk : Pk w) (hp : P.pend = false ∨ onceLift s (.agg 0 0 0 op args false) = true) (h : step EE w (.agg a tip op args) = some v) :
    Out g w s τ (.agg a tip op args) v ∧ Pk v := by
  obtain ⟨n, res, hn, ev, vp, fr, rs⟩ := agg_step c.sim.k.t.2 h
  have Q := c.sim.k
  have N := Q.node tip n hn
  have vl : (ar n).views.length = n.chain.length := N.2.1.len.2.1
  have fl : ∀ {l : List Nat} {ks}, All2 (fun u k => w.pack? u = some k) l ks → BG (FM w s) (l.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten :=
    fun A => BG.flat ⟨_, A, .refl _⟩ fun _ _ => c.pm
  have on : ∀ {l k}, BG (FM w s) l k → (∀ y ∈ l, Ix g s y) → (CoreLeakView.oneAnc l = true ↔ Pack.one k = true) := fun b r => by
    simp only [CoreLeakView.oneAnc, List.all_eq_true, Option.all_eq_true, decide_eq_true_eq, all_head, one_all]
    exact ⟨fun f y p z q => let ⟨_, p, u⟩ := b.r y p; let ⟨_, q, t⟩ := b.r z q; (c.anc_iff u t (r _ p) (r _ q)).1 (f _ p _ q),
      fun f y p z q => let ⟨_, p', u⟩ := b.l y p; let ⟨_, q', t⟩ := b.l z q; (c.anc_iff u t (r _ p) (r _ q)).2 (f _ p' _ q')⟩
  have ix : ∀ {l : List Nat}, (∀ u ∈ l, (s.t.pack u).2 = 0) → ∀ y ∈ l.flatMap (CoreLeakView.ents s), Ix g s y :=
    fun z y m => let ⟨u, p, t⟩ := List.mem_flatMap.1 m; c.l.idx u (z u p) y t
  -- the anchor of a lift
  have tg : ∀ {d j}, n.path[d]? = some j → ∃ an, (ar n).ancs[n.chain.length - d]? = some an ∧
      (CoreLeakView.cls s (CoreLeakView.cls s j) = CoreLeakView.cls s j ∧ CoreLeakView.ht s (CoreLeakView.cls s j) = n.chain.length - d) ∧ CoreLeakView.ht s j = n.chain.length - d ∧
      anc w (CoreLeakView.cls s j) = some (n.chain.length - d, an.word oo P) ∧ ∀ {y z}, anc w y = some z → CoreLeakView.cls s y = y → ((s.t.chain j).any (·.cls = y) = true ↔
        z.1 ≤ n.chain.length - d ∧ ∃ a0, (ar n).ancs[z.1]? = some a0 ∧ a0.word oo P = z.2) := fun {d j} p => by
    have e := List.getElem?_eq_getElem (show n.chain.length - d < (ar n).ancs.length by rw [N.2.1.len.1]; omega)
    have u := N.2.1.up d j p
    rw [e] at u
    obtain ⟨ls, wc⟩ := c.inv.node tip n hn
    obtain ⟨m, wm, ec, _⟩ := wc.down p
    have pf : ∀ {ch l r : List (Blk Term)} {st}, l ++ r = ch → Chain oo P HH ch st → (arch oo P HH r).ancs <+: (arch oo P HH ch).ancs :=
      fun e k => by subst e; exact let ⟨_, _, z⟩ := k.suffix; z
    replace pf : (ar m).ancs <+: (ar n).ancs := pf (by rw [ec]; exact List.take_append_drop d _) (c.node hn).2.1
    have ln : (ar m).ancs.length = n.chain.length - d + 1 := by rw [(Q.node j m wm.at).2.1.len.1, ec, List.length_drop]
    refine ⟨_, e, ⟨(c.rep u.1).2.1, (c.rep u.1).2.2.trans (anc_hgt Q u.2).symm⟩, (anc_hgt Q u.2).symm, (c.rep u.1).1.trans u.2,
      fun q r => (c.on_chain wm.at q r).trans ⟨fun ⟨x, r, t⟩ =>
      ⟨Nat.le_of_lt_succ (ln ▸ (List.getElem?_eq_some_iff.1 r).1 :), x, pre_get pf r, t⟩, fun ⟨l, x, r, t⟩ => ⟨x, ?_, t⟩⟩⟩
    obtain ⟨_, z⟩ := pf
    rwa [← z, List.getElem?_append_left (by omega)] at r
  have yes : ∀ z, res = some z → (∀ u ∈ args, (s.t.pack u).2 = 0) ∧ aggB g s tip true op args = true ∧ BG (FM w s) (aggL s tip op args) (ents z) ∧
      ((ents z).Pairwise (leE P lt) ∧ (P.pend = false → ∀ y ∈ ents z, ∀ u ∈ ents z, y.2 = u.2)) ∧ ∀ y ∈ aggL s tip op args, Ix g s y := fun z e => by
    obtain ⟨ks, mk, st, tb, ha, gg, _, r1, r2, _⟩ := (rs z).1 e
    obtain ⟨⟨k0, st'⟩, g2, q0⟩ := Option.map_eq_some_iff.1 gg
    obtain rfl : st' = st := (Prod.mk.inj q0).2
    have q := (Prod.mk.inj q0).1
    clear q0 gg
    have A := all2_mapM mk
    have zero : ∀ u ∈ args, (s.t.pack u).2 = 0 := fun u m => let ⟨_, _, p⟩ := all2_l A u m; (Q.yes _ _ p).1
    have sp : k0.Perm (ents z) := (List.mergeSort_perm _ _).symm.trans (.of_eq q)
    suffices aggB g s tip true op args = true ∧ BG (FM w s) (aggL s tip op args) k0 ∧ (P.pend = false → ∀ y ∈ k0, ∀ u ∈ k0, y.2 = u.2) ∧
        ∀ y ∈ aggL s tip op args, Ix g s y from ⟨zero, this.1, this.2.1.perm sp, ⟨(show _ = ents z from q) ▸ sort_leE c.dl.ord k0,
      fun n y p u t => this.2.2.1 n y (sp.mem_iff.2 p) u (sp.mem_iff.2 t)⟩, this.2.2.2⟩
    cases op with
    | merge =>
      obtain ⟨o, g2⟩ := LedgerRules.ite_some g2
      cases g2
      refine ⟨?_, fl A, fun n => one_all.1 (by rwa [n] at o), ix zero⟩
      cases A with
      | nil => cases ha
      | cons p A => exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 o).imp c.dl.cap.2.2.2.2.1.trans (on (fl (.cons p A)) (ix zero)).2)
    | cut =>
      cases A with
      | nil => cases ha
      | cons p A =>
        cases g2
        refine ⟨rfl, (c.pm p).filter fun y e f => congrArg not ?_, fun n y m u t => (pk _ (pack?_mem p)).2 n y (List.mem_filter.1 m).1 u
          (List.mem_filter.1 t).1, fun y m => c.l.idx _ (zero _ (.head _)) y (List.mem_filter.1 m).1⟩
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact ⟨fun ⟨y', u, q⟩ => let ⟨e', u', f'⟩ := (fl A).l y' u; ⟨e', u', same_iff c.sim.p c.uq f f' ▸ q⟩,
          fun ⟨e', u', q⟩ => let ⟨y', u, f'⟩ := (fl A).r e' u'; ⟨y', u, (same_iff c.sim.p c.uq f f').trans q⟩⟩
    | lift d =>
      rcases A with _ | @⟨u, k, _, _, p, _ | _⟩ <;> try cases g2
      obtain ⟨an, e0, t1, t2, t3, t4⟩ := tg ha
      replace g2 := bind_some g2; obtain ⟨an', e1, g2⟩ := g2
      replace g2 := bind_some g2; obtain ⟨sts, hs, g2⟩ := g2
      cases g2
      erw [vl] at e1 hs sp ⊢
      cases e0.symm.trans e1
      have mv : ∀ y ∈ CoreLeakView.ents s u, y.2 ≠ CoreLeakView.cls s z.anchor → (s.t.chain z.anchor).any (·.cls = y.2) = true ∧ CoreLeakView.ht s y.2 ≤ n.chain.length - d ∧
          P.x (n.chain.length - d) ≤ P.x (CoreLeakView.ht s y.2) + 1 := fun y my ne => by
        obtain ⟨x, mx, f⟩ := (c.pm p).l y my
        have ⟨_, _, _, _, _, _, _, ay⟩ := f
        have rp := (c.l.idx u (zero u (.head _)) y my).2
        rw [← anc_hgt Q ay, t4 ay rp]
        by_cases b : x.2.1 = n.chain.length - d
        · have ce := c.cells f
          have : Fact.v (x.1.vpub oo P (an.word oo P) (x.1.As.length - 1)) ∈ z.tab.map Prod.fst := restrict_fst r2 ▸
            (facts_iff c.d.ok).2 ⟨_, sp.mem_iff.1 (List.mem_map_of_mem mx), _, (by omega : _ < x.1.As.length), .inl rfl⟩
          obtain ⟨t, mt, et⟩ := List.mem_map.1 this
          have sm : ∀ x' ∈ ents k, ∀ a' j, x.1.vpub oo P (an.word oo P) (x.1.As.length - 1) = x'.1.vpub oo P a' j → x'.2 = x.2 := fun x' m' _ _ q => by
            refine hp.elim (fun n => (pk _ (pack?_mem p)).2 n x' m' x mx) fun tw => ?_
            have tw' := (Bool.or_eq_true_iff.1 (List.all_eq_true.1 tw u (.head _))).resolve_left (by simp [zero u (.head _)])
            obtain ⟨y', my', f'⟩ := (c.pm p).r x' m'
            have := c.last_cell f f' q
            exact (c.anc_iff f' f (c.l.idx u (zero u (.head _)) y' my') (c.l.idx u (zero u (.head _)) y my)).1 (Eq.symm (by simpa [this.1, this.2] using List.all_eq_true.1 (List.all_eq_true.1 tw' y my) y' my'))
          rcases runSteps_tab1 r1 t (restrict_sub r2 t mt) with q | ⟨_, q, o⟩
          · have := List.mem_map_of_mem (f := Prod.fst) q
            rw [List.flatMap_singleton, (c.inv.pack k (pack?_mem p)).cov.1, et] at this
            obtain ⟨x', m', _, _, q | q⟩ := (facts_iff c.d.ok).1 this <;> try cases q
            have : an.word oo P = x'.2.2 := congrArg VPub.anc (Fact.v.inj q)
            exact (ne (rp.symm.trans ((c.one_cls ay (by rw [t3, this, sm x' m' _ _ (Fact.v.inj q), ← b])).trans t1.1))).elim
          · obtain ⟨_, ml, q⟩ := List.mem_flatten.1 q
            obtain ⟨x', m', g'⟩ := LedgerRules.mapM_mem hs _ ml
            obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.1 g'
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 q
            obtain ⟨m', ne'⟩ := List.mem_filter.1 m'
            have o : postF oo P (an.word oo P, l) [.v (x'.1.vpub oo P x'.2.2 j)] = some (.v _) := (o _ _ rfl).trans (congrArg some et)
            rw [postF] at o; split at o
            · rw [sm x' m' (an.word oo P) j (Fact.v.inj (Option.some.inj o)).symm] at ne'
              exact absurd b (bne_iff_ne.1 ne')
            · cases o
        · obtain ⟨_, ml, g'⟩ := mapM_of hs (List.mem_filter.2 ⟨mx, by simpa using b⟩)
          obtain ⟨l, gl, rfl⟩ := Option.map_eq_some_iff.1 g'
          obtain ⟨a0, _, q0, q1, lt', _, un⟩ := lift_valid c.d.ok (c.node hn).1.spec.anc gl
          cases e0.symm.trans q1
          have po : (postF oo P _ _).isSome = true := runSteps_post r1 (List.mem_flatten.2 ⟨_, ml, List.mem_map_of_mem (List.mem_range.2 (c.cells f))⟩)
          rw [postF, un] at po
          split at po
          · exact ⟨⟨Nat.le_of_lt lt', a0, q0, Option.some.inj ‹_›⟩, Nat.le_of_lt lt', lift_idx gl⟩
          · cases po
      have dl := (List.getElem?_eq_some_iff.1 ha).1
      simp only [aggB, aggL, N.1, List.getD_eq_getElem?_getD, show n.path[d]? = _ from ha, Option.getD_some, t2, c.x_eq, Bool.true_or,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, bne_iff_ne, List.forall_mem_map, (c.node hn).2.2.1]
      refine ⟨⟨by rw [N.2.1.len.2.2] at dl; omega, fun y ⟨m, ne⟩ => ⟨(mv y m ne).1, (mv y m ne).2.2⟩⟩,
        (c.pm p).map fun _ _ ⟨r, x, st, c, i, f, pv, _⟩ => ⟨r, x, st, c, i, f, pv, t3⟩,
        fun _ => List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => rfl, fun y m => ?_⟩
      refine ⟨Nat.le_trans (c.l.idx u (zero u (.head _)) y m).1 ?_, t1.1⟩
      rw [c.x_eq]; refine P.x_mono ?_
      by_cases ne : y.2 = CoreLeakView.cls s z.anchor
      · rw [ne]; exact Nat.le_refl _
      · exact Nat.le_trans (mv y m ne).2.1 (Nat.le_of_eq t1.2.symm)
  have no : (∀ u ∈ args, (s.t.pack u).2 = 0) → aggB g s tip false op args = true → ∃ z, res = some z := fun zero b => by
    obtain ⟨ks, mk⟩ := Option.isSome_iff_exists.1 (mapM_isSome (g := w.pack?) fun u m => Option.isSome_iff_ne_none.2 fun e => Q.no u e (zero u m))
    have A := all2_mapM mk
    have hk : ∀ k ∈ ks, some k ∈ w.packs := fun k m => let ⟨_, _, p⟩ := all2_r A k m; pack?_mem p
    refine Exists.imp (fun z u => (rs z).2 ⟨ks, mk, u⟩) ?_
    cases op with
    | merge =>
      cases A with
      | nil => cases b
      | cons p A =>
        rw [aggB, c.dl.cap.2.2.2.2.1] at b
        exact c.pick_any cl hk (.inl rfl) (by rw [agg, Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 b).imp_right (on (fl (.cons p A)) (ix zero)).1)]; rfl)
    | cut =>
      cases A with
      | nil => cases b
      | cons p A => exact c.pick_any cl hk (.inr rfl) rfl
    | lift d =>
      rcases A with _ | ⟨p, _ | _⟩ <;> try cases b
      simp only [aggB, N.1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, (c.node hn).2.2.1] at b
      obtain ⟨j, ha⟩ : ∃ j, n.path[d]? = some j := ⟨_, List.getElem?_eq_getElem (by rw [N.2.1.len.2.2]; omega)⟩
      obtain ⟨an, e0, t1, t2, t3, t4⟩ := tg ha
      simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some, t2, c.x_eq, List.all_eq_true, List.mem_filter, bne_iff_ne,
        Bool.and_eq_true, decide_eq_true_eq, CoreLeakView.Dial.exp, c.dl.ep.1, c.dl.ep.2.2.1, c.dl.ep.2.2.2.1] at b
      refine c.lift_any cl hn (pack?_mem p) ha (by rw [vl]) e0 fun x mx => ?_
      obtain ⟨y, my, _, _, _, _, _, _, _, ay⟩ := (c.pm p).r x mx
      by_cases ne : y.2 = CoreLeakView.cls s j
      · have := Option.some.inj (t3.symm.trans (ne ▸ ay))
        rw [← this]; exact ⟨⟨an, e0, rfl⟩, fun z => (z rfl).elim⟩
      · have p1 := b.1.2 y ⟨my, ne⟩; have p2 := b.2 y ⟨my, ne⟩
        rw [← anc_hgt Q ay] at p1 p2; rw [t4 ay (c.l.idx _ (zero _ (.head _)) y my).2] at p1
        have := P.x_lo (n.chain.length - d)
        rw [vl, ← p2.2]
        exact ⟨p1.1.2, fun z => ⟨by omega, p1.2, by omega, p2.1⟩⟩
  have ag := agg_no (g := g) Q.own w.packs.length a tip op args res.isSome
  have main : (why [(aggB g s tip res.isSome op args, 64)] (args.map fun v => (s.t.pack v).2) == 0) = true ↔ res.isSome = true := by
    simp only [beq_iff_eq, why_zero, List.forall_mem_singleton, List.forall_mem_map, Nat.reduceEqDiff, or_false]
    cases res with
    | none => exact ⟨fun b => (nomatch no b.2 b.1), nofun⟩
    | some z => exact ⟨fun _ => rfl, fun _ => ⟨(yes z rfl).2.1, (yes z rfl).1⟩⟩
  obtain ⟨k, lo⟩ := low_agg (g := g) Q.own w.packs.length a tip op args res.isSome
  refine ⟨⟨_, ev, vd_of rfl ag main, fun _ => ?_⟩, fun z m => (List.mem_append.1 (vp ▸ m)).elim (pk z)
    fun m => (yes z (List.mem_singleton.1 m).symm).2.2.2.1⟩
  rw [lo] at ag ⊢
  refine ⟨fun z e u _ k' p => ?_, fun _ x => c.l.frame x fr ⟨rfl, rfl, rfl⟩ (idx_add c.l (Q.len.2.1.trans Q.len.1.symm) fun z => ?_)⟩
  · rw [World.pack?, vp, List.getElem?_concat_length] at e
    rw [ents_new Q]
    exact c.same_pack (c.pm p) (yes z e).2.2.1 (pk _ (pack?_mem p)).1 (yes z e).2.2.2.1.1 (c.l.idx u (Q.yes _ _ p).1) (yes z e).2.2.2.2
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (main.1 ((Option.some.inj (Option.some.inj ag)).symm.trans (beq_iff_eq.2 z)))
    exact (yes y e).2.2.2.2
end Cv
end LedgerRules.Priv.DeliverySim
