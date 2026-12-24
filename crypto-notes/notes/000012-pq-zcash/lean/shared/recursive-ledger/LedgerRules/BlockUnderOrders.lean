import LedgerRules.ProveMoveOrders
/-! Blocks under the two orders. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.BlindTight
open List
variable {W : Type} [DecidableEq W]
section
variable {c : Core W} (E : Env W) (w : World c)
def bmail (xs : List (Exec c)) := xs.flatMap fun x => (madeBy w x.head).filterMap fun m => (acctOf c E (c.owner m)).map fun a => (a, m, w.nodes.length)
def bchg (xs : List (Exec c)) : World c := w.nameChg (xs.flatMap fun x => x.mv.ins.map sv ++ x.mv.outs ++ x.mv.chg)
def bw (xs : List (Exec c)) : World c := ((bchg w xs).name (xs.flatMap (·.mv.ins) ++ (bmail E w xs).map (·.2.1))).nameS
  (xs.flatMap fun x => (x.mv.outs ++ x.mv.chg).map fun s => ⟨s.1, none, none, none⟩)
def bform (ch : List c.Blk) (b : c.Blk) (y : Exec c × c.Tx) : IForm :=
  let r := planOf w y.1.head.txid
  let f (l : List INote) := if r.isSome then [] else l
  ⟨r, verOf w y.2, c.tagOf ch b y.2, y.1.head.fee, y.1.head.pub, f (y.1.mv.ins.map (nm E w)), f (y.1.mv.outs.map (nmS E w)), f (y.1.mv.chg.map (nmS E w)),
    y.1.head.ext, 0⟩
/-- forms with their places, if the coalition wrote or mixed the block -/
def bpos (mx : Bool) (l : List IForm) : List IForm := l.zipIdx.map fun y => { y.1 with pos := if mx then y.2 else 0 }
def fle (a b : IForm) : Bool := (a.plan.map (· + 1)).getD 0 ≤ (b.plan.map (· + 1)).getD 0
def bfin (u : World c) (xs : List (Exec c)) (tip : Nat) (b : c.Blk) (packs : List Nat) (hon : Bool) (z : Node c × Tab c × List (W × W)) : World c :=
  World.emit { u with nodes := u.nodes ++ [z.1], inbox := u.inbox ++ bmail E w xs, KF := z.2.1 ++ u.KF, KS := z.2.2 ++ u.KS,
                      KC := xs.map (·.head.txid) ++ u.KC }
    (.block w.nodes.length tip (epochAt c z.1) packs ((bpos (!hon || packs.any w.taint.contains) ((xs.zip (c.txs b)).map (bform E u z.1.chain.tail b))).mergeSort fle) hon true)
    (.list [.n tip, .list (packs.filterMap fun v => (u.pack? v).map fun k => relW E k.rel), c.docBlk b, .bag ((owed E u (c.txs b)).map c.docNote)])
def btry (tip b tab held) (packs : List Nat) (hon : Bool) :=
  if coinsOk (if hon then (packs.filterMap w.pack?).flatMap (·.oks) else w.KC) (c.txs b) then extend E w tip b tab held else none
def bno (tip : Nat) (b : c.Blk) (packs : List Nat) (hon : Bool) : World c :=
  w.emit (.block 0 tip (((w.nodes[tip]?).map (nextEpoch c)).getD 0) packs [] hon false) (if hon then .n 0 else .list [.n tip, c.docBlk b])
def bxs (z : Node c × Tab c × List (W × W)) := z.1.exec.filter (·.node == w.nodes.length)
theorem bw_eq (xs) : bw E w xs = { w with names := (bw E w xs).names } := by
  obtain ⟨s, e⟩ := chg_eq w (xs.flatMap fun x => x.mv.ins.map sv ++ x.mv.outs ++ x.mv.chg); unfold bw bchg; rw [e]; rfl
theorem addBlock_eq (tip b tab held packs hon) : addBlock E w tip b tab held packs hon =
    ((btry E w tip b tab held packs hon).map fun z => bfin E w { w with names := (bw E w (bxs w z)).names } (bxs w z) tip b packs hon z).getD
      (bno w tip b packs hon) := by
  unfold addBlock btry
  generalize (if coinsOk (c := c) _ _ = true then extend E w tip b tab held else none) = z
  rcases z with _ | z; rfl
  obtain ⟨s, e⟩ := chg_eq w ((bxs w z).flatMap fun x => x.mv.ins.map sv ++ x.mv.outs ++ x.mv.chg)
  rw [Option.map_some, Option.getD_some, bfin, bpos, zipIdx_map, map_map]; unfold bw bchg; dsimp only; erw [e]; rfl
theorem bpos_no {α} {g : α → IForm} (h : ∀ x, (g x).pos = 0) (l : List α) : bpos false (l.map g) = l.map g := by
  rw [bpos, zipIdx_map, map_map]; conv => rhs; rw [← zipIdx_map_fst 0 l, map_map]
  exact map_congr_left fun y _ => by rw [Function.comp, Function.comp, if_neg nofun, ← h y.1]; rfl
def mkX (n : Node c) (b : c.Blk) (tb : Tab c) (t : c.Tx) : Exec c :=
  ⟨c.head t, c.moves b (look tb) t, w.nodes.length, nextEpoch c n, (planOf w (c.head t).txid).isSome⟩
def mkN (n : Node c) (b : c.Blk) (st : c.St) (tb : Tab c) : Node c :=
  ⟨w.nodes.length :: n.path, b :: n.chain, st, n.exec ++ (c.txs b).map (mkX w n b tb), ((c.txs b).map (mkX w n b tb)).all (·.planned)⟩
variable {E w}
theorem bxs_mk {G} (i : Inv E w G) {j : Nat} {n} (e : w.nodes[j]? = some n) (b st tb y) : bxs w (mkN w n b st tb, y) = (c.txs b).map (mkX w n b tb) := by
  have : ∀ {ls j n}, Wch E w ls j n → j < w.nodes.length → ∀ x ∈ n.exec, x.node < w.nodes.length := fun k => by
    induction k with
    | nil => exact fun _ => nofun
    | cons _ lt _ _ _ _ _ _ _ _ ih => exact fun a => all_app (ih (by omega)) (forall_mem_map.2 fun _ _ => a)
  obtain ⟨ls, k⟩ := i.node j n e
  have := this k (List.getElem?_eq_some_iff.1 e).1
  simp only [bxs, mkN, filter_append]
  rw [filter_eq_nil_iff.2 fun x m => by have := this x m; simp; omega, filter_eq_self.2 (forall_mem_map.2 fun _ _ => by simp [mkX])]; rfl
theorem extOk_perm {n : Node c} {a b} (p : a ~ b) : extOk w n b = extOk w n a := by
  unfold extOk; dsimp only; rw [← p.all_eq]; congr 1; funext x; rw [(p.filter _).length_eq]
end
variable {c : Core W} {F F' : Alt c} {B : ParOrders c} {w : World (alt c F)} {E : Env W} {l : W → W → Bool}
  {kf : Tab (alt c F')} {pk : List (Option (PackRec (alt c F')))} {dk : List (Nat × c.Disk × Tab (alt c F'))} {G : Ghost (alt c F)} {G' : Ghost (alt c F')}
theorem extOk_put {X : Loose (alt c F')} (n hs) : extOk (put w X) (reN F' n) hs = extOk w n hs := by
  unfold extOk; dsimp only; rw [map_map]; rfl
theorem put_nm {X : Loose (alt c F')} (h : X.names = w.names.map (reA F')) : nm (reE E l) (put w X) = nm E w := funext fun _ => put_nmS h _
theorem f2_map {α β} (f : α → β) : ∀ l : List α, F2 (fun a b => b = f a) l (l.map f) | [] => .nil | _ :: l => .cons rfl (f2_map f l)
theorem Sim.bchg {w'} (s : Sim (F' := F') B w w') (xs) : Sim B (bchg w xs) (bchg w' (xs.map (reX F'))) := by
  unfold BlindTight.bchg; rw [flatMap_map]; exact s.nameChg _
variable (h : Blind F F' E B) (t : Tight B w (tl w kf pk dk)) (i : Inv E w G) (i' : Inv (reE E l) (put w (tl w kf pk dk)) G')
include t
theorem fm_packs (vs : List Nat) : F2 (KR B) (vs.filterMap w.pack?) (vs.filterMap (put w (tl w kf pk dk)).pack?) := by
  induction vs with
  | nil => exact .nil
  | cons v _ ih =>
    have := t.pack v; rw [filterMap_cons, filterMap_cons]
    generalize w.pack? v = a at this; generalize World.pack? _ v = b at this
    cases this with | none => exact ih | some r => exact .cons r ih
theorem rels (vs : List Nat) : (vs.filterMap fun v => ((put w (tl w kf pk dk)).pack? v).map fun k => relW E k.rel) =
    vs.filterMap fun v => (w.pack? v).map fun k => relW E k.rel := by
  rw [← map_filterMap, ← map_filterMap]; exact (fm_packs t vs).map_eq fun _ _ _ _ r => congrArg _ r.rel
theorem btry2 {S tip b b' tab tab' held packs hon} (p : c.txs b ~ c.txs b')
    (k : OR S (extend E w tip b tab held) (extend (reE E l) (put w (tl w kf pk dk)) tip b' tab' held)) :
    OR S (btry E w tip b tab held packs hon) (btry (reE E l) (put w (tl w kf pk dk)) tip b' tab' held packs hon) := by
  unfold btry; simp only [flatMap_def]
  rw [(fm_packs t packs).map_eq fun _ _ _ _ r => r.oks, show ∀ o, coinsOk (c := alt c F') o (c.txs b') = coinsOk (c := alt c F) o (c.txs b) from fun _ => p.symm.all_eq]
  show OR S (ite (coinsOk (c := alt c F) ?x _ = true) _ _) (ite (coinsOk (c := alt c F) ?x _ = true) _ _)
  cases coinsOk (c := alt c F) _ _; exact .none; exact k
theorem bno2 (tip b b' packs hon) (e : hon = false → b' = b) : Post B (bno w tip b packs hon) (bno (put w (tl w kf pk dk)) tip b' packs hon) :=
  t.sim.emit' (by rw [t.node]; cases w.nodes[tip]? <;> rfl) (by cases hon; rw [e rfl]; rfl)
theorem mail_put (xs) : bmail (reE E l) (put w (tl w kf pk dk)) (xs.map (reX F')) = bmail E w xs := by
  simp only [bmail, flatMap_map, put_madeBy, t.nlen]; rfl
include h i i'
/-- a block written in words on which the orders agree -/
theorem block_same (ok : ∀ n ∈ w.nodes, B.Ok n.chain n.st) {tip b tab tab' held packs hon} (q : B.CB b) (v : Valid tab) (v' : Valid tab')
    (e : FEq tab tab') : Post B (addBlock E w tip b tab held packs hon) (addBlock (reE E l) (put w (tl w kf pk dk)) tip b tab' held packs hon) := by
  have : OR (fun z z' => z'.1 = reN F' z.1 ∧ FEq z.2.1 z'.2.1 ∧ z'.2.2 = z.2.2 ∧ Ch B z.1.chain) (extend E w tip b tab held)
      (extend (reE E l) (put w (tl w kf pk dk)) tip b tab' held) := OR.img (t.node tip) fun n en => by
    rw [show (alt c F').apply (reN F' n).st b = (alt c F).apply n.st b from h.apply (ok n (mem_of_getElem? en)) (t.chain en) q]
    refine OR.same fun ⟨st, fs, ss⟩ _ => (restrictAlt (fun _ => .rfl) fun f _ => e f).bind fun tb tb' a a' r => OR.guard (by rw [extOk_put]; rfl) fun _ =>
      .some ⟨?_, fun f => by rw [r.1, r.2], rfl, forall_mem_cons.2 ⟨q, t.chain en⟩⟩
    show mkN (put w _) (reN F' n) b st tb' = reN F' (mkN w n b st tb)
    have : mkX (put w (tl w kf pk dk)) (reN F' n) b tb' = reX F' ∘ mkX w n b tb := funext fun x => by
      simp only [mkX, put_planOf, t.nlen]; erw [h.moves b x tb tb' (v.sub a) (v'.sub a') (r.2.trans r.1.symm)]; rfl
    simp only [mkN, this, t.nlen, reN, map_append, map_map, all_map]; rfl
  rw [addBlock_eq, addBlock_eq]
  have := btry2 (packs := packs) (hon := hon) t (.refl _) this
  generalize btry E w _ _ _ _ _ _ = z at this; generalize btry (reE E l) _ _ _ _ _ _ _ = z' at this
  cases this with
  | none => exact bno2 t _ _ _ _ _ fun _ => rfl
  | @some z z' r =>
    obtain ⟨n, tb, ss⟩ := z; obtain ⟨_, tb', ss'⟩ := z'; dsimp only at r; obtain ⟨rfl, r2, r3, r4⟩ := r; subst ss'
    have x : bxs (put w (tl w kf pk dk)) (reN F' n, tb', ss) = (bxs w (n, tb, ss)).map (reX F') := by simp only [bxs, t.nlen, filter_map]; rfl
    dsimp only [Option.map_some, Option.getD_some]; rw [x]
    generalize bxs w _ = xs
    have s : (bw (reE E l) (put w (tl w kf pk dk)) (xs.map (reX F'))).names = (bw E w xs).names.map (reA F') := by
      obtain ⟨X, a, u⟩ := ((t.sim.bchg xs).name (xs.flatMap (·.mv.ins) ++ (bmail E w xs).map (·.2.1)) none none).nameS
        (xs.flatMap fun x => (x.mv.outs ++ x.mv.chg).map fun s => ⟨s.1, none, none, none⟩)
      refine Eq.trans ?_ ((congrArg World.names a).trans u.names)
      simp only [bw, mail_put t, flatMap_map, map_flatMap, map_map]; rfl
    rw [s]; generalize (bw E w xs).names = ns
    have u : Tight B { w with names := ns } (tl { w with names := ns } kf pk dk) := { t with names := rfl }
    unfold bfin; rw [mail_put t, t.nlen, map_map]
    refine Sim.emit' ?_ ?_ ?_
    · exact .of (kf := tb' ++ kf) (pk := pk) (dk := dk) (by simp only [put, map_append]; rfl) (r2.app t.KF) t.packs t.disks t.qK (all_app t.qN (all_one r4)) t.pi
    · rw [zip_map_left, map_map]
      refine congrArg (fun f => Ev.block _ _ _ _ (mergeSort (bpos _ (map f _)) fle) _ _) (funext fun y => ?_)
      show bform (reE E l) (put { w with names := ns } (tl { w with names := ns } kf pk dk)) _ b (reX F' y.1, y.2) = _
      simp only [bform, put_planOf, u.verOf, show nmS (reE E l) (put _ _) = _ from funext (put_nmS u.names),
        put_nm u.names]
    · erw [rels t, put_owed (w := { w with names := ns }) (X := tl { w with names := ns } kf pk dk)]; rfl
theorem s_forge (ok : ∀ n ∈ w.nodes, B.Ok n.chain n.st) (tip b st) (cs : CS B st) (q : B.CB b) : Goal B E l w (tl w kf pk dk) (.forge tip b st) := OR.guard .rfl fun g =>
  (hostile h t i i' st cs).bind fun _ _ _ _ r => .some (block_same h t i i' ok q r.2.1 r.2.2 r.1)
omit h t i i' in
theorem pw_inj {α β} {f : α → β} {s : List α} (p : s.Pairwise fun a b => f a ≠ f b) {x y} (a : x ∈ s) (b : y ∈ s) (e : f x = f y) : x = y := by
  induction p with
  | nil => cases a
  | cons k _ ih => cases a with
    | head => cases b with | head => rfl | tail _ b => exact absurd e (k _ b)
    | tail _ a => cases b with | head => exact absurd e.symm (k _ a) | tail _ b => exact ih a b
omit h t i i' in
theorem sort_forms {α} {a b : List α} (p : a ~ b) (g : α → IForm) (u : ∀ x ∈ a, ∀ y ∈ a, (g x).plan = (g y).plan → x = y) :
    (b.map g).mergeSort fle = (a.map g).mergeSort fle := by
  have s : ∀ z : List IForm, (z.mergeSort fle).Pairwise (fle · · = true) := pairwise_mergeSort
    (fun a b c x y => by simp only [fle, decide_eq_true_eq] at *; omega) fun a b => by simp only [fle, Bool.or_eq_true, decide_eq_true_eq]; omega
  refine (((mergeSort_perm ..).trans (p.symm.map g)).trans (mergeSort_perm ..).symm).eq_of_pairwise (fun x y mx my e f => ?_) (s _) (s _)
  obtain ⟨x, nx, rfl⟩ := mem_map.1 (mem_mergeSort.1 mx); obtain ⟨y, ny, rfl⟩ := mem_map.1 (mem_mergeSort.1 my)
  rw [u x (p.symm.subset nx) y ny]
  simp only [fle, decide_eq_true_eq] at e f
  cases hx : (g x).plan <;> cases hy : (g y).plan <;> simp [hx, hy] at e f ⊢; omega
theorem s_mine (ok : ∀ n ∈ w.nodes, B.Ok n.chain n.st) (tip vs)
    (pl : ∀ k, some k ∈ w.packs → k.hon = true → ∀ x ∈ c.packTxs k.pack, (planOf w (c.head x).txid).isSome = true)
    (tn : ∀ v, step E w (.mine tip vs) = some v → ∀ n ∈ v.nodes, (n.exec.map (·.head.txid)).Nodup) :
    Goal B E l w (tl w kf pk dk) (.mine tip vs) := OR.img (t.node tip) fun n e => OR.guard .rfl fun mx => by
  have := t.packs? vs
  generalize u : vs.mapM w.pack? = a at this; generalize u' : mapM (m := Option) _ vs = a' at this
  cases this with
  | none => exact .some (t.sim.emit _ _)
  | @some ks ks' q =>
    refine .some ?_
    replace tn := tn (addBlock E w tip (F.mkBlk n.chain (ks.map (·.pack))) (ks.flatMap (·.tab)) _ vs true) (by
      show (w.nodes[tip]? >>= _) = _; rw [e]; show ((guard (mixOk w vs = true) : Option Unit) >>= _) = _; rw [(guard_some (u := ())).2 mx, u]; rfl)
    obtain ⟨c1, v1⟩ := tabs_clm i (mapM_pack u); obtain ⟨c2, v2⟩ := tabs_clm i' (mapM_pack u')
    have cp := clm_perm h q
    have fe : FEq (ks.flatMap (·.tab)) (ks'.flatMap (·.tab)) := fun f => by rw [c1, c2]; exact cp.mem_iff
    erw [held_nil h ks] at tn ⊢; erw [held_nil h ks']
    obtain ⟨s, sp, s1, s2⟩ := h.blk n.chain (ks.map (·.pack)) _ (.head _); obtain ⟨s', sp', s1', s2'⟩ := h.blk n.chain (ks'.map (·.pack)) _ (.tail _ (.head _))
    by_cases z : Ps B (ks.map (·.pack)) ∧ ((c.txs (F.mkBlk n.chain (ks.map (·.pack)))).map (c.head · |>.txid)).Nodup
    · rw [q.map_eq (g := (·.pack)) (f := (·.pack)) fun k m _ _ r => (h.pr r.pr).2.2.2.2.2 (z.1 _ (mem_map_of_mem m))]
      refine Eq.mpr (congrArg (fun b => Post B _ (addBlock _ _ tip b _ _ _ _)) (h.mk' n.chain _ z.1 z.2)) ?_
      exact block_same h t i i' ok (h.cb _ _ z.1) v1 v2 fe
    have mx := mixed t mx u
    have pr : F2 B.PR (ks.map (·.pack)) (ks'.map (·.pack)) := q.map fun _ _ _ _ r => r.pr
    have ap := h.applyP n.chain n.st pr
    have wd : WEq (c.docBlk (F.mkBlk n.chain (ks.map (·.pack)))) (c.docBlk (F'.mkBlk n.chain (ks'.map (·.pack)))) := by
      rw [s2, s2']; exact ((WEq.bag (sp.map _)).trans (.set (.list (pr.map fun _ _ _ _ r => (h.pr r).2.2.1)))).trans (.bag (sp'.symm.map _))
    have tp : c.txs (F.mkBlk n.chain (ks.map (·.pack))) ~ c.txs (F'.mkBlk n.chain (ks'.map (·.pack))) := by
      rw [s1, s1']; exact ((sp.flatMap_right _).trans (pr.flat fun _ _ _ _ r => (h.pr r).2.1)).trans (sp'.symm.flatMap_right _)
    have pl : ¬ Ps B (ks.map (·.pack)) → ∀ x ∈ c.txs (F.mkBlk n.chain (ks.map (·.pack))), (planOf w (c.head x).txid).isSome = true := fun np x m => by
      split at mx; exact absurd mx np
      rw [s1, (sp.flatMap_right _).mem_iff, flatMap_map] at m; obtain ⟨k, mk, m⟩ := mem_flatMap.1 m
      exact pl k (mapM_pack u k mk) (all_eq_true.1 mx k mk) x m
    clear s1 s1' s2'
    change Post B (addBlock E w tip (F.mkBlk n.chain _) ..) (addBlock _ _ tip (F'.mkBlk n.chain _) ..)
    change ∀ n' ∈ (addBlock E w tip (F.mkBlk n.chain _) ..).nodes, _ at tn
    generalize F.mkBlk n.chain (ks.map _) = b at *; generalize F'.mkBlk n.chain (ks'.map _) = b' at *
    have : OR (fun y y' => ∃ st tb st' tb', y = (mkN w n b st tb, tb, []) ∧ y' = (mkN (put w (tl w kf pk dk)) (reN F' n) b' st' tb', tb', []))
        (extend E w tip b (ks.flatMap (·.tab)) []) (extend (reE E l) (put w (tl w kf pk dk)) tip b' (ks'.flatMap (·.tab)) []) :=
      OR.img (t.node tip) fun _ en => by
        cases e.symm.trans en
        refine ap.bind fun ⟨st, _, _⟩ ⟨st', _, _⟩ _ _ ⟨⟨a0, a⟩, a0', a'⟩ => ?_
        cases a; cases a'
        exact (restrictAlt (fun _ => ((a0.trans cp).trans a0'.symm).mem_iff) fun f _ => fe f).bind fun tb tb' _ _ _ =>
          OR.guard (by rw [extOk_put, extOk_perm (tp.map _)]; rfl) fun _ => .some ⟨_, _, _, _, rfl, rfl⟩
    rw [addBlock_eq] at tn ⊢; rw [addBlock_eq]
    have := btry2 (packs := vs) (hon := true) t tp this
    generalize btry E w _ _ _ _ _ _ = y at this tn; generalize btry (reE E l) _ _ _ _ _ _ _ = y' at this
    cases this with
    | none => exact bno2 t _ _ _ _ _ nofun
    | some r =>
      obtain ⟨st, tb, st', tb', rfl, rfl⟩ := r
      have nd := tn _ (mem_append_right _ (.head _))
      replace z : ¬ Ps B (ks.map (·.pack)) := fun y => z ⟨y, by
        have := nd; simp only [mkN, map_append, map_map] at this; exact (nodup_append.1 this).2.1⟩
      replace pl := pl z
      have nt : (!true || vs.any w.taint.contains) = false := by split at mx; exact absurd mx z; exact Bool.eq_false_iff.2 ‹_›
      dsimp only [Option.map_some, Option.getD_some]
      rw [bxs_mk i e, bxs_mk i' ((t.node tip).trans (congrArg _ e))]
      generalize (bw E w _).names = ns; generalize (bw (reE E l) _ _).names = ns'
      let g (x : c.Tx) : IForm := ⟨planOf w (c.head x).txid, verOf w x, c.tagOf n.chain b x, (c.head x).fee, (c.head x).pub, [], [], [], (c.head x).ext, 0⟩
      have zz : ∀ {α β} (f : α → β) (s : List α), (s.map f).zip s = s.map fun x => (f x, x) := fun f s => by induction s <;> simp [*]
      unfold bfin; rw [zz, zz, map_map, map_map, map_map, map_map, map_congr_left (l := c.txs b) (g := g) fun x m => by
          show bform E { w with names := ns } n.chain b (mkX w n b tb x, x) = _
          simp only [bform, show (planOf { w with names := ns } (mkX w n b tb x).head.txid).isSome = true from pl x m]; rfl,
        map_congr_left (l := c.txs b') (g := g) fun x m => by
          show bform (reE E l) (put w { tl w kf pk dk with names := ns' }) n.chain b' (mkX _ _ b' tb' x, x) = _
          simp only [bform, put_planOf, show (planOf w (mkX (put w (tl w kf pk dk)) (reN F' n) b' tb' x).head.txid).isSome = true from pl x (tp.symm.subset m),
            show verOf (put w { tl w kf pk dk with names := ns' }) x = verOf w x from t.verOf x, h.tag n.chain b b']; rfl,
        nt, show (!true || vs.any (put w (tl w kf pk dk)).taint.contains) = false from nt, bpos_no fun _ => rfl, bpos_no fun _ => rfl, sort_forms tp g fun x mx y my a => ?_, t.nlen]
      · erw [rels t, put_owed (w := { w with names := ns }) (X := { tl w kf pk dk with names := ns' })]
        refine post_emit (X := ⟨_, _, _, _, _, _, _, _, _⟩) rfl ((nr_re _).snoc ⟨rfl, ?_⟩) (.cons (.refl _) (.cons (.refl _) (.cons wd
          (.cons (.bag ((tp.flatMap_right _).map _)) (.refl _))))) fun a => absurd (fun k m => a _ _ s _ (by rw [← s2]) k (sp.symm.subset m)) z
        simp only [mkN, map_append, map_map]; exact (tp.map _).append_left _
      · simp only [mkN, map_append, map_map] at nd
        have nd := pairwise_map.1 (pairwise_append.1 nd).2.1
        obtain ⟨r, a1⟩ := Option.isSome_iff_exists.1 (pl x mx)
        have id : ∀ {j}, planOf w j = some r → (w.plans[r]?).any (·.any (·.id == some j)) = true := fun a => by
          obtain ⟨lt, p, _⟩ := findIdx?_eq_some_iff_getElem.1 a; rw [getElem?_eq_getElem lt]; exact p
        have e1 := id a1; have e2 := id (a.symm.trans a1 : planOf w (c.head y).txid = some r)
        have : (c.head x).txid = (c.head y).txid := by
          revert e1 e2; rcases w.plans[r]? with _ | _ | p <;> simp; intro a b; exact Option.some.inj (a.symm.trans b)
        exact pw_inj (f := fun x => (c.head x).txid) nd mx my this
end LedgerRules.Criterion.TwoOrders.BlindTight
namespace LedgerRules.Criterion.TwoOrders.BlindTight
open List
variable {W : Type} [DecidableEq W]
variable {c : Core W} {F F' : Alt c} {B : ParOrders c} {E : Env W} {l : W → W → Bool}
/-- of every reachable world: states follow chains, honest packs hold planned bodies, an id is mined once a branch -/
structure Fine (B : ParOrders c) (w : World (alt c F)) : Prop where
  ok : ∀ n ∈ w.nodes, B.Ok n.chain n.st
  pl : ∀ k, some k ∈ w.packs → k.hon = true → ∀ x ∈ c.packTxs k.pack, (planOf w (c.head x).txid).isSome = true
  tn : ∀ n ∈ w.nodes, (n.exec.map (·.head.txid)).Nodup
def CM (B : ParOrders c) : Move (alt c F) → Prop
  | .answer _ _ _ st _ => CS B st | .forge _ b st => CS B st ∧ B.CB b | .offer k st => CS B st ∧ B.CP k ∧ B.T | _ => True
theorem step2 (h : Blind F F' E B) {w : World (alt c F)} {w' G G' m} (s : Sim B w w') (i : Inv E w G) (i' : Inv (reE E l) w' G') (f : Fine B w)
    (f' : ∀ v, step E w m = some v → Fine B v) (nd : ∀ p d, m ≠ .reveal (.disk p d)) (cm : CM B m) : OR (Post B) (step E w m) (step (reE E l) w' (reM F' m)) := by
  obtain ⟨X, rfl, t⟩ := s; obtain ⟨kf, pk, dk, rfl⟩ : ∃ kf pk dk, X = tl w kf pk dk := ⟨_, _, _, t.tl⟩
  cases m with
  | plan => exact s_plan h t .. | part => exact s_part h t .. | join => exact s_join h t .. | press => exact s_press h t ..
  | pressX => exact s_pressX h t .. | prove => exact s_prove h t i i' .. | job => exact s_job h t .. | send => exact s_send h t i i' ..
  | agg => exact s_agg h t i i' .. | ask => exact s_ask h t .. | serve => exact s_serve h t .. | answer => exact s_answer h t i i' _ _ _ _ _ cm
  | mine => exact s_mine h t i i' f.ok _ _ f.pl fun v e => (f' v e).tn | forge => exact s_forge h t i i' f.ok _ _ _ cm.1 cm.2
  | offer => exact s_offer h t i i' _ _ cm.1 cm.2.1 cm.2.2 | deliver => exact s_deliver h t .. | credit => exact s_credit h t ..
  | reveal x => exact s_reveal h t x fun p d e => nd p d (e ▸ rfl) | nop => exact s_nop h t
theorem runsBlind (h : Blind F F' E B) (fine : ∀ ms w, run E (World.start (alt c F)) ms = some w → Fine B w) :
    ∀ (ms : List (Move (alt c F))) w, run E (World.start _) ms.reverse = some w → (∀ p d, .reveal (.disk p d) ∉ w.ev) → (∀ y ∈ (w.ev.zip w.view).tail, CD B y.1 y.2) → (∀ m ∈ ms, CM B m) →
    ∃ w', run (reE E l) (World.start _) (ms.map (reM F')).reverse = some w' ∧ Post B w w'
  | [], _, r, _, _, _ => by
    cases r
    exact ⟨_, rfl, rfl, rfl, .nil, fun _ => rfl, fun _ => .of rfl (fun _ => .rfl) .nil .nil (fun z => absurd rfl z) (all_one nofun) ⟨nofun, nofun, nofun⟩⟩
  | m :: ms, w, r, nd, cl, cm => by
    have r0 := r; rw [run_snoc] at r; obtain ⟨u, ru, s⟩ := bind_some r
    obtain ⟨e, d, a, ⟨b, _⟩, t⟩ := step_said s
    rw [a] at nd; rw [a, b] at cl
    obtain ⟨u', ru', p⟩ := runsBlind h fine ms u ru (fun p d m => nd p d (.tail _ m)) (fun d m => cl d (mem_of_mem_tail m)) fun d m => cm d (.tail _ m)
    obtain ⟨w', s', p'⟩ := (step2 h (p.sim fun e me d m => cl (e, d) (by
      obtain ⟨_, x⟩ := head?_eq_some_iff.1 me; obtain ⟨_, y⟩ := head?_eq_some_iff.1 m; rw [x, y]; exact .head _)) (run_inv ru) (run_inv ru') (fine _ _ ru)
      (fun v q => fine _ v (by rw [run_snoc, ru]; exact q)) (by
        rintro p d rfl; refine nd p d ?_; cases e <;> cases t; exact .head _) (cm _ (.head _))).left s
    exact ⟨w', by rw [map_cons, run_snoc, ru']; exact s', p'⟩
theorem runsSelf {c' : Core W} (e : c' = alt c F') (h : Blind (self c) F' E B) (fine : ∀ ms w, run E (World.start c) ms = some w → Fine (F := self c) B w)
    {ms w} (r : run E (World.start c) ms = some w) (nd : noDisk w.ev.reverse = true) (cl : ∀ y ∈ (w.ev.zip w.view).tail, CD B y.1 y.2)
    (cm : ∀ m ∈ ms, CM (F := self c) B m) :
    ∃ ms' w', run (reE E l) (World.start c') ms' = some w' ∧ w'.ev = w.ev ∧ ms'.map Move.disk = ms.map Move.disk ∧ ms'.map Move.input = ms.map Move.input ∧
      (∀ mde, fair mde w' = fair mde w) ∧ w'.view.tail = w.view.tail ∧ F2 WEq w.view w'.view := by
  subst e
  obtain ⟨w', r', p⟩ := runsBlind (l := l) h fine ms.reverse w (by rw [reverse_reverse]; exact r) (fun p d m => nomatch all_eq_true.1 nd _ (mem_reverse.2 m)) cl fun m u => cm m (mem_reverse.1 u)
  rw [← map_reverse, reverse_reverse] at r'
  refine ⟨_, w', r', p.ev, ?_, ?_, p.fair, p.tail, p.view⟩ <;> rw [map_map] <;> congr 1 <;> funext m <;> cases m <;> krfl
end LedgerRules.Criterion.TwoOrders.BlindTight
