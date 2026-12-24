import LedgerRules.DistinctWords
import DevicePrivacy.LedgerRules.TxidOrderDevice
import LedgerRules.GameWin
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Wallet completeness, as the games read it: steps, facts, body, display, moves. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules
/-- honest code that proves its own facts passes the proof box -/
theorem runSteps_all {W : Type} [DecidableEq W] {c : Core W} (E : Env W) (w : World c) (held) (tb tab : Tab c)
    (h : ∀ y ∈ tb, ∃ s, c.R y.1 y.2 = some s ∧ s.all (sigOk E w held) = true) :
    runSteps E w none held tab (tb.map fun y => .own y.1 y.2) = some (tb.reverse ++ tab) := by
  induction tb generalizing tab with
  | nil => rfl
  | cons y r ih =>
    obtain ⟨s, e, k⟩ := h y (.head _)
    simp only [List.map_cons, runSteps, e, k, Option.all_none, guard, if_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      ih _ fun z m => h z (.tail _ m), List.reverse_cons, List.append_assoc, List.singleton_append]
theorem look_of_fun {W : Type} [DecidableEq W] {c : Core W} {tb : Tab c} (tab : Tab c) {f x} (m : (f, x) ∈ tb)
    (u : ∀ x', (f, x') ∈ tb → x' = x) : look (tb ++ tab) f = some x := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, beq_self_eq_true f⟩ : (tb.find? (·.1 == f)).isSome = true)
  have a : y.1 = f := by simpa using List.find?_some e
  rw [look, List.find?_append, e, ← u y.2 (a ▸ List.mem_of_find?_eq_some e)]; rfl
namespace ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
/-- facts and witnesses of a version -/
def tabOf (b : Body W) (anc : W) (ws : List (VWit W U Bool × SWit W U Bool)) : List (Fact W × Wit W) :=
  ws.zipIdx.flatMap fun y => [(.v (b.vpub o P anc y.2), .v [] y.1.1), (.s (b.spub o P y.2), .s y.1.2)]
def liveOk (live : W → Bool) (e : U) (ws : List (VWit W U Bool × SWit W U Bool)) : Bool :=
  ws.all (·.1.pos.all fun y => let k := y.key (val o) P e; !k.1 || live k.2.1)
def vOk (b : Body W) (anc : W) (ws : List (VWit W U Bool × SWit W U Bool)) : Bool :=
  ws.zipIdx.all fun y => (R o P Hs box (.v (b.vpub o P anc y.2)) (.v [] y.1.1)).isSome
theorem proveWith_eq (an find hist live nk p sig fee) : proveWith o P Hs an find hist live nk p sig fee =
    ((p.wits o P nk an find hist sig).filter fun ws => (fee < UInt64.size && liveOk o P live (.ofNat (P.x an.n)) ws) &&
      vOk o P Hs (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws).map fun ws => ([(p.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)],
      (tabOf o P (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws).map fun y => .own y.1 y.2) := by
  unfold proveWith tabOf
  cases p.wits o P nk an find hist sig with
  | none => rfl
  | some ws =>
    show ((guard ((fee < UInt64.size && liveOk o P live (.ofNat (P.x an.n)) ws) = true) : Option Unit) >>= fun _ =>
      (guard (vOk o P Hs (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws = true) : Option Unit) >>= fun _ => _) = _
    by_cases t : fee < UInt64.size <;> cases h : liveOk o P live (.ofNat (P.x an.n)) ws <;>
      cases g : vOk o P Hs (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws <;>
      simp [guard, t, h, g, Option.filter, List.map_flatMap, failure]
theorem vOk_iff {b anc ws} : vOk o P Hs b anc ws = true ↔
    ∀ (k : Nat) w, ws[k]? = some w → R o P Hs Au (.v (b.vpub o P anc k)) (.v [] w.1) = some [] := by
  have : ∀ x w, (R o P Hs box (.v x) (.v [] w)).isSome = true ↔ R o P Hs Au (.v x) (.v [] w) = some [] := fun x w => by
    simp only [R, unlift, Option.bind_some]; split <;> simp
  simp only [vOk, List.all_eq_true, List.mem_zipIdx_iff_getElem?, this]
  exact ⟨fun h k w m => h (w, k) m, fun h y m => h _ _ m⟩
theorem prove_inv {X} {a : Arch W X} {nk p sig fee n k st} (h : prove o P Hs a nk p sig fee n = some (k, st)) :
    ∃ an ws, a.ancs[n]? = some an ∧ p.wits o P nk an (a.find o P n) (Hs.build o (a.views.take n)) sig = some ws ∧
      (liveOk o P (a.live o P Hs) (.ofNat (P.x an.n)) ws && vOk o P Hs (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws) = true ∧
      k = [(p.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] ∧
      st = (tabOf o P (p.body o P Hs (P.x an.n) fee ws) (an.word o P) ws).map fun y => .own y.1 y.2 := by
  obtain ⟨an, ha, h⟩ := Option.bind_eq_some_iff.1 h
  rw [proveWith_eq] at h
  obtain ⟨ws, hw, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact ⟨an, ws, ha, (Option.filter_eq_some_iff.1 hw).1, by
    have := (Option.filter_eq_some_iff.1 hw).2; simp only [Bool.and_eq_true] at this ⊢; exact ⟨this.1.2, this.2⟩, rfl, rfl⟩
theorem prove_fee {X} {a : Arch W X} {nk p sig fee n y} (h : prove o P Hs a nk p sig fee n = some y) : fee < 2 ^ 64 := by
  obtain ⟨an, ha, h⟩ := Option.bind_eq_some_iff.1 h
  rw [proveWith_eq] at h
  obtain ⟨ws, hw, _⟩ := Option.map_eq_some_iff.1 h
  have := (Option.filter_eq_some_iff.1 hw).2; simp only [Bool.and_eq_true] at this; exact of_decide_eq_true this.1.1
theorem mem_tabOf {b anc ws y} : y ∈ tabOf o P b anc ws ↔ ∃ (k : Nat) (w : _), ws[k]? = some w ∧
    (y = (.v (b.vpub o P anc k), .v [] w.1) ∨ y = (.s (b.spub o P k), .s w.2)) := by
  simp only [tabOf, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨a, h⟩ => ⟨a.2, a.1, h⟩, fun ⟨k, w, h⟩ => ⟨(w, k), h⟩⟩
/-- the signed part, so m and the txid, is the plan's: free of anchor, index, fee, advice -/
theorem body_hd (p : Plan W) (x fee ws) : (p.body o P Hs x fee ws).toHd = p.q.hd := rfl
theorem body_head (low) (p : Plan W) (x fee ws) : (coreR o P Hs low).head (p.body o P Hs x fee ws) =
    ⟨p.q.hd.m o P, toInt p.q.hd.vbal, fee % 2 ^ 64, p.q.hd.memo, ⟨p.q.hd.coin, p.q.hd.till.toNat⟩⟩ := rfl
variable {o P} in
theorem vpub_inj (hC : 0 < P.C) {b : Body W} {anc k k'} (n : (b.pairs.flatMap fun g => [g.1, g.2]).Nodup)
    (l : k < P.cells b.pairs.length) (e : b.vpub o P anc k = b.vpub o P anc k') : k = k' := by
  have l : k * P.C < b.pairs.length := by
    have := (Nat.le_div_iff_mul_le hC).1 (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; omega
  have nd : b.pairs.Nodup := (List.pairwise_flatMap.1 n).2.imp fun h q => h _ (.head _) _ (.head _) (by rw [q])
  have := congrArg (·.g[0]?) e
  simp only [Body.vpub, List.getElem?_map, List.getElem?_range hC, Option.map_some, Nat.add_zero, List.getElem?_eq_getElem l] at this
  cases q : b.pairs[k' * P.C]? with
  | none => simp [q] at this
  | some g =>
    have a : b.pairs[k * P.C] = g := by simpa [q] using this
    exact Nat.eq_of_mul_eq_mul_right hC ((List.getElem?_inj l nd).1 (by rw [q, List.getElem?_eq_getElem l, a]))
theorem filterMap_idx {α β : Type} (l : List α) (F : Nat → Option β) (G : α × Nat → β) (j : Nat)
    (h : ∀ (k : Nat) a, l[k]? = some a → F (j + k) = some (G (a, j + k))) :
    (List.range' j l.length).filterMap F = (l.zipIdx j).map G := by
  induction l generalizing j with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons, List.range'_succ, List.filterMap_cons_some (show F j = _ from h 0 a rfl), ih (j+1) fun k b m => by
      rw [Nat.add_right_comm]; exact h (k+1) b m]; rfl

variable {o P Hs Au} {p : Plan W} {nk all f x1 rg} (h : PlanOk o P p nk all f x1 rg) (hP : P.Ok) {an : Anc W} {find hist sig ws}
include h hP
omit h hP in
/-- the actions and the fee slot, read from the plan -/
def Plan.items (p : Plan W) (nk : Nat → W) : List (Item W) :=
  (p.q.cells.zip p.hx).flatMap fun y => (y.1.acts.zip (y.1.blinds.zip y.2)).map (Raw.res nk)
omit h hP in
def Plan.slot (o : Ops W) (p : Plan W) : W × W × U × U := p.q.fee.getD (zero o, zero o, 0, 0)
omit h hP in
theorem zip_items (l : List (Raw W)) (ex) :
    ((l.map (Raw.res nk)).map (·.1)).zip (((l.map (Raw.res nk)).map (·.2.1) ++ ex).zip (l.map (·.2.2))) = l := by
  induction l <;> simp_all [Raw.res]
theorem PlanOk.items : all = p.items nk ∧ f = p.slot o := by
  refine ⟨Eq.symm ?_, by rw [Plan.slot, h.fee hP]; rfl⟩
  rw [Plan.items, List.flatMap_def]
  refine flatten_chunks P _ _ (by simpa [h.lenHx, h.len] using cells_ge hP.C.1 _) fun k l m => ?_
  obtain ⟨⟨c, y⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ m)
  obtain ⟨hc, hy⟩ := List.getElem?_zip_eq_some.1 hc
  have l := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨_, pv, _, hp⟩ := h.has l
  obtain ⟨ex, hb, _⟩ := (h.cell k c pv hc hp).blinds
  obtain ⟨raw, er, hx⟩ := h.hx
  simp only [hx, List.getElem?_map, List.getElem?_range l, Option.map_some, Option.some.injEq] at hy
  simp only [(h.cell k c pv hc hp).acts, hb, ← hy]
  rw [er, chunk_map, zip_items]
theorem PlanOk.short : p.q.hd.short = true := by
  have := h.cells_pos hP; have := h.memo; simp only [Hd.short, h.lenAs]; simp; omega
/-- the device signs an honest plan -/
theorem PlanOk.sign {chk sd} (au : p.q.tau = none → p.au = Au.au o sd) (net : p.q.net o P ≤ toInt p.q.hd.vbal)
    (ck : p.q.plain = true → chk sd p.q = true) :
    ChainCircuits.sign o P Au chk sd p.q = some (p.q.display o P, if p.q.tau.isNone then [(p.au, p.q.msg o P)] else []) := by
  have e : p.q.tau.getD (Au.au o sd) = p.au := h.tau.elim (fun t => by rw [t, au t]; rfl) fun t => by rw [t.1]; rfl
  have al : ∀ g : Act W → Bool, (∀ a ∈ all, g a.1 = true) → (p.q.cells.all (·.acts.all g)) = true := fun g k => by
    rw [← List.all_flatMap, h.flat hP, List.all_map]; exact List.all_eq_true.2 k
  have pl : p.q.plain = true := al (·.vr.isNone) fun a m => by rw [(h.item a m).nv]; rfl
  have ne : p.q.cells.isEmpty = false := List.isEmpty_eq_false_iff.2 (List.length_pos_iff.1 (h.cells_pos hP).1)
  have bl : p.q.cells.all (·.blinds.length == P.C) = true := List.all_eq_true.2 fun c m => by
    obtain ⟨k, l, e⟩ := List.getElem_of_mem m
    obtain ⟨_, pv, _, hp⟩ := h.has l
    obtain ⟨ex, hb, hl⟩ := (h.cell k c pv (e ▸ List.getElem?_eq_getElem l) hp).blinds
    have := chunk_le P all k
    simp [hb, hl]; omega
  rw [ChainCircuits.sign, if_pos]
  · cases t : p.q.tau
    · rw [au t]
    · rfl
  simp only [SReq.cks, h.life.ends h.win (by simpa using ne), e, bl, h.conds, hP.on, List.all_cons, List.all_nil, List.map_nil, List.nodup_nil, decide_true, Bool.and_true,
    Bool.false_or, h.short hP, h.fee hP, net, Option.isSome_some, Bool.true_or, Bool.or_true, Bool.true_and,
    pl, ck pl, ne, Bool.not_false, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun y m => ?_, ?_⟩
  · have := h.cellA (List.mem_zipIdx_iff_getElem?.1 m)
    rw [← Nat.zero_add y.2, ← h.lo] at this
    exact beq_iff_eq.2 this
  · rcases h.tau with t | t
    · simp [t]
    · rw [al _ fun a m => by simp [(h.item a m).nv, t.2 a m]]; simp
variable (e : p.wits o P nk an find hist sig = some ws) (x fee : Nat)
include e
theorem PlanOk.facts (n anc) : Pack.facts o P [(p.body o P Hs x fee ws, n, anc)] =
    (tabOf o P (p.body o P Hs x fee ws) anc ws).map (·.1) := by
  have la : (p.body o P Hs x fee ws).As.length = ws.length := h.lenAs.trans (h.wits_inv e).1.symm
  simp only [Pack.facts, Body.facts, hP.on, la, tabOf, List.flatMap_singleton, List.map_flatMap]
  rw [List.range_eq_range', ← List.zipIdx_map_snd 0 ws, List.flatMap_map]; rfl
theorem PlanOk.count : let b := p.body o P Hs x fee ws
    (0 < b.n.toNat ∧ b.n.toNat ≤ P.maxN ∧ b.pairs.length = b.n.toNat ∧ b.As.length = P.cells b.n.toNat) ∧
    b.leaves.length ≤ P.maxN + 1 ∧ b.short = true := by
  have n : (p.body o P Hs x fee ws).n.toNat = all.length := h.n.1
  have := hP.room; have := h.n
  simp only [n, Body.leaves, h.pairs hP e, List.length_map, List.length_append, List.length_cons, List.length_nil]
  exact ⟨⟨h.n.2.1, h.n.2.2, trivial, h.lenAs.trans h.len⟩, by omega, h.short hP⟩
omit e hP in
/-- the other native fields -/
theorem PlanOk.native (hx : x < 2 ^ 64) : let b := p.body o P Hs x fee ws
    (b.vbal ≤ P.MAX ∨ 0 - b.vbal ≤ P.MAX) ∧ b.branch = P.branch ∧ b.till = p.q.hd.till ∧ b.x.toNat = x :=
  ⟨h.vbal, h.branch, rfl, Nat.mod_eq_of_lt hx⟩
omit e in
theorem PlanOk.cmF : (p.body o P Hs x fee ws).cmF = (atFee (p.change o f) fee).cm o := by simp only [Plan.body, h.chg hP]; rfl
omit hP in
/-- the wallet's spent test passes when no input's key is shown -/
theorem PlanOk.live {live j} (l : ∀ a ∈ all, a.1.sp = true → live (a.key o P p.au) = true) : liveOk o P live j ws = true := by
  refine List.all_eq_true.2 fun w m => List.all_eq_true.2 fun y my => ?_
  obtain ⟨k, m⟩ := List.getElem?_of_mem m
  obtain ⟨c, pv, ex, rows, _, _, _, _, _, _, rfl⟩ := (h.wits_inv e).2 k w m
  rcases List.mem_append.1 my with my | my <;> obtain ⟨a, ma, rfl⟩ := List.mem_map.1 my
  · simp only [key_off (y := mkPos o P p.au a _) rfl, mkPos_sp]
    cases s : a.1.sp
    · rfl
    · rw [mkPos_key _ s, l a (chunk_sub P all k ma) s]; rfl
  · simp only [key_off (y := idle o P p.au a) rfl]; rfl
/-- the table of a version answers each V fact with its own witness -/
theorem PlanOk.own {anc} (nd : ((p.body o P Hs x fee ws).pairs.flatMap fun g => [g.1, g.2]).Nodup) {k : Nat} {w}
    (m : ws[k]? = some w) (y) (my : (Fact.v ((p.body o P Hs x fee ws).vpub o P anc k), y) ∈ tabOf o P (p.body o P Hs x fee ws) anc ws) :
    y = .v [] w.1 := by
  obtain ⟨k', w', m', q | q⟩ := (mem_tabOf o P).1 my
  · have c := (h.count (Hs := Hs) hP e x fee).1
    have l := (List.getElem?_eq_some_iff.1 m).1
    have : k = k' := vpub_inj hP.C.1 nd (by rw [c.2.2.1, ← c.2.2.2]; exact h.lenAs ▸ (h.wits_inv e).1 ▸ l)
      (Fact.v.inj (congrArg Prod.fst q))
    subst this; cases m.symm.trans m'; exact congrArg Prod.snd q
  · cases q
/-- what the witnesses say the version does -/
theorem PlanOk.moves {blk look anc} (ha : (((List.flatten blk).find? (·.1 == p.body o P Hs x fee ws)).map (·.2.2)).getD (zero o) = anc)
    (hl : ∀ (k : Nat) w, ws[k]? = some w → ∃ ls, look (.v ((p.body o P Hs x fee ws).vpub o P anc k)) = some (.v ls w.1)) :
    ChainCircuits.moves o P blk look (p.body o P Hs x fee ws) = ⟨(all.filter (·.1.sp)).map (·.1.nt),
      (all.filter (!·.1.sp)).map fun a => (a.1.nt.cm o, a.1.nt.v.toNat),
      [((atFee (p.change o f) fee).cm o, (f.2.2.1 - .ofNat fee).toNat)]⟩ := by
  obtain ⟨ln, iv⟩ := h.wits_inv e
  have la : (p.body o P Hs x fee ws).As.length = ws.length := h.lenAs.trans ln.symm
  unfold ChainCircuits.moves
  simp only [ha, la]
  rw [List.range_eq_range', filterMap_idx ws _ (fun y => ((p.body o P Hs x fee ws).vpub o P anc y.2, y.1.1)) 0 fun k w m => by
    obtain ⟨ls, q⟩ := hl k w m; simp only [Nat.zero_add, q]]
  have ps : ∀ F : _ → List (W × W × Pos W U Bool), (∀ y, F y = (y.1.g.zip y.2.pos).filterMap fun q =>
      if q.1.1 && !q.2.isV (val o) P then some (q.1.2.1, y.2.rho, q.2) else none) →
      (ws.zipIdx.map fun y => ((p.body o P Hs x fee ws).vpub o P anc y.2, y.1.1)).flatMap F = all.map fun a =>
        ((a.pair o P Hs p.au (.ofNat (P.x an.n))).1, p.rho o, mkPos o P p.au a (paOf o P find a)) := fun F hF => by
    rw [List.flatMap_def]
    refine flatten_chunks P _ _ (by simpa [ln, h.len] using cells_ge hP.C.1 _) fun k l m => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at m
    obtain ⟨w, m, rfl⟩ := m
    obtain ⟨c, pv, ex, rows, hc, hp, hb, hl, fa, _, rfl⟩ := iv k w m
    simp only [Function.comp, hF, Nat.zero_add, h.vpub_g hP e x fee anc k hl, witOf, gL, posLs, zip_maps, chunk_map,
      (h.cell k c pv hc hp).rho.1, List.filterMap_append, List.filterMap_map]
    simp [Function.comp_def, mkPos_isV]
  rw [ps _ fun _ => rfl, List.filterMap_map, List.filterMap_map, List.filterMap_map]
  congr 1
  · refine filterMap_ite _ _ _ _ fun a m => ?_
    simp only [Function.comp, mkPos_sp, mkPos_y hP.on (h.item a m)]
    cases s : a.1.sp <;> simp [mkPos, s]
  · refine filterMap_ite _ _ _ _ fun a m => ?_
    cases s : a.1.sp <;> simp [mkPos, Item.pair, s]
  · have cp := h.cells_pos hP
    have cF : (p.body o P Hs x fee ws).cmF = (atFee (p.change o f) fee).cm o := by simp only [Plan.body, h.chg hP]; rfl
    rw [filterMap_ite _ _ (fun y => y.2 + 1 == ws.length) (fun _ => ((atFee (p.change o f) fee).cm o, (f.2.2.1 - .ofNat fee).toNat))]
    · have : (ws.zipIdx.filter fun y => y.2 + 1 == ws.length).map (·.2) = [ws.length - 1] := by
        have := List.filter_map (f := Prod.snd) (p := fun k => k + 1 == ws.length) (l := ws.zipIdx)
        rw [List.zipIdx_map_snd, ← List.range_eq_range'] at this
        refine this.symm.trans ?_
        obtain ⟨n, hn⟩ : ∃ n, ws.length = n + 1 := ⟨ws.length - 1, by omega⟩
        rw [hn, List.range_succ, List.filter_append, List.filter_eq_nil_iff.2 fun k m => by simp at m ⊢; omega]; simp
      have := congrArg List.length this
      rw [List.map_const', show (ws.zipIdx.filter _).length = 1 by simpa using this]; rfl
    · intro y m
      obtain ⟨c, pv, ex, rows, hc, hp, _, _, _, _, q⟩ := iv _ _ (List.mem_zipIdx_iff_getElem?.1 m)
      simp only [Function.comp, Body.vpub, la, cF, q, witOf, (h.cell _ c pv hc hp).fee, ← ln]
      by_cases l : y.2 + 1 = ws.length <;> simp [l, atFee, Plan.change, Plan.body]
/-- a version passes the proof box, covers its facts, and each V fact reads its own witness -/
theorem PlanOk.version {low} (E : Env W) (w : World (coreR o P Hs low)) (tab : Tab (coreR o P Hs low)) (n : Nat)
    (hR : ∀ (k : Nat) y, ws[k]? = some y →
      R o P Hs box (.v ((p.body o P Hs x fee ws).vpub o P (an.word o P) k)) (.v [] y.1) = some [] ∧
      R o P Hs box (.s ((p.body o P Hs x fee ws).spub o P k)) (.s y.2) = some [(p.au, p.q.msg o P)])
    {ss} (sg : sigOk E w ss (p.au, p.q.msg o P) = true) :
    let b := p.body o P Hs x fee ws; let tb : Tab (coreR o P Hs low) := tabOf o P b (an.word o P) ws
    runSteps E w none ss tab (tb.map fun y => .own y.1 y.2) = some (tb.reverse ++ tab) ∧
    (restrict (tb.reverse ++ tab) (Pack.facts o P [(b, n, an.word o P)])).isSome = true ∧
    ((b.pairs.flatMap fun g => [g.1, g.2]).Nodup → ∀ (k : Nat) y, ws[k]? = some y →
      look (tb.reverse ++ tab) (.v (b.vpub o P (an.word o P) k)) = some (.v [] y.1)) := by
  intro b tb
  refine ⟨runSteps_all E w _ _ _ fun y m => ?_, mapM_isSome fun g m => ?_, fun nd k y m => ?_⟩
  · obtain ⟨k, z, mz, rfl | rfl⟩ := (mem_tabOf o P).1 m
    · exact ⟨_, (hR k z mz).1, rfl⟩
    · exact ⟨_, (hR k z mz).2, by simpa using sg⟩
  · rw [h.facts hP e] at m
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    refine (Option.isSome_map).trans ((Option.isSome_map).trans (List.find?_isSome.2 ?_))
    exact ⟨y, List.mem_append_left _ (List.mem_reverse.2 my), beq_self_eq_true (α := (coreR o P Hs low).Fact) _⟩
  · exact look_of_fun tab (List.mem_reverse.2 ((mem_tabOf o P).2 ⟨k, y, m, .inl rfl⟩))
      fun z mz => h.own hP e x fee nd m z (List.mem_reverse.1 mz)
/-- the body does not depend on advice -/
theorem PlanOk.body_free {find' hist' sig' ws'} (e' : p.wits o P nk an find' hist' sig' = some ws') :
    p.body o P Hs x fee ws = p.body o P Hs x fee ws' := by
  have a := (h.pairs (Hs := Hs) hP e x fee).trans (h.pairs hP e' x fee).symm
  unfold Plan.body at a ⊢
  simp only at a; rw [a]
omit h hP e in
def Stp.fact : Stp W → Option (Fact W) | .own f _ => some f | _ => none
omit e in
/-- under any advice, an answer of the prover has the one pack and the one list of facts -/
theorem PlanOk.advice_free {live find' hist' live' sig' k st k' st'} (a : proveWith o P Hs an find hist live nk p sig fee = some (k, st))
    (b : proveWith o P Hs an find' hist' live' nk p sig' fee = some (k', st')) :
    k = k' ∧ st.filterMap Stp.fact = k.facts o P ∧ st'.filterMap Stp.fact = k.facts o P := by
  rw [proveWith_eq] at a b
  obtain ⟨ws, hw, a⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨ws', hw', b⟩ := Option.map_eq_some_iff.1 b
  have e := (Option.filter_eq_some_iff.1 hw).1; have e' := (Option.filter_eq_some_iff.1 hw').1
  cases a; cases b
  have q := h.body_free (Hs := Hs) hP e (P.x an.n) fee e'
  refine ⟨by rw [q], ?_, ?_⟩
  · rw [h.facts hP e, List.filterMap_map]; exact congrFun List.filterMap_eq_map' _
  · rw [q, h.facts hP e', List.filterMap_map]; exact congrFun List.filterMap_eq_map' _
omit h hP e
theorem box_sig (au msg : W) : ([] : Rows W).map Row.shape = box.shape ∧ P.ok (box.met (val o) au msg []) = true := ⟨rfl, rfl⟩
theorem bOuts_filter (q : Req (Note W) W) : (bOuts P q).filter (·.1 != q.chg) = q.outs.filter (·.1 != q.chg) := by
  rw [bOuts, List.filter_filter]
  exact List.filter_congr fun y _ => by by_cases c : y.1 = q.chg <;> simp [bFold, c]
theorem split_cons (k : W) (v) (l : List (W × Nat × W)) :
    (split k ((k, v) :: l.map fun y => (y.1, y.2.1))).1 = pos ((l.filter (·.1 != k)).map fun y => (y.1, y.2.1)) ∧
    ((split k ((k, v) :: l.map fun y => (y.1, y.2.1))).2 : Int) = v + sumO l - sumO (l.filter (·.1 != k)) := by
  constructor
  · simp only [split, pos, List.filter_filter, List.filter_map, List.filter_cons]
    split <;> simp [Function.comp_def, Bool.and_comm, List.filter_map]
  · simp only [split, sumO, List.filter_cons, beq_self_eq_true, if_true, List.map_cons, List.sum_cons]
    induction l with
    | nil => simp
    | cons a r ih => by_cases c : a.1 = k <;> simp [c] at ih ⊢ <;> omega
theorem split_perm (k : W) {a b : List (W × Nat)} (h : a.Perm b) : (split k a).1.Perm (split k b).1 ∧ (split k a).2 = (split k b).2 :=
  ⟨(h.filter _).filter _, ((h.filter _).map _).sum_nat⟩
theorem Built.disp {ks x q ck} (hP : P.Ok) (b : Built o P Au ks nk x q ck p all f rg) : let D := p.q.display o P
    let s := split q.chg ((q.chg, q.cap) :: q.outs.map fun y => (y.1, y.2.1))
    let t := split q.chg ((D.chg.toList ++ D.outs).map fun m => (m.pk, m.v.toNat))
    D.ins.Perm (q.ins.map (·.2)) ∧ D.rest = 0 ∧ D.conds = [] ∧ D.pub = q.pub ∧ D.net = q.pub ∧ D.cap = q.cap ∧
    D.chg = some (p.change o f) ∧ D.memo = q.memo ∧ D.ext = q.ext ∧ s.1.Perm t.1 ∧ s.2 = t.2 ∧ D.outs.Perm p.outs := by
  have h := b.ok
  have i : (p.q.acts true).Perm (q.ins.map (·.2)) := by
    have := b.ins.map (·.1); simp only [List.map_map] at this
    rw [h.acts hP]; simpa [Function.comp_def] using this
  have u : (p.q.acts false).Perm p.outs := by rw [h.acts hP]; simpa using (h.outs hP).symm
  have ou : (p.outs.map fun n => (n.pk, n.v.toNat)).Perm ((bOuts P q).map fun y => (y.1, y.2.1)) :=
    ((h.outs hP).map _).trans (.trans (.of_eq List.map_map) b.outs)
  have so : sumV p.outs = sumO (bOuts P q) := by
    have := perm_sum (ou.map fun y : W × Nat => (y.2 : Int))
    simp only [List.map_map] at this; exact this
  have sp := split_perm q.chg (a := ((p.q.display o P).chg.toList ++ (p.q.display o P).outs).map fun m => (m.pk, m.v.toNat))
    (b := (q.chg, f.2.2.1.toNat) :: (bOuts P q).map fun y => (y.1, y.2.1)) (by
      simp only [SReq.display, h.chg hP]; rw [← b.fee.1]; exact ((u.map _).trans ou).cons _)
  have s1 := split_cons q.chg q.cap q.outs
  have s2 := split_cons q.chg f.2.2.1.toNat (bOuts P q)
  rw [bOuts_filter] at s2
  have fe := b.fee.2.2; have bal := b.bal
  refine ⟨i, ?_, by simp [SReq.display, h.conds], b.hd.1, ?_, by simp [SReq.display, h.fee hP, b.fee.2.1],
    h.chg hP, b.hd.2.1, ?_, ?_, ?_, u⟩
  · simp only [SReq.display, h.chg hP, h.flat hP, h.n.1, h.conds]; simp
  · have a : sumV (p.q.acts true) = sumV (q.ins.map (·.2)) := perm_sum (i.map _)
    have c : sumV (p.q.acts false) = sumV p.outs := perm_sum (u.map _)
    have d : sumV (some (p.change o f)).toList = f.2.2.1.toNat := by simp [sumV, Plan.change]
    simp only [SReq.display, SReq.net, h.chg hP, a, c, d]; omega
  · simp only [SReq.display, b.hd.2.2.1, b.hd.2.2.2]
  · rw [s1.1, ← s2.1]; exact sp.1.symm
  · rw [sp.2]; omega
theorem Built.sign {ks x q c chk sd} (hP : P.Ok) (b : Built o P Au ks nk x q c p all f rg) (au : (ks (0, 0)).au = Au.au o sd)
    (ck : p.q.plain = true → chk sd p.q = true := by exact id) :
    ChainCircuits.sign o P Au chk sd p.q = some (p.q.display o P, if p.q.tau.isNone then [(p.au, p.q.msg o P)] else []) :=
  b.ok.sign hP (fun t => b.au.elim (·.2.2.trans au) fun e => by rw [t] at e; cases e.2.1)
    (Int.le_of_eq ((b.disp hP).2.2.2.2.1.trans b.hd.1.symm)) ck
/-- the actions of a built plan, read on the request -/
theorem Built.spend {ks x q ck} (b : Built o P Au ks nk x q ck p all f rg) {a} (m : a ∈ all) (s : a.1.sp = true) :
    ∃ y ∈ q.ins, a.1.nt = y.2 ∧ a.key o P p.au = (ks y.1).mkk o P y.2 := by
  obtain ⟨y, my, e⟩ := List.mem_map.1 (b.ins.mem_iff.1 (List.mem_map_of_mem (List.mem_filter.2 ⟨m, s⟩)))
  exact ⟨y, my, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
theorem Built.fnd {ks x q ck} (b : Built o P Au ks nk x q ck p all f rg) (hf : ∀ y ∈ q.ins, (find (y.2.cm o)).isSome = true) :
    ∀ a ∈ all, (fnd o P find a).isSome = true := fun a m => by
  unfold ChainCircuits.fnd; split
  · next s => obtain ⟨y, my, e, _⟩ := b.spend m s; rw [e]; exact hf y my
  · rfl
theorem Built.insPerm {ks x q ck} (b : Built o P Au ks nk x q ck p all f rg) :
    ((all.filter (·.1.sp)).map (·.1.nt)).Perm (q.ins.map (·.2)) := by
  have := b.ins.map (·.1); simp only [List.map_map] at this; exact this
/-- a memo chosen after the layout keeps the plan good -/
theorem PlanOk.withMemo (h : PlanOk o P p nk all f x1 rg) (memo lane) (l : memo.length < 65536) :
    PlanOk o P (p.withMemo memo lane) nk all f x1 rg :=
  { h with memo := ⟨l, h.memo.2⟩, cell := fun k c pv a b => let t := h.cell k c pv a b; ⟨t.acts, t.blinds, t.rho, t.fee, t.s, t.owed⟩ }
end ChainCircuits
end DevicePrivacy.LedgerRules
#print axioms LedgerRules.ChainCircuits.PlanOk.wits_R
#print axioms LedgerRules.ChainCircuits.build_ok
#print axioms LedgerRules.ChainCircuits.draft_some
#print axioms LedgerRules.ChainCircuits.PlanOk.moves
#print axioms LedgerRules.ChainCircuits.PlanOk.version
#print axioms LedgerRules.ChainCircuits.PlanOk.nodup
#print axioms LedgerRules.ChainCircuits.Built.labels
#print axioms LedgerRules.ChainCircuits.Built.disp
