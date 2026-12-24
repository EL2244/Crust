import LedgerRules.NoPackTransfer
import LedgerRules.RejectingCoreTransfer
/-! The nearest model of the recursive design's node: pool parts (the tower profile) on the sorting core that rejects unsorted blocks, against that core, while no pack is shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-- pool parts on the refusing core -/
abbrev LedgerRules.ChainCircuits.designN (P : LedgerRules.ChainCircuits.Par) (two : Bool) (R : Nat) (em : Bool) (cap : Option Nat) : LedgerRules.Design := LedgerRules.ChainCircuits.node P (LedgerRules.ChainCircuits.hGap P two R) em cap
namespace LedgerRules.Criterion.UnseenMerges.NearestNode
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.DroppedParts List LedgerRules.Criterion.UnseenMerges.PoolPartsShown
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted (uncut)
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
variable (P two em R lt) in
abbrev cV := WireForms.BlockCheck.rj (cG P two R lt) (RefuseUnsorted.fV P two em R lt)
variable (P two em R lt) in
abbrev fE : WireForms.Alt (cV P two em R lt) := ⟨pS lt P, bS lt P, (fS P two R lt).mkBlk, (fS P two R lt).agg⟩
local notation "cP" => pf (symOps lt) (cV P two em R lt) (fE P two em R lt)
local notation "cE" => WireForms.alt (cV P two em R lt) (fE P two em R lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => DroppedParts.reM (o := symOps lt) (F := fE P two em R lt) (fE P two em R lt)
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt)
include t
theorem run_can (pv : List Bool) : ∀ (ms : List (Move cP)) {w}, ms.reverse.map isProve <+: pv → (∀ m ∈ ms, oneM EE m) →
    run EE (World.start _) ms.reverse = some w → ∀ k, some k ∈ w.packs → Can lt P (Idle pv) k.pack
  | [], _, _, _, r => by cases r; exact nofun
  | m :: ms, v, p, g, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    rw [reverse_cons, map_append] at p
    have ih := run_can pv ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru
    intro k mk
    rcases step_packs (fun _ _ _ => rfl) (g m (.head _)) s k mk with h | ⟨h, _, _, _, _, _, _, _, _, _, q⟩ | ⟨_, op, _, _, ks, h, q⟩
    · exact ih k h
    · obtain ⟨_, q1, e⟩ := Option.map_eq_some_iff.1 q; obtain ⟨x, q2, rfl⟩ := Option.map_eq_some_iff.1 q1; obtain ⟨y, q⟩ := Priv.DeliverySim.prove_one q2
      rw [← (Prod.mk.inj e).1]; dsimp only; rw [q]
      exact ⟨forall_mem_singleton.2 ⟨⟨y, .head _, mergeSort_singleton _⟩, rfl, _, _, rfl, Nat.mul_mod_right .., by obtain ⟨z, rfl⟩ := p; simp [run_t ms ru, h]⟩, pairwise_singleton ..⟩
    · obtain ⟨x, _, e⟩ := Option.map_eq_some_iff.1 q
      have c : ∀ x ∈ ks.map (·.pack), Can lt P (Idle pv) x := forall_mem_map.2 fun y u => ih y (h y u)
      rw [← (Prod.mk.inj e).1]
      exact ⟨fun y u => let ⟨⟨x, a, b⟩, d⟩ := parts_mem c u; ⟨d, ((c x a).1 y b).2⟩, srt_sortOn t ..⟩
include hP hv hl
theorem facts (pv) (ms : List (Move (cV P two em R lt))) {w} (e : ms.reverse.map isProve = pv) (g : ∀ m ∈ ms, oneM EE m) (ct : Cut.CutL em ms) (r : run EE (World.start _) ms.reverse = some w) :
    (∀ n ∈ w.nodes, ∀ b ∈ n.chain, DQ (No (Idle pv)) (dBlk b)) ∧ ∀ k, some k ∈ w.packs → DQ (No (Idle pv)) (dPack k.pack) := by
  have q : (ms.map RefuseUnsorted.up).map (WireForms.BlockCheck.reM (RefuseUnsorted.fV P two em R lt)) = ms := map_map.trans ((map_congr_left fun m _ => (RefuseUnsorted.dn_up m).1).trans (map_id' _))
  have := RefuseUnsorted.runs (accts := accts) (roles := roles) hP hv hl t (ms.map RefuseUnsorted.up) (forall_mem_map.2 fun y u => (RefuseUnsorted.dn_up y).2 fun k st e => RefuseUnsorted.door_moves _ r k st (e ▸ u))
    (ct.map fun m => by cases m <;> rfl)
  rw [q, r] at this; generalize z : run _ _ (ms.map RefuseUnsorted.up).reverse = a at this
  obtain ⟨u, rfl, X, rfl, -⟩ : ∃ u, a = some u ∧ RefuseUnsorted.Rel (ms.map RefuseUnsorted.up) u w := by cases this with | some h => exact ⟨_, rfl, h⟩
  have od := PoolPartsShown.run_no hP hv hl t pv (ms.map RefuseUnsorted.up) (by
    rw [← e, ← map_reverse, map_map, map_congr_left (g := isProve) fun m _ => by cases m <;> rfl]; exact prefix_rfl)
    (forall_mem_map.2 fun m u => by have := (g m u).bas; cases m <;> exact this) z
  refine ⟨forall_mem_map.2 od.nodes, fun k m => ?_⟩
  obtain ⟨_ | y, a, b⟩ := mem_map.1 m <;> cases b; exact (od.packs y a).1
theorem agg_ok (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, oneM EE m) (ct : Cut.CutL em ms) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cE) (ms.map dn).reverse = some (DroppedParts.put (fE P two em R lt) w X)) : DroppedParts.AggOk (fE P two em R lt) EE w := by
  intro y m0 op ks z mk e0
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt); have law := hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl
  have od := facts hP hv hl t (ms.reverse.map isProve) (ms.map dn) (by rw [← map_reverse, map_map]; exact map_congr_left fun m _ => by cases m <;> rfl)
    (forall_mem_map.2 fun m u => by have := g m u; cases m <;> exact this) (ct.map fun m => by cases m <;> rfl) r'
  have cn := run_can t _ ms prefix_rfl g r
  have nc : ∀ M, ∀ y ∈ (range M).map ((EE).coin w.t), ¬ No (Idle (ms.reverse.map isProve)) y := fun M =>
    forall_mem_map.2 fun i _ h => h ⟨Nat.mul_mod_right .., by simp [run_t ms r]⟩
  generalize Idle _ = N at od cn nc
  have m := mem_map_of_mem (f := DroppedParts.reN (fE P two em R lt)) m0
  have mk' : ∀ k ∈ ks, some (DroppedParts.reK (fE P two em R lt) k) ∈ (DroppedParts.put (fE P two em R lt) w X).packs := fun k u => mem_map_of_mem (f := Option.map _) (mk k u)
  have c : ∀ x ∈ ks.map (·.pack), Can lt P N x := forall_mem_map.2 fun y u => cn y (mk y u)
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
  clear e0
  have gc := no_closed (lt := lt) (N := N)
  refine ⟨?_, can_iff.2 (dq_dl.2 fun s u x v => ?_), fun x u q => parts_same c (map_map.symm ▸ e :) (sortOn_perm ..) (mem_map_of_mem u)
    ((map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (TwoOrders.list_inj (Doc.set.inj q)))⟩
  rotate_left
  · obtain ⟨⟨k, a, b⟩, _⟩ := parts_mem c u
    refine n.mem _ x (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨k, a, mem_append_right _ (words_list.2 ⟨_, mem_map_of_mem b, v⟩)⟩))) ?_
    obtain ⟨⟨_, _, e1⟩, e2, _, _, e3, _⟩ := (c k a).1 s b
    simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
    rcases v with rfl | rfl <;> trivial
  have A := archOk hP law y.chain; have q := archQ (o := symOps lt) (P := P) (Hs := hGap P two R) (od.1 _ m)
  have wq := fun a => A.wordQ (y := a) gc (hGap_pub two R) q.1 q.2
  have pk : ∀ k ∈ ks.map (·.pack.1), DQ (No N) (dPack k) := forall_mem_map.2 fun k u => od.2 _ (mk' k u)
  refine ⟨No N, fun x o => Bool.eq_iff_iff.2 ⟨known_via (fun x u nx px => ?_) x _ o, known_via (fun x u nx px => ?_) x _ o⟩,
    dq_pS.2 gc (dq_pack.2 fun x u => dq_pack.1 (aggQ wq pk e) x (mem_sortOn.1 u)), ?_⟩
  · refine known_mem (mem_append_left _ ?_) px
    replace u := (mem_append.1 u).resolve_right fun u => nc _ x u nx
    simp only [pruned, mem_append, mem_flatMap, mem_map] at u ⊢
    exact u.imp_right fun ⟨_, ⟨z, a, rfl⟩, b⟩ => ⟨_, ⟨z, a, rfl⟩, mem_append_left _ b⟩
  · rcases mem_append.1 ((mem_append.1 u).resolve_right fun u => nc _ x u nx) with u | u
    · exact known_mem (mem_append_left _ (mem_append_left _ u)) px
    · obtain ⟨z, a, b⟩ := mem_flatMap.1 u; obtain ⟨k, a', rfl⟩ := mem_map.1 a
      have kn : x ∈ (pS lt P k.pack.1).words → Term.known (pubA cE EE w.t (DroppedParts.reN _ y) (ks.map (·.pack.1))) x = true := fun p =>
        known_mem (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem a', p⟩))) px
      refine (mem_append.1 b).elim kn fun b => ?_
      obtain ⟨_, s0, v⟩ := words_list.1 b; obtain ⟨s, b, rfl⟩ := mem_map.1 s0
      obtain ⟨⟨j, mj, e1⟩, e2, _, _, e3, e4⟩ := (c _ a).1 s b
      simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
      rcases v with rfl | rfl
      · exact absurd e4 nx
      · exact kn (words_list.2 ⟨_, mem_map_of_mem mj, .head _⟩)
  · refine (?_ : ∀ l : List (Pack Term), agg _ _ _ op l = some z → (∀ k ∈ l, DQ (No N) (dPack k)) → _) _ e pk
    clear e pk; intro l e pk
    unfold agg at e; split at e
    · cases (ite_some e).2; exact nofun
    · cases e; exact nofun
    · obtain ⟨an, ea, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨sts, es, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      intro s u; obtain ⟨_, a, u⟩ := mem_flatten.1 u; obtain ⟨x, mx, b⟩ := LedgerRules.mapM_mem es _ a
      obtain ⟨lw, g, rfl⟩ := Option.map_eq_some_iff.1 b; obtain ⟨j, _, rfl⟩ := mem_map.1 u
      have d := dq_pack.1 (pk _ (.head _)) x (mem_filter.1 mx).1
      exact ⟨dq_cons.2 ⟨dq_w.2 (wq _ (mem_of_getElem? ea)), dq_lw.2 (A.liftQ gc (hGap_pub two R) q.1 q.2 g)⟩,
        forall_mem_singleton.2 (gc.vfact d.1 d.2 j)⟩
    · cases e
omit hP hv hl t in
theorem wdE : Wd (fE P two em R lt) (fE P two em R lt) EE := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
abbrev dw (w : World cP) : World cE := DroppedParts.put (fE P two em R lt) w (w.K, w.view)
theorem go (ms : List (Move cP)) {w} (g : ∀ m ∈ ms, oneM EE m) (ct : Cut.CutL em ms) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cE) (ms.map dn).reverse = some (dw w)) {m} (o : oneM EE m) : DroppedParts.Goal (fE P two em R lt) EE w (w.K, w.view) m :=
  DroppedParts.w_step wdE rfl (fun _ _ _ _ => rfl) (agg_ok hP hv hl t ms g ct r r') (fun _ _ _ => rfl) o
theorem runs : ∀ ms : List (Move cP), (∀ m ∈ ms, oneM EE m) → Cut.CutL em ms → OR (fun w w' => w' = dw w) (run EE (World.start cP) ms.reverse) (run EE (World.start cE) (ms.map dn).reverse)
  | [], _, _ => .some rfl
  | m :: ms, o, ct => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms (fun m q => o m (.tail _ q)) ct.tail).bind fun w _ r r' e => ?_
    subst e
    refine (go hP hv hl t ms (fun m q => o m (.tail _ q)) ct.tail r r' (o m (.head _))).imp fun _ _ s s' ⟨u, e, d, d', a, b, g, z⟩ => ?_
    obtain ⟨_, _, _, ⟨q, _⟩, _⟩ := step_said s
    obtain rfl : d' = d := by generalize Move.input _ = i at g; cases g <;> rfl
    subst a b; injection q with _ q; rw [← z, ← q]; rfl
omit hP hv hl t
abbrev VP (P two R em accts roles) := Play (designV P two R em) accts roles
abbrev SP (P two R em accts roles) := Play (designN P two R em none) accts roles
inductive TJ : Doc Term → Doc Term → Doc Term → Prop
  | same {a} : (∀ r, a ≠ .cons (.n 4) r) → TJ a a .nil
  | offer (k s x) : TJ (.tup 4 [k, s]) (.tup 4 [.cons k x, s]) x
structure Pair (u : VP P two R em accts roles) (p : SP P two R em accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  inp : p.ms.map Move.input = u.ms.map Move.input
  view : p.w.view = u.w.view
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n x, TJ n.input m.input x ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = ((step (symEnv accts roles u.lt) u.w n).isSome && can (symEnv accts roles u.lt) u.w.K x)
  tx : ∀ v, txD p v = txD u v
/-- dark, and uncut -/
def dk (em : Bool) (C : List Role) (x : List Ev) : Bool := dark C x && uncut em x
theorem one_act {D D'} {p : Play D accts roles} {q : Play D' accts roles} (e : q.act = p.act) : dk em roles q.x = dk em roles p.x := by
  rw [dk, dk, PoolPartsShown.one_act e, RefuseUnsorted.one_act e]
variable (P two em R) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P two R em accts roles, dk em roles p.x = true → ∃ u, Pair u p) ∧ ∀ u : VP P two R em accts roles, dk em roles u.x = true → ∃ p, Pair u p
def up : Move cE → Move cP
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer (a, []) b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem tj (m : Move cP) : TJ (dn m).input m.input (extra m) ∧ (oneM EE m → m.input = (dn m).input) := by
  have s : ∀ st, docSteps (c := cP) st = docSteps (c := cE) st := fun _ => by krfl
  cases m
  case offer => exact ⟨by simp only [DroppedParts.reM, Move.input, s]; exact .offer .., nofun⟩
  case plan => exact ⟨.same fun r e => (nomatch (tag_plan (c := cE)).symm.trans (congrArg tagD e)), fun _ => rfl⟩
  case join _ _ hos _ => exact ⟨.same (by cases hos <;> exact nofun), fun _ => rfl⟩
  all_goals (simp only [DroppedParts.reM, Move.input, s]; exact ⟨.same (by simp [Doc.tup]), fun _ => trivial⟩)
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two em R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (pf (symOps lt) (cV P two em R lt) (fE P two em R lt)))) (w : World (pf (symOps lt) (cV P two em R lt) (fE P two em R lt))) r r',
      (∀ m ∈ ms, oneM (symEnv accts roles lt) m) → Cut.CutL em ms.reverse →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms.map (DroppedParts.reM (fE P two em R lt)), dw w, r'⟩ ⟨lt, t, ms, w, r⟩ := fun {lt} t ms w r r' g ct =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)).symm, fun mde => (DroppedParts.fair_put (w := w) mde).symm⟩,
      (map_map.trans (map_congr_left fun m u => by exact ((tj m).2 (g m u)).symm)).symm, rfl,
      fun (m : Move (pf (symOps lt) (cV P two em R lt) (fE P two em R lt))) f => by
        have a : (step (symEnv accts roles lt) w m).isSome = ((step (symEnv accts roles lt) (dw w) (DroppedParts.reM _ m)).isSome &&
            can (symEnv accts roles lt) w.K (extra m)) := (Classical.em _).elim (fun o => by
          rw [(go hP hv hl t ms.reverse (fun m u => g m (mem_reverse.1 u)) ct (by rw [reverse_reverse]; exact r) (by rw [← map_reverse, reverse_reverse]; exact r') o).isSome]
          cases m <;> first | exact (Bool.and_true _).symm | cases o) (DroppedParts.w_adm (X := (w.K, w.view)) wdE rfl)
        refine ⟨_, _, (tj (accts := accts) (roles := roles) m).1, Eq.trans ?_ f, a⟩
        change Move.formed (c := WireForms.alt _ (fE P two em R lt)) _ (DroppedParts.put _ w _) (DroppedParts.reM _ m) = m.formed _ w
        cases m <;> first | exact (a.trans (Bool.and_true _)).symm | rfl | (simp only [DroppedParts.reM, Move.formed, DroppedParts.put_len]; try rfl), fun v => by
        unfold txD; erw [DroppedParts.put_pack (w := w) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  have on : ∀ {x}, dk em roles (reverse x) = true → dark roles x = true ∧ uncut em (reverse x) = true := fun h =>
    (Bool.and_eq_true_iff.1 h).imp_left all_reverse.symm.trans
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o => ?_⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    have g := dark_moves _ r0 (on o).1; have ct := RefuseUnsorted.cut_moves _ r0 (on o).2
    obtain ⟨_, r', rfl⟩ := (runs hP hv hl t ms.reverse g ct).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w r r' (fun m u => g m (mem_reverse.2 u)) ct⟩
  · have e : (ms.map up).map (DroppedParts.reM (fE P two em R lt)) = ms := map_map.trans ((map_congr_left fun m _ => by cases m <;> rfl).trans (map_id' _))
    have g : ∀ m ∈ ms.map up, oneM (symEnv accts roles lt) m := forall_mem_map.2 fun y u => by
      have := dark_moves ms.reverse (by rw [reverse_reverse]; exact r) (on o).1 y (mem_reverse.2 u); cases y <;> exact this
    have ct : Cut.CutL em (ms.map up).reverse := by
      erw [← map_reverse]; exact (RefuseUnsorted.cut_moves ms.reverse (by rw [reverse_reverse]; exact r) (on o).2).map fun m => by cases m <;> rfl
    have := runs hP hv hl t (ms.map up).reverse (fun m q => g m (mem_reverse.1 q)) ct
    generalize ms.map up = ns at e g ct this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => subst q; exact ⟨_, pair t ns _ z r g ct⟩
variable {u v : VP P two R em accts roles} {p q : SP P two R em accts roles}
instance : Keys (designN P two R em none) := ⟨fun _ _ _ => rfl, fun _ _ _ => nofun⟩
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_same a.inp]
theorem Pair.seen (a : Pair u p) (i x) : p.seen i x = u.seen i x := by simp only [Play.seen, a.inp, a.view, a.lt]
theorem oeq_tr (a : Pair u p) (b : Pair v q) {i x y} : OEq p.lt q.lt (p.seen i x) (q.seen i y) ↔ OEq u.lt v.lt (u.seen i x) (v.seen i y) := by
  rw [a.seen, b.seen, a.lt, b.lt]
/-- an empty forged block with one public item is admissible iff its words are known -/
def probe (x : Doc Term) : Move (designV P two R em Term (symOps lt)) := .forge 0 [] [.own (.d 0 x.words) .d]
theorem probe_ok {w x} : (step EE w (probe (P := P) (two := two) (em := em) (R := R) (lt := lt) x)).isSome = can EE w.K x := by
  have : can EE w.K (dFact (.d 0 x.words)) = can EE w.K x := Bool.eq_iff_iff.2 (by
    rw [can_iff, can_iff]; exact (cl_tup (P := fun y => Term.known w.K y = true)).trans (by simp [cl_n, cl_ws, symEnv]))
  rw [← this]; simp only [probe, step]; erw [runSteps, Option.all_some]
  generalize h : can EE w.K (dFact (.d 0 x.words)) = z; erw [h]; cases z <;> rfl
variable (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak}
include sim
theorem priv_S (h : PrivAt (designV P two R em) mde B L accts roles) : PrivAt (designN P two R em none) mde (fun x => B x && dk em roles x) L accts roles := by
  intro p q g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b).1 e)
    have o2 := (one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r o2
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d).2 x4⟩
  · obtain ⟨n0, x0, t0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, y1, z1⟩ := b.adm m1 f1
    replace e := (oeq_tr a b).1 e
    obtain ⟨_, z, od⟩ := oeq_iff.1 e
    have .cons i w := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
    generalize Z _ _ = S at z od i w
    have f : ∀ {d d'}, PR (C2 S) d d' → OEq u.lt v.lt (u.seen 0 [d]) (v.seen 0 [d']) := fun k => oeq_of z od (.cons (PR.app (.cons k .nil) i.init) w)
    have sb : ∀ {d s x}, TJ d s x → d.words ⊆ s.words ∧ x.words ⊆ s.words := fun h => by
      cases h; exact ⟨fun _ => id, nofun⟩; constructor <;> intro y <;> simp only [Doc.tup, Doc.list, Doc.words, mem_append] <;> grind
    have k : PR (C2 S) n0.input n1.input ∧ PR (C2 S) x0 x1 := by
      have i := i.last
      generalize n0.input = d at t0; generalize n1.input = d' at t1; generalize m0.input = s at t0 i; generalize m1.input = s' at t1 i
      cases t0 <;> cases t1
      · exact ⟨i, .nil⟩
      · next n _ _ => cases i with | cons c => cases c; exact absurd rfl (n _)
      · next n => cases i with | cons c => cases c; exact absurd rfl (n _)
      · simp only [Doc.tup, Doc.list, pr_cons] at i ⊢; exact ⟨⟨i.1, i.2.1.1, i.2.2⟩, i.2.1.2⟩
    have wf' : ∀ {a b : List Term}, a ⊆ m0.input.words → b ⊆ m1.input.words → (a ++ b).all Term.wf = true := fun s t =>
      all_eq_true.2 fun y m => all_eq_true.1 wf y (mem_append.2 ((mem_append.1 m).imp (s ·) (t ·)))
    have pw : ∀ {lt x}, (probe (P := P) (two := two) (em := em) (R := R) (lt := lt) x).input = .tup 3 [.n 0, .set .nil, .list [.tup 0 [.tup 2 [.n 0, .ws x.words], .tup 2 []]]] := rfl
    have ps : ∀ {lt x}, (probe (P := P) (two := two) (em := em) (R := R) (lt := lt) x).input.words ⊆ x.words := fun {_ x} y m => by
      rw [pw] at m; simp only [Doc.tup, Doc.list, Doc.words, mem_append, not_mem_nil, false_or, or_false] at m; exact (cl_ws (P := (· ∈ x.words))).2 (fun _ => id) y m
    rw [z0, z1, Bc n0 n1 (wf' (sb t0).1 (sb t1).1) y0 y1 (f k.1), ← probe_ok, ← probe_ok,
      Bc _ _ (wf' (ps.trans (sb t0).2) (ps.trans (sb t1).2)) rfl rfl (f ?_)]
    have lw : ∀ {d d'}, PR (C2 S) d d' → LR (C2 S) d.words d'.words := fun h => by
      induction h with | w r => exact lr_cons.2 ⟨r, lr_nil⟩ | n | nil => exact lr_nil | cons _ _ i j => exact i.app j | set _ i => exact i
    rw [pw, pw]; simp only [Doc.tup, Doc.list, pr_cons, pr_n, pr_nil, pr_set, pr_ws, lw k.2, and_self]
theorem count_S (h : CountAt (designV P two R em) mde B L accts roles) : CountAt (designN P two R em none) mde (fun x => B x && dk em roles x) L accts roles := by
  intro p q g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v g g' l ((oeq_tr a b).1 e)
  have k : ∀ d, Fr mde (fun x => B x && dk em roles x) L p p d → Fr mde B L u u d := fun d ⟨r', x1, x2, x3, x4, x5⟩ => by
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' o1
    exact ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, (oeq_tr a c).1 x4, (c.seen ..).symm.trans x5⟩
  refine ⟨f, fun d x => ?_, fun d d' x y => f2 d d' (k d x) (k d' y)⟩
  obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ (k d x)
  have o2 := (one_act (y1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨w', c⟩ := (sim accts roles).2 w o2
  exact ⟨w', c.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨c.good ▸ y2, c.ev.1 ▸ o2⟩, by rw [b.ev.1, c.ev.1]; exact y3, (oeq_tr a c).2 y4, (c.seen ..).trans y5⟩
theorem whole_S (h : WholeAt (designV P two R em) mde B L accts roles) : WholeAt (designN P two R em none) mde (fun x => B x && dk em roles x) L accts roles := by
  intro p q g g' l n i i'
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p o; obtain ⟨v, b⟩ := (sim accts roles).1 q o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : VP P two R em accts roles} {p}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun a i =>
    forall_mem_map.1 (a.inp ▸ (forall_mem_map (P := (· = Doc.nil))).2 i)
  have ln : ∀ {u : VP P two R em accts roles} {p}, Pair u p → p.ms.length = u.ms.length := fun a => by simpa using congrArg length a.inp
  obtain ⟨r, x1, x2, x3⟩ := h u v g g' l ((ln a).symm.trans (n.trans (ln b))) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r ((one_act (x1.trans b.ev.2.1.symm)).trans o')
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d).2 x3⟩
end LedgerRules.Criterion.UnseenMerges.NearestNode
