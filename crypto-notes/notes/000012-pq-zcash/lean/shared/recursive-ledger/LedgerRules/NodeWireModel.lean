import LedgerRules.WireOrderTransfer
/-! The recursive design's node model (wire order and pool parts, the tower profile) against the games' core, while no pack is shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.PlanWorlds.WireOrder.PoolParts
open LedgerRules.PassiveSlot
open LedgerRules.Criterion.UnseenMerges hiding Pair SP Sim admit_S agg_ok cG count_S de_dq fG fS frame_tr instKeysDesignS kind obl_S oeq_tr owes priv_S seen_tr sim_K ti whole_S
open LedgerRules.Criterion.UnseenMerges.PoolPartsShown hiding Pair SP Sim admit agg_ok count_S designPS frame_tr go instKeysDesignPSNoneNat oeq_tr priv_S run_can run_no runs seen_tr sim tj up wdS whole_S
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms TwoOrders.WireForms.DroppedParts List
variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
local notation "cP" => pf (symOps lt) (cG P Hs lt) (fS P Hs lt)
local notation "cK" => WireForms.alt (cG P Hs lt) (fG P Hs lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => DroppedParts.reM (o := symOps lt) (F := fS P Hs lt) (fG P Hs lt)
variable {N : Nat → Nat → Prop}
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) (t : StrictTotal lt)
include hP hv hl t
theorem run_no (pv : List Bool) : ∀ (ms : List (Move cK)) {w}, ms.reverse.map isProve <+: pv → (∀ m ∈ ms, oneM EE m) →
    run EE (World.start _) ms.reverse = some w → Clean (No (Idle pv)) w
  | [], _, _, _, r => by cases r; exact ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  | m :: ms, v, p, g, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨w, ru, s⟩ := bind_some r
    rw [reverse_cons, map_append] at p
    have ih := run_no pv ms ((prefix_append ..).trans p) (fun m q => g m (.tail _ q)) ru
    have D : Duty cK { EE with coin := fun t i => if pv.getD (t - 1) true then .num 0 else .coin (3 * t) i } (No (Idle pv)) :=
      core_duty no_closed hl.pub (virtPub_empty hv) hP (hl.sound _ (Safe.ord_of t) (numInj_sym lt))
        (fun K x k e => no_built (fun y q => k y (by simpa using q)) x _ e)
        (fun t i => by dsimp only; split; trivial; next n => exact fun h => n (by simpa using h.2)) (fun t i h => by have := h.1; omega) (fun t h => by have := h.1; omega)
        fun p j => by simp [pak, pakV, key, box, symOps, symEnv, No, Term.ofList]
    refine step_clean D ih (m := m) (Eq.trans ?_ s) fun _ _ => trivial
    have e : pv.getD (w.t - 1) true = isProve m := by obtain ⟨z, rfl⟩ := p; simp [run_t ms ru]
    have g := g m (.head _)
    cases m
    case plan => cases (g : _ = 0); simp only [step, ite_true, e, isProve]; rfl
    all_goals simp only [step, Priv.Age.steps_coin, e, isProve] <;> rfl
omit hP hv hl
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
theorem agg_ok (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, oneM EE m) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cK) (ms.map dn).reverse = some (DroppedParts.put (fG P Hs lt) w X)) : DroppedParts.AggOk (fG P Hs lt) EE w := by
  intro y m0 op ks z mk e0
  have n := knows_sym (accts := accts) (roles := roles) (lt := lt); have law := hl.sound _ (Safe.ord_of t) (numInj_sym lt)
  have cl := run_clean (n.duty hl.pub (virtPub_empty hv) hP law) r' fun _ _ => trivial
  have od := run_no hP hv hl t (ms.reverse.map isProve) (ms.map dn) (by
    rw [← map_reverse, map_map, map_congr_left (g := isProve) fun m _ => by cases m <;> rfl]; exact prefix_rfl)
    (forall_mem_map.2 fun m u => by have := g m u; cases m <;> exact this) r'
  have cn := run_can t _ ms prefix_rfl g r
  have nc : ∀ M, ∀ y ∈ (range M).map ((EE).coin w.t), ¬ No (Idle (ms.reverse.map isProve)) y := fun M =>
    forall_mem_map.2 fun i _ h => h ⟨Nat.mul_mod_right .., by simp [run_t ms r]⟩
  generalize Idle _ = N at od cn nc
  have m := mem_map_of_mem (f := DroppedParts.reN (fG P Hs lt)) m0
  have mk' : ∀ k ∈ ks, some (DroppedParts.reK (fG P Hs lt) k) ∈ (DroppedParts.put (fG P Hs lt) w X).packs := fun k u => mem_map_of_mem (f := Option.map _) (mk k u)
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
  have A := archOk hP law y.chain; have q := archQ (o := symOps lt) (P := P) (Hs := nrm P Hs) (od.nodes _ m)
  have wq := fun a => A.wordQ (y := a) gc hl.pub q.1 q.2
  have pk : ∀ k ∈ ks.map (·.pack.1), DQ (No N) (dPack k) := forall_mem_map.2 fun k u => (od.packs _ (mk' k u)).1
  refine ⟨No N, fun x o => Bool.eq_iff_iff.2 ⟨known_via (fun x u nx px => ?_) x _ o, known_via (fun x u nx px => ?_) x _ o⟩,
    dq_pS.2 gc (dq_pack.2 fun x u => dq_pack.1 (aggQ wq pk e) x (mem_sortOn.1 u)), ?_⟩
  · refine known_mem (mem_append_left _ ?_) px
    replace u := (mem_append.1 u).resolve_right fun u => nc _ x u nx
    simp only [pruned, mem_append, mem_flatMap, mem_map] at u ⊢
    exact u.imp (.imp_right fun ⟨z, a, b⟩ => ⟨z, a, dq_bS.1 (fun _ => id) x b⟩) fun ⟨_, ⟨z, a, rfl⟩, b⟩ => ⟨_, ⟨z, a, rfl⟩, mem_append_left _ (dq_pS.1 (fun _ => id) x b)⟩
  · rcases mem_append.1 ((mem_append.1 u).resolve_right fun u => nc _ x u nx) with u | u
    · rcases mem_append.1 u with u | u
      · exact known_mem (mem_append_left _ (mem_append_left _ (mem_append_left _ u))) px
      · obtain ⟨z, a, b⟩ := mem_flatMap.1 u
        exact dq_bS.2 (n.cl _) (fun j p => n.mem _ j (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨z, a, p⟩)))) (cl.nodes _ m z (mem_of_mem_take a) j p)) x b
    · obtain ⟨z, a, b⟩ := mem_flatMap.1 u; obtain ⟨k, a', rfl⟩ := mem_map.1 a
      have kn := (dq_pS (P := P) (k := k.pack.1)).2 (n.cl (pubA cK EE w.t (DroppedParts.reN _ y) (ks.map (·.pack.1)))) fun j p => n.mem _ j
        (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem a', p⟩))) ((cl.packs _ (mk' k a')).1 j p)
      refine (mem_append.1 b).elim (kn x) fun b => ?_
      obtain ⟨_, s0, v⟩ := words_list.1 b; obtain ⟨s, b, rfl⟩ := mem_map.1 s0
      obtain ⟨⟨j, mj, e1⟩, e2, _, _, e3, e4⟩ := (c _ a).1 s b
      simp only [Piece.doc, e1, e2, e3, Doc.list, Doc.bag, Doc.words, map_cons, map_nil, mem_append, mem_cons, not_mem_nil, or_false, false_or] at v
      rcases v with rfl | rfl
      · exact absurd e4 nx
      · exact kn _ (words_list.2 ⟨_, mem_map_of_mem mj, .head _⟩)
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
      exact ⟨dq_cons.2 ⟨dq_w.2 (wq _ (mem_of_getElem? ea)), dq_lw.2 (A.liftQ gc hl.pub q.1 q.2 g)⟩,
        forall_mem_singleton.2 (gc.vfact d.1 d.2 j)⟩
    · cases e
theorem wdS : Wd (fS P Hs lt) (fG P Hs lt) EE := let h := (owes (accts := accts) (roles := roles) (Hs := Hs) hP hv hl t).wd
  ⟨fun _ _ => (h.pack ..).symm, fun _ _ => (h.blk ..).symm, fun _ _ => (h.mk' ..).symm, h.agg.symm, fun _ _ => (h.inj ..).symm⟩
theorem go (ms : List (Move cP)) {w X} (g : ∀ m ∈ ms, oneM EE m) (r : run EE (World.start cP) ms.reverse = some w)
    (r' : run EE (World.start cK) (ms.map dn).reverse = some (DroppedParts.put (fG P Hs lt) w X)) (k : KR X.1 w.K) {m} (o : oneM EE m) : DroppedParts.Goal (fG P Hs lt) EE w X m :=
  DroppedParts.w_step (wdS hP hv hl t) k.kn.symm (fun n u a b => (((owes hP hv hl t).at' _ _ r').1 _ (mem_map_of_mem u) a b).symm) (agg_ok hP hv hl t ms g r r') (fun _ _ _ => rfl) o
theorem runs : ∀ ms : List (Move cP), (∀ m ∈ ms, oneM EE m) → OR (fun w w' => ∃ X, w' = DroppedParts.put (fG P Hs lt) w X ∧ KR X.1 w.K ∧ VT _ (fS P Hs lt) (ms.map dn) w.ev X.2 w.view)
    (run EE (World.start cP) ms.reverse) (run EE (World.start cK) (ms.map dn).reverse)
  | [], _ => .some ⟨([], []), rfl, ⟨nofun, nofun⟩, .nil⟩
  | m :: ms, o => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms fun m q => o m (.tail _ q)).bind fun w _ r r' ⟨X, e, k, v⟩ => ?_
    subst e
    refine (go hP hv hl t ms (fun m q => o m (.tail _ q)) r r' k (o m (.head _))).imp fun _ _ s s' ⟨u, e, d, d', a, b, g, z⟩ => ?_
    obtain ⟨_, _, p, ⟨q, _⟩, _⟩ := step_said s; obtain ⟨_, _, _, ⟨q', y⟩, _⟩ := step_said s'
    subst a b; injection p with _ p; injection q with q0 q; injection q' with q1; subst q0 q1
    exact ⟨(add d' X.1, d' :: X.2), rfl, ((owes hP hv hl t).at' ((m :: ms).map dn).reverse _ (by rw [map_cons, TwoOrders.run_snoc, r']; exact s')).2 _ _ _ _ _ _ g y (z ▸ k),
      .cons g (p ▸ q ▸ v)⟩
omit hP hv hl t
abbrev SP (P Hs accts roles) := Play (designPSH P Hs none) accts roles
structure Pair (u : KP P Hs accts roles) (p : SP P Hs accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  len : p.ms.length = u.ms.length ∧ p.w.view.length = u.ms.length
  inp : ∀ (k : Nat) a b, u.ms[k]? = some a → p.ms[k]? = some b → TI u.lt P a.input b.input
  ent : ∀ (k : Nat) e d, u.x[k]? = some e → p.w.view.reverse[k]? = some d → TE u.lt P (PlanWorlds.inp u k) e (PlanWorlds.ent u k) d
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n x, TJ u.lt P n.input m.input x ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = ((step (symEnv accts roles u.lt) u.w n).isSome && can (symEnv accts roles u.lt) u.w.K x)
  tx : ∀ v, txD p v = txD u v
variable (P Hs) in
def Sim : Prop := ∀ accts roles, (∀ p : SP P Hs accts roles, dark roles p.x = true → ∃ u, Pair u p) ∧ ∀ u : KP P Hs accts roles, dark roles u.x = true → ∃ p, Pair u p
def up : Move cK → Move cP
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer (a, []) b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem tj (m : Move cP) : TJ lt P (dn m).input m.input (extra m) ∧ (oneM EE m → TI lt P (dn m).input m.input) := by
  have s : ∀ st, docSteps (c := cP) st = docSteps (c := WireForms.alt _ (fS P Hs lt)) st := fun _ => by krfl
  have a := ti (dn m)
  cases m
  case offer => exact ⟨by simp only [DroppedParts.reM, Move.input, s, steps_re (F := fG P Hs lt) (F' := fS P Hs lt)]; exact .offer .., nofun⟩
  all_goals (simp only [Move.input, s]; exact ⟨.ti a, fun _ => a⟩)
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : PLaw P Hs Ok) : Sim P Hs := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (pf (symOps lt) (cG P Hs lt) (fS P Hs lt)))) (w : World (pf (symOps lt) (cG P Hs lt) (fS P Hs lt))) X r r',
      (∀ m ∈ ms, oneM (symEnv accts roles lt) m) → KR X.1 w.K → VT _ (fS P Hs lt) (ms.reverse.map (DroppedParts.reM (fG P Hs lt))) w.ev X.2 w.view →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms.map (DroppedParts.reM (fG P Hs lt)), DroppedParts.put (fG P Hs lt) w X, r'⟩ ⟨lt, t, ms, w, r⟩ := fun {lt} t ms w X r r' g k v =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)).symm, fun mde => (DroppedParts.fair_put (w := w) mde).symm⟩,
      ⟨(length_map _).symm, v.get.1.2.2.trans ((length_map _).trans (length_reverse.trans (length_map _).symm))⟩,
      fun j a b x y => (Option.some.inj ((getElem?_map.trans (congrArg _ y)).symm.trans x) : DroppedParts.reM (o := symOps lt) (F := fS P Hs lt) (fG P Hs lt) b = a) ▸ (tj b).2 (g b (mem_of_getElem? y)), fun j e d x y => by
        have := v.get.2 j e d x y; rw [← map_reverse, reverse_reverse] at this
        change TE _ _ (((ms.map (DroppedParts.reM (fG P Hs lt))).map Move.input).getD j .nil) e (X.2.reverse.getD j .nil) d
        generalize getD _ j _ = i at this; generalize getD _ j _ = d0 at this
        cases this with
        | same z => exact .same z
        | mine => exact .mine ..
        | forgeNo _ _ _ z => exact .forgeNo _ _ _ z | forge _ _ _ _ _ z => exact .forge _ _ _ _ _ z
        | unseen => exact .unseen | none => exact .none _ | send => exact .send .. | no => exact .no | offer => exact .offer ..,
      fun (m : Move (pf (symOps lt) (cG P Hs lt) (fS P Hs lt))) f => by
        have a : (step (symEnv accts roles lt) w m).isSome = ((step (symEnv accts roles lt) (DroppedParts.put (fG P Hs lt) w X) (DroppedParts.reM _ m)).isSome &&
            can (symEnv accts roles lt) X.1 (extra m)) := (Classical.em _).elim (fun o => by
          rw [(go hP hv hl t ms.reverse (fun m u => g m (mem_reverse.1 u)) (by rw [reverse_reverse]; exact r) (by rw [← map_reverse, reverse_reverse]; exact r') k o).isSome]
          cases m <;> first | exact (Bool.and_true _).symm | cases o) (DroppedParts.w_adm (wdS hP hv hl t) k.kn.symm)
        refine ⟨_, _, (tj (accts := accts) (roles := roles) m).1, Eq.trans ?_ f, a⟩
        change Move.formed (c := WireForms.alt _ (fG P Hs lt)) _ (DroppedParts.put _ w X) (DroppedParts.reM _ m) = m.formed _ w
        cases m <;> first | exact (a.trans (Bool.and_true _)).symm | rfl | (simp only [DroppedParts.reM, Move.formed, DroppedParts.put_len]; try rfl), fun v => by
        unfold txD; erw [DroppedParts.put_pack (w := w) (X := X) v]; cases h : w.pack? v <;> erw [h] <;> rfl⟩
  have on : ∀ {x}, dark roles (reverse x) = true → dark roles x = true := fun h => all_reverse.symm.trans h
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o => ?_, fun ⟨lt, t, ms, w, r⟩ o => ?_⟩
  · have r0 := r; rw [← reverse_reverse ms] at r0
    have g := dark_moves _ r0 (on o)
    obtain ⟨_, r', X, rfl, k, v⟩ := (runs hP hv hl t ms.reverse g).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w X r r' (fun m u => g m (mem_reverse.2 u)) k v⟩
  · have e : (ms.map up).map (DroppedParts.reM (fG P Hs lt)) = ms := map_map.trans ((map_congr_left fun m _ => by cases m <;> rfl).trans (map_id' _))
    have g : ∀ m ∈ ms.map up, oneM (symEnv accts roles lt) m := forall_mem_map.2 fun y u => by
      have := dark_moves ms.reverse (by rw [reverse_reverse]; exact r) (on o) y (mem_reverse.2 u); cases y <;> exact this
    have := runs hP hv hl t (ms.map up).reverse fun m q => g m (mem_reverse.1 q)
    generalize ms.map up = ns at e g this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => obtain ⟨X, rfl, k, v⟩ := q; exact ⟨_, pair t ns _ X z r g k v⟩
end LedgerRules.Criterion.PlanWorlds.WireOrder.PoolParts
