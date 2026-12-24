import LedgerRules.CoreDuties
import LedgerRules.NodeAggGame
/-! The laws of liveness and of the stranger. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants.CoreGames
open Safe List
open Safe.X (appV appV')
open Safe.X.SignedPlans (coreX extB appB mem_fB)
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {full : Bool}
theorem appN {s b s'} (q : Blk.pass o P em b = true) (h : apply o P Hs s b = .ok s') :
    (extB o P em Hs low (arch o P Hs) full).apply s b = some (s', List.flatMap (Pack.factsB o P) b, []) :=
  congrArg (Option.map _) ((appV' (low := low) (ar := arch o P Hs) q).trans (appK (low := low) h))
omit [SvOrd] in
theorem rows_ok {ok : W × W → Bool} {y : Lk W} (h : okL o P y.1 y.2.1 = true ∧ (y.2.1.hd = true → y.2.2.2 = y.2.1.au) ∧ ok (y.2.2.2, itemS (val o) y.1) = true) :
    ∀ z ∈ rowsB o y, ∃ s, RB o P Hs z.1 z.2 = some s ∧ s.all ok = true :=
  forall_mem_cons.2 ⟨⟨[], if_pos (Bool.and_eq_true_iff.2 ⟨h.1, by cases d : y.2.1.hd; rfl; simp [ccw, h.2.1 d]⟩), rfl⟩,
    forall_mem_singleton.2 ⟨_, if_pos (beq_self_eq_true _), (Bool.and_true _).trans h.2.2⟩⟩
def lvB (sm : P.maxN < 32768) : Lv (extB o P em Hs low (arch o P Hs) full) := let L := lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)
  { pk := id, emb x := .k (.v x), embW := .k, keys := keysW o, like := Safe.X.SignedPlans.likeB (Safe.X.arch_faithful o P Hs), small := sm, ar := rfl
    txs _ := rfl, mk1 := L.mk1, wit _ _ _ := Subset.refl _, sign _ _ := rfl, few := fewW
    mk0 l := ⟨(L.mk0 l).1, fun _ _ h => (congrArg _ (L.mk0 l).1).trans (appN pass_nil h)⟩
    again a h := by obtain ⟨_, a', rfl⟩ := appB a; exact congrArg (Option.map _) (L.again a' h)
    agg := fun {_ _ _ co _} h => by obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 h; exact L.agg (co := co) (r := y) a
    inv h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a
      e ▸ g ▸ ⟨y.2, a, fun _ _ m => mem_append_left _ (mem_map.2 ⟨_, mem_filter.2 ⟨m, rfl⟩, rfl⟩)⟩
    goes := fun hP _ ch p _ _ _ an ws fee dp _ _ _ _ _ (tab : List (FactW W × WitW W)) ok h cc ⟨_, _, e⟩ ⟨x, eb⟩ pv hR nd sg fk ap => by
      subst eb
      generalize eb : p.body o P Hs x fee ws = b at *
      have bh : b.toHd = p.q.hd := eb ▸ rfl
      let V : List (FactW W × WitW W) := ((tabOf o P b (an.word o P) ws).filter fun y => noS (.own y.1 y.2)).map fun y => (.k y.1, .k y.2)
      have mV : ∀ {z}, z ∈ V ↔ ∃ (j : Nat) (y : _), ws[j]? = some y ∧ z = (.k (.v (b.vpub o P (an.word o P) j)), .k (.v [] y.1)) :=
        ⟨fun m => (by
          obtain ⟨y, my, rfl⟩ := mem_map.1 m
          obtain ⟨j, u, q, rfl | rfl⟩ := (mem_tabOf o P).1 (mem_filter.1 my).1
          · exact ⟨j, u, q, rfl⟩
          · cases (mem_filter.1 my).2),
         fun ⟨j, y, q, e⟩ => mem_map.2 ⟨_, mem_filter.2 ⟨(mem_tabOf o P).2 ⟨j, y, q, .inl rfl⟩, rfl⟩, e.symm⟩⟩
      have ln : ws.length = b.As.length := (h.wits_inv e).1.trans (bh ▸ h.lenAs.symm)
      have cl : ((extB o P em Hs low (arch o P Hs) full).claims [(b, ch.length - dp, an.word o P)]).1 = _ := if_pos (door_one _)
      refine ⟨_, _, (V ++ (p.links o P).flatMap (rowsB o)).reverse ++ tab, _, congrArg (Option.map _) (congrArg (Option.map _) pv), rfl,
        Eq.trans (congrArg _ ?_) (runS_own (F := FactW W) (r := []) _ _ (forall_mem_append.2 ⟨fun z m => ?_, forall_mem_flatMap.2 fun y m => rows_ok (links_ok hP h sg fk y m)⟩)),
        fun g m => ?_, (congrArg _ (L.mk1 ch ch _).1).trans (appN (pass_one _) ap), (Perm.of_eq ((append_nil _).trans cl.symm)).subset, fun lk q j y m => ?_⟩
      · simp only [V, filter_map, map_map, append_nil]; erw [map_append, map_map]; rfl
      · obtain ⟨j, y, q, rfl⟩ := mV.1 m; exact ⟨_, (hR j y q).1, rfl⟩
      · obtain ⟨_, u, q⟩ := mem_flatMap.1 ((Perm.of_eq cl).subset m)
        cases mem_singleton.1 u
        obtain ⟨f, mf, q⟩ := mem_flatMap.1 q
        refine map_subset _ (fun _ m => mem_append_left _ (mem_reverse.2 m)) ?_
        obtain ⟨j, lt, rfl | rfl⟩ := (StampAggGame.fact_iff hP).1 mf
        · cases mem_singleton.1 q
          exact mem_map.2 ⟨_, mem_append_left _ (mV.2 ⟨j, _, getElem?_eq_getElem (ln ▸ lt), rfl⟩), rfl⟩
        · have lt : j < p.q.cells.length := h.lenAs ▸ bh ▸ lt
          have s := (h.cells_pos hP).2
          obtain ⟨z, ez, e1⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans ((congrArg (·[j]?) (links_fst h)).trans
            (by rw [getElem?_map, getElem?_range lt]; rfl)))
          have v : p.q.hd.cc.getD (UInt64.ofNat j).toNat (zero o) = ccw o z := by
            rw [cc, show (UInt64.ofNat j).toNat = j by simp; omega, Plan.cc, getD_eq_getElem?_getD, getElem?_map, getElem?_range (h.lenAs ▸ lt)]
            simp [ez]
          have q : g ∈ (rowsB o z).map (·.1) := by simp only [expB, rowsB, bh, e1, Hd.spub, v] at q ⊢; exact q
          exact map_subset _ (fun _ m => mem_append_right _ (mem_flatMap.2 ⟨z, mem_of_getElem? ez, m⟩)) q
      · refine congrArg (Option.bind · _) ((q (.k (.v _)) (mem_fB.2 ⟨_, .head _, _, (StampAggGame.fact_iff hP).2 ⟨j, ln ▸ (List.getElem?_eq_some_iff.1 m).1, .inl rfl⟩, .head _⟩)).trans
          (look_of_fun (c := coreX (extB o P em Hs low (arch o P Hs) full)) tab (mem_reverse.2 (mem_append_left _ (mV.2 ⟨j, y, m, rfl⟩))) fun z mz => ?_))
        obtain ⟨i, y', q9, g⟩ := mV.1 ((mem_append.1 (mem_reverse.1 mz)).resolve_right fun q => by obtain ⟨_, _, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ := mem_flatMap.1 q)
        obtain ⟨g1, rfl⟩ := Prod.mk.inj g
        subst eb
        exact congrArg WitW.k (h.own hP e x fee nd m _ ((mem_tabOf o P).2 ⟨i, y', q9, .inl (by rw [FactW.k.inj g1])⟩)) }
open PoolPackProfiles (Up up_sortOn) in open Variants.PartlessAgg (door_of pass_mk) in
def laB (sm) (tt : StrictTotal o.lt) : StampAggGame.La (lvB (o := o) (P := P) (em := em) (Hs := Hs) (low := low) (full := full) sm) :=
  let M := laS (o := o) (P := P) (Hs := Hs) (low := low)
  { embF := .k, ex1 := expB o, exv _ _ := rfl, embO := .inr, ex := none, dr k := Up o.lt (dE o P) k ∧ (em = true → k ≠ []), em := em = true, ne h := h.2
    blks := M.blks, words := M.words
    via h := ⟨congrArg (Option.map _) h, fun g v r => by
      rcases v with (⟨ls, x⟩ | _ | _) | _ | _
      · exact let ⟨u, a, b⟩ := g ls x; ⟨.k u, congrArg (Option.map _) a, b⟩
      all_goals cases r⟩
    app e d n h := by subst e; exact appN (pass_mk tt (up_sortOn tt _ _) (fun k m => d k (mem_sortOn.1 m)) n) h
    claims k d := (Perm.of_eq (if_pos (door_of d)).symm).subset
    agg := fun {_ _ _ y} co h n => by
      obtain ⟨k, a, b, _, d⟩ := M.agg co h
      have u : Up o.lt (dE o P) k ∧ (em = true → k ≠ []) := ⟨by
        obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 a
        rw [← (Prod.mk.inj q).1]; exact up_sortOn tt _ _, fun e z => n e ((show (k : Pack W) ~ y.1 from b).symm.trans (.of_eq z)).eq_nil⟩
      exact ⟨k, u, (congrArg (Option.map _) a).trans (congrArg (fun l => some (k, l)) ((map_map ..).trans (map_congr_left fun s _ => by
        cases s; rfl; exact congrArg (Step.via _) (map_map ..)))), b, fun _ m => mem_append_left _ ((Perm.of_eq (if_pos (door_of u))).subset m), nofun, d.2⟩ }
end LedgerRules.ChainCircuits.Variants.CoreGames
