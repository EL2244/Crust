import LedgerRules.KeptShieldedForm
/-! The liveness laws for the node under the kept profile. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extV extEK appV appV' appEK msgE un_at tab_notk mem_unS)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {p : Plan W} {nk all f x1 rg} {full : Bool}
theorem tabK_fst (l : List (Ce W)) : (l.flatMap (·.tabK o)).map (·.1) = (l.map (·.cw o)).flatMap (poolK o) := by
  rw [map_flatMap, flatMap_map]; exact flatMap_congr fun y _ => by rw [poolK, ← tab_fst, Ce.tabK, map_map, map_map]; rfl
theorem tab_cases {ok y} (h : CeOk o P e ok y) : ∀ z ∈ y.tab o, RE o P Hs e z.1 z.2 = some [] ∨
    z = (.row (cv0 o (noM o y.x)) (stpE o (cv0 o (noM o y.x)) y.y) (sOf o y.x), .row y.y.1 y.y.2) :=
  have l := cws_ok (o := o) (P := P) (Hs := Hs) (e := e) (sOf o y.x) y.as (stpE o (cv0 o (noM o y.x)) y.y)
  forall_mem_cons.2 ⟨.inl (if_pos ⟨h.1, (length_map _).trans h.2.2.1, l.2.1, h.2.1⟩), forall_mem_cons.2 ⟨.inr rfl, fun z m => .inl (l.2.2.2 z m).1⟩⟩
theorem mkEK {ch} (k) : (extEK o P em Hs e low (arch o P Hs) full).mkBlk ch [k] = ([k.1], k.2.map (·.2) ++ []) :=
  Prod.ext (congrArg (List.map _) (mergeSort_singleton _)) (congrArg (List.flatMap _) (mergeSort_singleton _))
theorem mkEK0 {ch} : (extEK o P em Hs e low (arch o P Hs) full).mkBlk ch [] = ([], []) :=
  Prod.ext (congrArg (List.map _) mergeSort_nil) (congrArg (List.flatMap _) mergeSort_nil)
theorem kept_some {l : List (Fact W)} {zs : List (CwE W)} (a : l.filterMap Fact.cell = zs.map (·.1)) (b : ∀ z ∈ zs, z.2.2.length = e) :
    keptE o e (l ++ []) (zs.map (·.2) ++ []) = some (unS l ++ zs.flatMap (poolK o)) := by
  simp only [keptE, append_nil, a, length_map, true_and, forall_mem_map, zip_map', map_id']; exact if_pos b
def lvEK : Lv (extEK o P em Hs e low (arch o P Hs) full) := let L := lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)
  { pk := (·.1), emb x := .k (.v x), embW := .k, keys := keysE o P, like := Safe.X.likeEK (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 l _ k := ⟨congrArg Prod.fst (mkEK (ch := l) k), rfl⟩
    mk0 l := ⟨congrArg Prod.fst (mkEK0 (ch := l)), fun _ _ h => (congrArg _ mkEK0).trans (congrArg (Option.bind · _)
      ((appV' (low := low) (ar := arch o P Hs) pass_nil).trans (appK (low := low) h)))⟩
    again a h := let ⟨_, a, k, q⟩ := appEK a; q ▸ (congrArg (Option.bind · _) (L.again a h)).trans (congrArg (Option.map _) k)
    agg h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a; ⟨y, a, e ▸ g ▸ (mergeSort_perm _ _).subset⟩
    inv := fun {_ _ ch _ _ _ _ _ _ _} h => let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a
      e ▸ g ▸ ⟨y.2, length_map (as := ch) (·.1) ▸ a, fun _ _ m => mem_append_left _ (mem_map.2 ⟨_, mem_filter.2 ⟨m, rfl⟩, rfl⟩)⟩
    wit _ _ _ := subset_append_left .., sign _ _ := rfl, few := (lvE (em := em) (Hs := Hs) (e := e) (low := low) (full := full) (ride := true)).few
    goes := fun hP _ ch p _ _ _ an ws fee dp _ _ b _ _ (tab : List (FactK W × WitE W)) ok h ⟨_, _, g⟩ ⟨x, eb⟩ pv hR nd sg fk ap => by
      have fc : Pack.facts o P [(b, ch.length - dp, an.word o P)] = (tabOf o P b (an.word o P) ws).map (·.1) := eb ▸ h.facts (Hs := Hs) hP g x fee _ _
      have f2 : (Pack.facts o P [(b, ch.length - dp, an.word o P)]).filterMap Fact.cell = ((p.chains o P e).map (·.cw o)).map (·.1) := by
        rw [show ((p.chains o P e).map (·.cw o)).map (·.1) = (p.links o P).map (·.1) by simp only [Plan.chains, map_map]; rfl, links_fst h, eb]
        simp only [Pack.facts, Body.facts, hP.on, flatMap_cons, flatMap_nil, append_nil, ← h.lenAs, filterMap_flatMap, map_eq_flatMap]; rfl
      have co := cells_ok (e := e) hP h sg fk
      let V : List (FactK W × WitE W) := ((tabOf o P b (an.word o P) ws).filter fun y => notS (.own y.1 y.2)).map fun y => (.k y.1, .k y.2)
      have mV : ∀ {z}, z ∈ V ↔ ∃ (j : Nat) (y : _), ws[j]? = some y ∧ z = (.k (.v (b.vpub o P (an.word o P) j)), .k (.v [] y.1)) :=
        ⟨fun m => (by
          obtain ⟨y, my, rfl⟩ := mem_map.1 m
          obtain ⟨j, u, q, rfl | rfl⟩ := (mem_tabOf o P).1 (mem_filter.1 my).1
          · exact ⟨j, u, q, rfl⟩
          · cases (mem_filter.1 my).2),
         fun ⟨j, y, q, e⟩ => mem_map.2 ⟨_, mem_filter.2 ⟨(mem_tabOf o P).2 ⟨j, y, q, .inl rfl⟩, rfl⟩, e.symm⟩⟩
      have q : ∀ y l, ((extEK o P em Hs e low (arch o P Hs) full).claims ([y], l)).1 = unS (Pack.facts o P [y]) ++ l.flatMap (poolK o) := fun y l =>
        congrArg (unS · ++ _) (if_pos (door_one y))
      have pv' := pv; rw [← length_map (as := ch) (·.1)] at pv'
      refine ⟨([(b, ch.length - dp, an.word o P)], (p.chains o P e).map (·.cw o)), (V ++ (p.chains o P e).flatMap (·.tabK o)).map (fun z => .own z.1 z.2) ++ [],
        (V ++ (p.chains o P e).flatMap (·.tabK o)).reverse ++ tab, _, (congrArg (Option.map _) (congrArg (Option.map _) pv')).trans ?_, rfl,
        runS_own (F := FactK W) _ tab (forall_mem_append.2 ⟨fun z m => ?_, fun z m => ?_⟩), q _ _ ▸ fun g m => ?_,
        (congrArg _ (mkEK _)).trans <| (congrArg (Option.bind · _) ((appV' (low := low) (ar := arch o P Hs) (pass_one _)).trans (appK (low := low) ap))).trans
          (congrArg (Option.map _) (kept_some f2 (forall_mem_map.2 fun y m => (cws_ok (P := P) (Hs := Hs) (e := e) (zero o) _ _).1.trans (co y m).2.2.1))),
        q _ _ ▸ Subset.refl _, fun lk u j y m => congrArg (Option.bind · _) ((u _ (mem_append_left _ (mem_unS (fc ▸ mem_map_of_mem (f := (·.1))
          ((mem_tabOf o P).2 ⟨j, y, m, .inl rfl⟩)) rfl))).trans (?_ : _ = some (WitE.k (.v [] y.1))))⟩
      · rw [length_map, append_nil, map_append]
        refine congrArg (fun l => some (_, l ++ _, ())) (Eq.trans (congrArg (fun g => (filter g _).map liftK) (funext fun s => (?_ : _ = notS s))) ?_)
        · rcases s with ⟨_ | _ | _, _⟩ | _ <;> rfl
        · simp only [V, filter_map, map_map]; rfl
      · obtain ⟨j, y, q, rfl⟩ := mV.1 m; exact ⟨_, (hR j y q).1, rfl⟩
      · obtain ⟨y, my, m⟩ := mem_flatMap.1 m; obtain ⟨z, mz, rfl⟩ := mem_map.1 m
        exact let ⟨s, a, b⟩ := tab_ok (Hs := Hs) (co y my) z mz; ⟨s, (congrArg (RE o P Hs e · _) (un_at ..)).trans a, b⟩
      · erw [map_append, map_reverse, map_append, tabK_fst]
        refine mem_append_left _ (mem_reverse.2 (mem_append.2 ((mem_append.1 m).imp_left fun m => ?_)))
        obtain ⟨_, m1, rfl⟩ := mem_map.1 m
        obtain ⟨_, m2, rfl⟩ := mem_map.1 (fc ▸ (mem_filter.1 m1).1 :)
        obtain ⟨j, y, q, rfl | rfl⟩ := (mem_tabOf o P).1 m2
        · exact mem_map.2 ⟨_, mV.2 ⟨j, y, q, rfl⟩, rfl⟩
        · cases (mem_filter.1 m1).2
      · refine look_of_fun (c := coreEK o P em Hs e low (arch o P Hs) full) tab (mem_reverse.2 (mem_append_left _ (mV.2 ⟨j, y, m, rfl⟩))) fun z mz => ?_
        obtain ⟨i, y', q, k⟩ := mV.1 ((mem_append.1 (mem_reverse.1 mz)).resolve_right fun q => by
          obtain ⟨_, _, q⟩ := mem_flatMap.1 q; obtain ⟨_, a, q⟩ := mem_map.1 q; exact tab_notk a (Prod.mk.inj q).1)
        obtain ⟨g1, rfl⟩ := Prod.mk.inj k
        subst eb
        exact congrArg WitE.k (h.own hP g x fee nd m _ ((mem_tabOf o P).2 ⟨i, y', q, .inl (by rw [FactK.k.inj g1])⟩)) }
end LedgerRules.ChainCircuits.Variants
