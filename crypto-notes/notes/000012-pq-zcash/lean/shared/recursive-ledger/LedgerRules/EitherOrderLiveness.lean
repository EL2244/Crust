import LedgerRules.EitherOrderShieldedForm
import LedgerRules.ProfileBoxLaws
/-! The liveness laws for profile E: L, the rows and the slot pass the box, cell by cell. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extV extE appV appV' appE msgE not_k)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {e : Nat} {low : W → U} {p : Plan W} {nk all f x1 rg} {full ride : Bool}
theorem cws_ok (s) : ∀ (l : List (W × W)) c, (cws o c l).length = l.length ∧ (cws o c l).getLastD c = (l.map (keyE o)).foldl (stpE o) c ∧ (frees s c (cws o c l)).length = l.length ∧
    ∀ z ∈ (frees s c (cws o c l)).zip (l.map fun a => WitE.row a.1 a.2), RE o P Hs e z.1 z.2 = some [] ∧ ∃ a b, z.1 = .free a b s
  | [], _ => ⟨rfl, rfl, rfl, nofun⟩
  | y :: l, _ => have := cws_ok s l _; ⟨congrArg (· + 1) this.1, getLastD_cons.trans this.2.1, congrArg (· + 1) this.2.2.1, forall_mem_cons.2 ⟨⟨if_pos rfl, _, _, rfl⟩, this.2.2.2⟩⟩
theorem tab_fst (y : Ce W) : (y.tab o).map (·.1) = poolE o (y.cw o) := map_fst_zip (by simp [poolE, Ce.cw, (cws_ok (P := .stdFour) (Hs := hGap .stdFour false 0) (e := 0) _ _ _).2.2.1])
theorem find_all {F V} [DecidableEq F] {tab : List (F × V)} : ∀ l : List F, l ⊆ tab.map (·.1) → ∃ a, (l.mapM fun f => ((tab.find? (·.1 == f)).map (·.2)).map (f, ·)) = some a ∧ a.map (·.1) = l
  | [], _ => ⟨[], rfl, rfl⟩
  | f :: l, h => by
    obtain ⟨a, u, v⟩ := find_all l (cons_subset.1 h).2
    obtain ⟨z, m, q⟩ := mem_map.1 (cons_subset.1 h).1
    obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (find?_isSome (p := (·.1 == f)).2 ⟨z, m, beq_iff_eq.2 q⟩)
    exact ⟨(f, y.2) :: a, by simp only [mapM_cons, g, u]; rfl, congrArg _ v⟩
variable (o P e) in
def CeOk (ok : W × W → Bool) (y : Ce W) : Prop := okL o P y.x y.w = true ∧ (y.w.hd = true → y.y.2 = y.w.au) ∧ y.as.length = e ∧ ok (y.y.2, sOf o y.x) = true
theorem tab_ok {ok y} (h : CeOk o P e ok y) : ∀ z ∈ y.tab o, ∃ s, RE o P Hs e z.1 z.2 = some s ∧ s.all ok = true :=
  have l := cws_ok (o := o) (P := P) (Hs := Hs) (e := e) (sOf o y.x) y.as (stpE o (cv0 o (noM o y.x)) y.y)
  forall_mem_cons.2 ⟨⟨_, if_pos ⟨h.1, (length_map _).trans h.2.2.1, l.2.1, h.2.1⟩, rfl⟩, forall_mem_cons.2 ⟨⟨_, if_pos rfl, (Bool.and_true _).trans h.2.2.2⟩, fun z m => ⟨_, (l.2.2.2 z m).1, rfl⟩⟩⟩
theorem runS_cell {ok y} (h : CeOk o P e ok y) (tab r) : runS (RE o P Hs e) (postFE o P e) (postE o P e) ok tab (y.steps o ++ r) =
    runS (RE o P Hs e) (postFE o P e) (postE o P e) ok ((.k (.s y.x), y.wit o) :: (y.tab o).reverse ++ tab) r := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨l1, l2, -, l4⟩ := cws_ok (o := o) (P := P) (Hs := Hs) (e := e) (sOf o y.x) y.as (stpE o (cv0 o (noM o y.x)) y.y)
  have r0 : RE o P Hs e (.l ((y.cw o).2.2.getLastD (y.cw o).2.1)) (y.wit o) = some [] := if_pos ⟨a, (length_map _).trans c, l2, b⟩
  have r1 : RE o P Hs e (.row (cv0 o (noM o y.x)) (y.cw o).2.1 (sOf o y.x)) (.row y.y.1 y.y.2) = some [(y.y.2, sOf o y.x)] := if_pos rfl
  rw [Ce.steps, append_assoc, runS_own (y.tab o) _ (tab_ok ⟨a, b, c, d⟩)]
  obtain ⟨t, u, v⟩ := find_all (tab := (y.tab o).reverse ++ tab) (frees (sOf o y.x) (y.cw o).2.1 (y.cw o).2.2) fun g m => by
    rw [map_append, map_reverse, tab_fst]; exact mem_append_left _ (mem_reverse.2 (.tail _ (.tail _ m)))
  have n : ∀ g : FactE W, (∀ a b, g ≠ .free a b (sOf o y.x)) → ((y.tab o).reverse ++ tab).find? (·.1 == g) =
      ((FactE.row (cv0 o (noM o y.x)) (y.cw o).2.1 (sOf o y.x), WitE.row y.y.1 y.y.2) :: (.l ((y.cw o).2.2.getLastD (y.cw o).2.1), y.wit o) :: tab).find? (·.1 == g) := fun g q => by
    simp only [Ce.tab, poolE, map_cons, zip_cons_cons, reverse_cons, append_assoc]
    exact find?_append.trans (congrArg (Option.or · _) (find?_eq_none.2 fun z m k => let ⟨a, b, i⟩ := (l4 z (mem_reverse.1 m)).2; q a b ((beq_iff_eq.1 k).symm.trans i)))
  have pf : postFE o P e (.inl (y.cw o)) (poolE o (y.cw o)) = some (.k (.s y.x)) := if_pos ⟨l1.trans c, rfl⟩
  have s : (if (y.w.hd && !P.off .sSig) = true then [(y.w.au, sOf o y.x)] else []).all ((y.y.2, sOf o y.x) :: t.flatMap fun y => (RE o P Hs e y.1 y.2).getD []).contains = true := by
    split; rw [b (Bool.and_eq_true_iff.1 ‹_›).1]; simp; rfl
  have m : ((poolE o (y.cw o)).mapM fun f => ((((y.tab o).reverse ++ tab).find? (·.1 == f)).map (·.2)).map (f, ·)) =
      some ((.l ((y.cw o).2.2.getLastD (y.cw o).2.1), y.wit o) :: (.row (cv0 o (noM o y.x)) (y.cw o).2.1 (sOf o y.x), .row y.y.1 y.y.2) :: t) := by
    rw [poolE, mapM_cons, mapM_cons, n (.l _) nofun, n (.row _ _ _) nofun]; erw [u]; simp [Ce.cw]
  show runS _ _ _ _ ((y.tab o).reverse ++ tab) (_ :: r) = _
  rw [runS, m, Option.bind_some, postE, map_cons, v]; erw [pf]
  simp only [Option.map_some, Option.bind_some, flatMap_cons, r0, r1, Option.getD_some, nil_append, cons_append, show RE o P Hs e (.k (.s y.x)) (y.wit o) = some _ from if_pos a, s, beq_self_eq_true, Bool.and_self, if_true]
theorem runS_cells {ok} : ∀ (l : List (Ce W)) (tab), (∀ y ∈ l, CeOk o P e ok y) → ∃ T, runS (RE o P Hs e) (postFE o P e) (postE o P e) ok tab (l.flatMap (·.steps o)) = some (T ++ tab) ∧
    (∀ y ∈ l, .k (.s y.x) :: poolE o (y.cw o) ⊆ T.map (·.1)) ∧ ∀ z ∈ T, ∀ x, z.1 ≠ .k (.v x)
  | [], _, _ => ⟨[], rfl, nofun, nofun⟩
  | y :: l, tab, h => by
    obtain ⟨T, g, u, v⟩ := runS_cells l ((.k (.s y.x), y.wit o) :: (y.tab o).reverse ++ tab) fun y m => h y (.tail _ m)
    refine ⟨T ++ (.k (.s y.x), y.wit o) :: (y.tab o).reverse, (runS_cell (h _ (.head _)) ..).trans (g.trans (by rw [append_assoc])), forall_mem_cons.2 ⟨?_, fun y m => (u y m).trans (map_subset _ (subset_append_left _ _))⟩,
      forall_mem_append.2 ⟨v, forall_mem_cons.2 ⟨nofun, fun z m x q => not_k (tab_fst (o := o) y ▸ mem_map.2 ⟨z, mem_reverse.1 m, q⟩)⟩⟩⟩
    rw [map_append, map_cons, map_reverse, tab_fst]; exact subset_append_of_subset_right _ (cons_subset_cons _ (reverse_perm _).symm.subset)
variable (o P) in
/-- the fresh keys of the first rows off the head -/
def keysE (p : Plan W) : List W := ((p.links o P).filter (!·.2.1.hd)).map fun y => box.au o (coE o p.tmp y.1 2 0)
theorem cells_ok (hP : P.Ok) (h : PlanOk o P p nk all f x1 rg) {ok : W × W → Bool} (sg : ok (p.au, msgE o P p.q) = true) (fk : ∀ k ∈ keysE o P p, ∀ m, ok (k, m) = true) :
    ∀ y ∈ p.chains o P e, CeOk o P e ok y := forall_mem_map.2 fun y m => by
  refine ⟨(links_ok (ok := fun _ => true) hP h rfl (fun _ _ _ => rfl) y m).1, ?_, by simp, ?_⟩
  · obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact fun g => if_pos g
  cases g : y.2.1.hd
  · exact fk _ (mem_map.2 ⟨y, mem_filter.2 ⟨m, by simp [g]⟩, rfl⟩) _
  · obtain ⟨⟨_, i⟩, _, rfl⟩ := mem_map.1 m; cases (beq_iff_eq.1 g : i = 0); exact sg
theorem goesE (hP : P.Ok) (h : PlanOk o P p nk all f x1) {an find hist ws x fee} (g : p.wits o P nk an find hist [] = some ws) (n tab)
    {ok : W × W → Bool} (hR : ∀ (k : Nat) y, ws[k]? = some y → R o P Hs box (.v ((p.body o P Hs x fee ws).vpub o P (an.word o P) k)) (.v [] y.1) = some [])
    (nd : ((p.body o P Hs x fee ws).pairs.flatMap fun g => [g.1, g.2]).Nodup) (sg : ok (p.au, msgE o P p.q) = true)
    (fk : ∀ k ∈ keysE o P p, ∀ m, ok (k, m) = true) : let b := p.body o P Hs x fee ws; let l := p.chains o P e
    ∃ tb, runS (RE o P Hs e) (postFE o P e) (postE o P e) ok tab ((((tabOf o P b (an.word o P) ws).map fun y => .own y.1 y.2).filter notS).map liftE ++ l.flatMap (·.steps o)) = some tb ∧
      (Pack.facts o P [(b, n, an.word o P)]).map .k ++ (l.map (·.cw o)).flatMap (poolE o) ⊆ tb.map (·.1) ∧
      ∀ (j : Nat) y, ws[j]? = some y → .v (b.vpub o P (an.word o P) j) ∈ Pack.facts o P [(b, n, an.word o P)] ∧
        LedgerRules.look (c := coreE o P em Hs e low (arch o P Hs) full ride) tb (.k (.v (b.vpub o P (an.word o P) j))) = some (.k (.v [] y.1)) := by
  intro b l
  have fc := h.facts (Hs := Hs) hP g x fee n (an.word o P)
  let V : List (FactE W × WitE W) := ((tabOf o P b (an.word o P) ws).filter fun y => notS (.own y.1 y.2)).map fun y => (.k y.1, .k y.2)
  have mV : ∀ {z}, z ∈ V ↔ ∃ (j : Nat) (y : _), ws[j]? = some y ∧ z = (.k (.v (b.vpub o P (an.word o P) j)), .k (.v [] y.1)) :=
    ⟨fun m => (by
      obtain ⟨y, my, rfl⟩ := mem_map.1 m
      obtain ⟨j, u, q, rfl | rfl⟩ := (mem_tabOf o P).1 (mem_filter.1 my).1
      · exact ⟨j, u, q, rfl⟩
      · cases (mem_filter.1 my).2),
     fun ⟨j, y, q, e⟩ => mem_map.2 ⟨_, mem_filter.2 ⟨(mem_tabOf o P).2 ⟨j, y, q, .inl rfl⟩, rfl⟩, e.symm⟩⟩
  obtain ⟨T, r, u, v⟩ := runS_cells (Hs := Hs) l (V.reverse ++ tab) (cells_ok hP h sg fk)
  refine ⟨_, Eq.trans ?_ ((runS_own V tab fun z m => ?_).trans r), fun g m => ?_, fun j y m =>
    ⟨(Perm.of_eq fc).symm.subset (mem_map_of_mem ((mem_tabOf o P).2 ⟨j, y, m, .inl rfl⟩)), ?_⟩⟩
  · simp only [V, filter_map, map_map]; rfl
  · obtain ⟨j, y, q, rfl⟩ := mV.1 m; exact ⟨_, hR j y q, rfl⟩
  · rw [map_append]
    rcases mem_append.1 m with m | m
    · obtain ⟨_, m1, rfl⟩ := mem_map.1 m
      obtain ⟨_, m2, rfl⟩ := mem_map.1 ((Perm.of_eq fc).subset m1)
      obtain ⟨j, y, q, rfl | rfl⟩ := (mem_tabOf o P).1 m2
      · exact mem_append_right _ (mem_map.2 ⟨_, mem_append_left _ (mem_reverse.2 (mV.2 ⟨j, y, q, rfl⟩)), rfl⟩)
      · obtain ⟨z, mz, ez⟩ := mem_map.1 ((Perm.of_eq (links_fst h)).symm.subset
          (mem_map_of_mem (mem_range.2 ((h.wits_inv ‹_›).1 ▸ (List.getElem?_eq_some_iff.1 q).1))))
        exact mem_append_left _ (u _ (mem_map_of_mem mz) (ez ▸ .head _))
    · obtain ⟨_, m1, q⟩ := mem_flatMap.1 m
      obtain ⟨z, mz, rfl⟩ := mem_map.1 m1
      exact mem_append_left _ (u z mz (.tail _ q))
  · rw [← append_assoc]
    refine look_of_fun (c := coreE o P em Hs e low (arch o P Hs) full ride) tab (mem_append_right _ (mem_reverse.2 (mV.2 ⟨j, y, m, rfl⟩))) fun z mz => ?_
    obtain ⟨i, y', q, k⟩ := mV.1 (mem_reverse.1 ((mem_append.1 mz).resolve_left fun q => v _ q _ rfl))
    obtain ⟨g1, rfl⟩ := Prod.mk.inj k
    exact congrArg WitE.k (h.own hP g x fee nd m _ ((mem_tabOf o P).2 ⟨i, y', q, .inl (by rw [FactE.k.inj g1])⟩))
def lvE : Lv (extE o P em Hs e low (arch o P Hs) full ride) := let L := lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)
  { pk := (·.1), emb x := .k (.v x), embW := .k, keys := keysE o P, like := Safe.X.likeE (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 a b k := L.mk1 a b k.1, mk0 ch := ⟨(L.mk0 ch).1, fun _ _ h => congrArg (Option.map _) ((L.mk0 ch).2 _ _ h)⟩
    again a h := let ⟨_, a, e⟩ := appE a; e ▸ congrArg (Option.map _) (L.again a h)
    agg h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a; ⟨y, a, e ▸ g ▸ (mergeSort_perm _ _).subset⟩
    inv h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a
      e ▸ g ▸ ⟨y.2, a, fun _ _ m => mem_append_left _ (mem_map.2 ⟨_, mem_filter.2 ⟨m, rfl⟩, rfl⟩)⟩
    wit _ _ _ := Subset.refl _, sign _ _ := rfl
    few p := ⟨fun h => by obtain ⟨c, q⟩ := length_eq_one_iff.1 h; simp [keysE, Plan.links, q], fun _ m => let ⟨_, _, e⟩ := mem_map.1 m; ⟨_, e.symm⟩⟩
    goes := fun hP _ ch _ _ _ _ _ _ _ dp _ _ _ _ _ tab _ h ⟨_, _, g⟩ ⟨_, eb⟩ pv hR nd sg fk ap => by
      subst eb
      obtain ⟨tb, a, b, c⟩ := goesE (em := em) (e := e) (low := low) (full := full) (ride := ride) hP h g (ch.length - dp) tab (fun k y m => (hR k y m).1) nd sg fk
      have q : ∀ y l, ((extE o P em Hs e low (arch o P Hs) full ride).claims ([y], l)).1 = (Pack.facts o P [y]).map .k ++ l.flatMap (poolE o) := fun y l =>
        congrArg (map FactE.k · ++ _) (if_pos (door_one y))
      have mk : ∀ k, (extE o P em Hs e low (arch o P Hs) full ride).mkBlk ch [k] = [k.1] := fun _ => mergeSort_singleton _
      exact ⟨_, _, tb, _, congrArg (Option.map _) (congrArg (Option.map _) pv), rfl,
        Eq.trans (congrArg (fun g => runS (F := FactE W) _ _ _ _ _ ((filter g _).map liftE ++ _)) (funext fun s => by rcases s with ⟨_ | _ | _, _⟩ | _ <;> rfl)) a, q _ _ ▸ b,
        mk _ ▸ congrArg (Option.map _) ((appV' (low := low) (ar := arch o P Hs) (pass_one _)).trans (appK (low := low) ap)),
        fun _ m => q _ _ ▸ mem_append_left _ (map_subset _ (Perm.of_eq (append_nil _)).subset m), fun lk q j y m =>
        congrArg (Option.bind · _) ((q _ (mem_map_of_mem (mem_append_left _ (c j y m).1))).trans (c j y m).2)⟩ }
end LedgerRules.ChainCircuits.Variants
