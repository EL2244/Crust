import LedgerRules.NodeAsCore
import LedgerRules.LikeAggGame
/-! The liveness laws for profile W: L, row and strip pass the box, cell by cell. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extK extS extW extKw)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {p : Plan W} {nk all f x1 rg}
abbrev Lk (W : Type) := SPub W U × LW W U Bool × W × W
variable (o) in
def vkL (y : Lk W) : W := shift o y.2.2.2 y.2.2.1 y.1
theorem runS_links {ok : W × W → Bool} : ∀ (l : List (Lk W)) (tab), (∀ y ∈ l, okL o P y.1 y.2.1 = true ∧ (y.2.1.hd = true → y.2.2.2 = y.2.1.au) ∧
      ok (y.2.2.2, itemS (val o) y.1) = true) →
    ∃ T, runS (RW o P Hs) (postFW o P) (postW o P) ok tab ((l.map fun y => (y, vkL o y)).flatMap fun ((x, w, t, k), v) =>
      [.own (.l x v) (.l w t), .own (.row x v) (.row k t), .via none [.l x v, .row x v]]) = some (T ++ tab) ∧
      (∀ y ∈ l, [.l y.1 (vkL o y), .row y.1 (vkL o y), .k (.s y.1)] ⊆ T.map (·.1)) ∧ ∀ z ∈ T, ∀ x, z.1 ≠ .k (.v x)
  | [], _, _ => ⟨[], rfl, nofun, nofun⟩
  | (x, w, t, k) :: l, tab, h => by
    obtain ⟨a, b, c⟩ := h _ (.head _)
    obtain ⟨T, e, u, v⟩ := runS_links l ((.k (.s x), .l w t) :: (.row x (shift o k t x), .row k t) :: (.l x (shift o k t x), .l w t) :: tab)
      fun y m => h y (.tail _ m)
    refine ⟨T ++ [_, _, _], Eq.trans ?_ (e.trans (by rw [append_assoc]; rfl)), fun y m => ?_, fun z m => ?_⟩
    · have a : okL o P x w = true := a
      have c : ok (k, itemS (val o) x) = true := c
      have g : (!w.hd || shift o k t x == shift o w.au t x) = true := by
        cases d : w.hd; rfl; rw [show k = w.au from b d]; simp
      have s : (if (w.hd && !P.off .sSig) = true then [(w.au, itemS (val o) x)] else []).all [(k, itemS (val o) x)].contains = true := by
        split; rw [show k = w.au from b (Bool.and_eq_true_iff.1 ‹_›).1]; simp; rfl
      simp only [map_cons, flatMap_cons, cons_append, nil_append, vkL, runS, RW, a, g, c, Bool.and_self, if_true, Option.bind_some, all_nil,
        beq_self_eq_true, all_cons, mapM_cons, mapM_nil, find?_cons, show (FactW.row x (shift o k t x) == FactW.l x (shift o k t x)) = false by simp,
        Option.map_some, bind, pure, postW, postFW, and_self, flatMap_nil, Option.getD_some, append_nil, s]
    · rcases mem_cons.1 m with rfl | m
      · simp [vkL]
      · exact (u y m).trans (map_subset _ (subset_append_left _ _))
    · exact (mem_append.1 m).elim (v z) fun m => by simp at m; rcases m with rfl | rfl | rfl <;> nofun
variable (o) in
/-- the fresh keys of the rows off the head -/
def keysW (p : Plan W) : List W := p.q.cells.tail.map fun c => box.au o (o.H DomainTagNumber.co [p.tmp, c.z])
theorem links_fst (h : PlanOk o P p nk all f x1) : (p.links o P).map (·.1) = (range p.q.cells.length).map (p.q.hd.spub o P) := by
  have : (p.q.cells.zip (p.q.cells.take 1 ++ p.q.cells)).length = p.q.cells.length := by simp
  rw [← this, range_eq_range', ← zipIdx_map_snd, Plan.links, map_map, map_map]
  exact map_congr_left fun _ _ => by simp [h.lo]
theorem links_ok (hP : P.Ok) (h : PlanOk o P p nk all f x1 rg) {ok : W × W → Bool} (sg : ok (p.au, msgW o P p.q) = true)
    (fk : ∀ k ∈ keysW o p, ∀ m, ok (k, m) = true) : ∀ y ∈ p.links o P,
    okL o P y.1 y.2.1 = true ∧ (y.2.1.hd = true → y.2.2.2 = y.2.1.au) ∧ ok (y.2.2.2, itemS (val o) y.1) = true := fun y m => by
  obtain ⟨⟨⟨c, b⟩, i⟩, q, rfl⟩ := mem_map.1 m
  obtain ⟨hc, hb⟩ := getElem?_zip_eq_some.1 (mem_zipIdx_iff_getElem?.1 q)
  have bl : ∀ {k : Nat} {c}, p.q.cells[k]? = some c → c.blinds.length = P.C ∧
      p.q.hd.As.getD k (zero o) = (c.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)).cell (val o) P := fun {k c} e => by
    obtain ⟨_, pv, _, hp⟩ := h.has (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨ex, hb, hl⟩ := (h.cell k c pv e hp).blinds
    have := chunk_le P all k
    exact ⟨by simp [hb, hl]; omega, by rw [getD_eq_getElem?_getD, h.cellA e]; rfl⟩
  have l := (List.getElem?_eq_some_iff.1 hc).1
  have s := h.cells_pos hP
  have hb : p.q.cells[i - 1]? = some b := by
    cases i with
    | zero => rwa [getElem?_append_left (by simp; omega), getElem?_take, if_pos (by omega)] at hb
    | succ i => rwa [getElem?_append_right (by simp; omega), length_take, Nat.min_eq_left (by omega)] at hb
  simp only at hc l
  have lt : ∀ {a b : Nat}, a < b → b < 2 ^ 16 → (UInt64.ofNat a : U) < .ofNat b := fun _ _ => UInt64.lt_iff_toNat_lt.2 (by simp; omega)
  refine ⟨?_, fun e => if_pos (by simpa using e), ?_⟩
  · simp only [okL, (bl hc).1, (bl hb).1, beq_self_eq_true, Bool.true_and, Par.ok, Lcore, all_cons, all_nil, Bool.and_true, hP.on,
      Bool.false_or, Bool.and_eq_true, Hd.spub, Hd.prev, show p.q.lo + i = i by rw [h.lo, Nat.zero_add], (bl hc).2]
    refine ⟨beq_iff_eq.2 rfl, decide_eq_true (lt (h.hi ▸ l) (h.hi ▸ s.2)), ?_⟩
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ⟨decide_eq_true (lt (by rw [h.lo]; omega) (by omega)), beq_iff_eq.2 (bl hb).2⟩
  · cases i with
    | zero => exact sg
    | succ i => exact fk _ (mem_map_of_mem (mem_of_getElem? (getElem?_tail.trans hc))) _
def notS : Stp W → Bool := fun | .own (.s _) _ => false | _ => true
/-- the steps of a version in profile W run, cover its claims and keep the V witnesses -/
theorem goesW (hP : P.Ok) (h : PlanOk o P p nk all f x1) {an find hist ws x fee} (e : p.wits o P nk an find hist [] = some ws) (n tab)
    {ok : W × W → Bool} (hR : ∀ (k : Nat) y, ws[k]? = some y → R o P Hs box (.v ((p.body o P Hs x fee ws).vpub o P (an.word o P) k)) (.v [] y.1) = some [])
    (nd : ((p.body o P Hs x fee ws).pairs.flatMap fun g => [g.1, g.2]).Nodup) (sg : ok (p.au, msgW o P p.q) = true)
    (fk : ∀ k ∈ keysW o p, ∀ m, ok (k, m) = true) : let b := p.body o P Hs x fee ws; let l := (p.links o P).map fun y => (y, vkL o y)
    ∃ tb, runS (RW o P Hs) (postFW o P) (postW o P) ok tab ((((tabOf o P b (an.word o P) ws).map fun y => .own y.1 y.2).filter notS).map stepW ++
      l.flatMap fun ((x, w, t, k), v) => [.own (.l x v) (.l w t), .own (.row x v) (.row k t), .via none [.l x v, .row x v]]) = some tb ∧
      (Pack.facts o P [(b, n, an.word o P)]).map .k ++ (l.map fun y => (y.1.1, y.2)).flatMap (fun y => [.l y.1 y.2, .row y.1 y.2]) ⊆ tb.map (·.1) ∧
      ∀ (j : Nat) y, ws[j]? = some y → .v (b.vpub o P (an.word o P) j) ∈ Pack.facts o P [(b, n, an.word o P)] ∧
        LedgerRules.look (c := coreW o P Hs low (arch o P Hs) false) tb (.k (.v (b.vpub o P (an.word o P) j))) = some (.k (.v [] y.1)) := by
  intro b l
  have fc := h.facts (Hs := Hs) hP e x fee n (an.word o P)
  let V : List (FactW W × WitW W) := ((tabOf o P b (an.word o P) ws).filter fun y => notS (.own y.1 y.2)).map fun y => (.k y.1, .k y.2)
  have mV : ∀ {z}, z ∈ V ↔ ∃ (j : Nat) (y : _), ws[j]? = some y ∧ z = (.k (.v (b.vpub o P (an.word o P) j)), .k (.v [] y.1)) :=
    ⟨fun m => (by
      obtain ⟨y, my, rfl⟩ := mem_map.1 m
      obtain ⟨j, u, q, rfl | rfl⟩ := (mem_tabOf o P).1 (mem_filter.1 my).1
      · exact ⟨j, u, q, rfl⟩
      · cases (mem_filter.1 my).2),
     fun ⟨j, y, q, e⟩ => mem_map.2 ⟨_, mem_filter.2 ⟨(mem_tabOf o P).2 ⟨j, y, q, .inl rfl⟩, rfl⟩, e.symm⟩⟩
  obtain ⟨T, r, u, v⟩ := runS_links (Hs := Hs) (p.links o P) (V.reverse ++ tab) (links_ok hP h sg fk)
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
          (mem_map_of_mem (mem_range.2 ((h.wits_inv e).1 ▸ (List.getElem?_eq_some_iff.1 q).1))))
        exact mem_append_left _ (u z mz (ez ▸ .tail _ (.tail _ (.head _))))
    · obtain ⟨_, m1, q⟩ := mem_flatMap.1 m
      obtain ⟨_, m2, rfl⟩ := mem_map.1 m1
      obtain ⟨z, mz, rfl⟩ := mem_map.1 m2
      exact mem_append_left _ (u z mz ((sublist_append_left _ _).subset q))
  · rw [← append_assoc]
    refine look_of_fun (c := coreW o P Hs low (arch o P Hs) false) tab (mem_append_right _ (mem_reverse.2 (mV.2 ⟨j, y, m, rfl⟩))) fun z mz => ?_
    obtain ⟨i, y', q, g⟩ := mV.1 (mem_reverse.1 ((mem_append.1 mz).resolve_left fun q => v _ q _ rfl))
    obtain ⟨g1, rfl⟩ := Prod.mk.inj g
    exact congrArg WitW.k (h.own hP e x fee nd m _ ((mem_tabOf o P).2 ⟨i, y', q, .inl (by rw [FactW.k.inj g1])⟩))
theorem fewW (p : Plan W) : (p.q.cells.length = 1 → keysW o p = []) ∧ ∀ k ∈ keysW o p, ∃ xs, k = box.au o (o.H DomainTagNumber.co xs) :=
  ⟨fun h => map_eq_nil_iff.2 (eq_nil_of_length_eq_zero (by simp [h])), fun _ m => let ⟨_, _, e⟩ := mem_map.1 m; ⟨_, e.symm⟩⟩
theorem appN {s b s'} (q : Blk.pass o P true b = true) (h : apply o P Hs s b = .ok s') :
    (coreV o P true Hs low (arch o P Hs)).apply s b = some (s', List.flatMap (Pack.facts o P) b, []) := (if_pos q).trans (appK (low := low) h)
theorem mkW {full ride ch} (k) : (extW o P Hs low (arch o P Hs) full ride).mkBlk ch [k] = [k.1] := mergeSort_singleton _
theorem mkKw {full ch} (k) : (extKw o P Hs low (arch o P Hs) full).mkBlk ch [k] = ([k.1], k.2.map (·.2) ++ []) :=
  Prod.ext (congrArg (List.map _) (mergeSort_singleton _)) (congrArg (List.flatMap _) (mergeSort_singleton _))
theorem mkKw0 {full ch} : (extKw o P Hs low (arch o P Hs) full).mkBlk ch [] = ([], []) :=
  Prod.ext (congrArg (List.map _) mergeSort_nil) (congrArg (List.flatMap _) mergeSort_nil)
theorem clW {full ride} (y l) : ((extW o P Hs low (arch o P Hs) full ride).claims ([y], l)).1 =
    (Pack.facts o P [y]).map .k ++ l.flatMap fun y => [.l y.1 y.2, .row y.1 y.2] := congrArg (List.map FactW.k · ++ _) (if_pos (door_one y))
def lvW (full ride) : Lv (extW o P Hs low (arch o P Hs) full ride) where
  pk := (·.1)
  emb x := .k (.v x)
  embW := .k
  keys := keysW o
  like := Safe.X.likeW (Safe.X.arch_faithful o P Hs) full ride
  ar := rfl
  txs _ := rfl
  mk1 _ _ _ := ⟨mergeSort_singleton _, rfl⟩
  mk0 _ := ⟨mergeSort_nil, fun _ _ h => (congrArg _ mergeSort_nil).trans (congrArg (Option.map _) (appN (low := low) pass_nil h))⟩
  again a h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 a; e ▸ congrArg (Option.map _) ((lvV (low := low)).again a h)
  agg h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a
    ⟨y, a, e ▸ g ▸ (mergeSort_perm _ _).subset⟩
  inv h := let ⟨_, a, e⟩ := Option.map_eq_some_iff.1 h; let ⟨y, a, g⟩ := Option.map_eq_some_iff.1 a
    e ▸ g ▸ ⟨y.2, a, fun _ _ m => mem_append_left _ (mem_map.2 ⟨_, mem_filter.2 ⟨m, rfl⟩, rfl⟩)⟩
  wit _ _ _ := Subset.refl _
  sign _ _ := rfl
  few := fewW
  goes := fun hP _ ch _ _ _ _ _ _ _ dp _ _ _ _ _ tab _ h ⟨_, _, e⟩ ⟨_, eb⟩ pv hR nd sg fk ap => by
    subst eb
    obtain ⟨tb, a, b, c⟩ := goesW (low := low) hP h e (ch.length - dp) tab (fun k y m => (hR k y m).1) nd sg fk
    exact ⟨_, _, tb, _, congrArg (Option.map _) (congrArg (Option.map _) pv), rfl,
      Eq.trans (congrArg (fun g => runS (F := FactW W) _ _ _ _ _ ((filter g _).map stepW ++ _)) (funext fun s => by rcases s with ⟨_ | _ | _, _⟩ | _ <;> rfl)) a, (Perm.of_eq (clW _ _)).subset.trans b,
      (congrArg _ (mkW _)).trans (congrArg (Option.map _) (appN (low := low) (pass_one _) ap)),
      fun _ m => (Perm.of_eq (clW _ _)).symm.subset <| mem_append_left _ (map_subset _ (Perm.of_eq (append_nil _)).subset m), fun lk q j y m =>
      congrArg (Option.bind · _) ((q _ (mem_map_of_mem (f := FactW.k) (mem_append_left [] (c j y m).1))).trans (c j y m).2)⟩
theorem keyed_some (v : Nat → VPub W U Bool) (s : Nat → SPub W U) : ∀ (is : List Nat) (l : List (SPub W U × W)), l.map (·.1) = is.map s →
    ∃ fs, keyed ((is.flatMap fun j => [Fact.v (v j), .s (s j)]).map .k) (l.map (·.2)) = some fs ∧
      fs ⊆ (is.flatMap fun j => [Fact.v (v j), .s (s j)]).map .k ++ l.flatMap fun y => [.l y.1 y.2, .row y.1 y.2]
  | [], [], _ => ⟨[], rfl, nofun⟩
  | j :: is, y :: l, e => by
    obtain ⟨fs, a, b⟩ := keyed_some v s is l (cons.inj e).2
    refine ⟨.k (.v (v j)) :: .l (s j) y.2 :: .row (s j) y.2 :: fs, by simp only [flatMap_cons, cons_append, nil_append, map_cons, keyed, a]; rfl, ?_⟩
    rw [← show y.1 = s j from (cons.inj e).1]
    simp only [cons_subset, flatMap_cons, map_append, mem_append, map_cons, mem_cons, true_or, or_true, true_and]
    exact fun g m => (mem_append.1 (b m)).elim (fun q => mem_append_left _ (mem_append_right _ q)) fun q => mem_append_right _ (mem_append_right _ q)
/-- blocks keep one word a cell -/
def lvKw (full) : Lv (extKw o P Hs low (arch o P Hs) full) :=
  { pk := (·.1), emb x := .k (.v x), embW := .k, keys := keysW o, like := Safe.X.likeKw (Safe.X.arch_faithful o P Hs) full, ar := rfl
    txs _ := rfl, mk1 l _ k := ⟨congrArg Prod.fst (mkKw (ch := l) k), rfl⟩, wit _ _ _ := Subset.refl _, sign _ _ := rfl, few := fewW
    mk0 l := ⟨congrArg Prod.fst (mkKw0 (ch := l)), fun _ _ h => (congrArg _ mkKw0).trans (congrArg (Option.bind · _) (congrArg (Option.map _) (appN (low := low) pass_nil h)))⟩
    again a h := by
      obtain ⟨r, a', e⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (congrArg (Option.bind · _) ((lvW (low := low) full true).again a' h)).trans (congrArg (Option.map _) g)
    agg h := (lvW (low := low) full true).agg h
    inv := fun {_ _ ch _ _ _ _ _ _ _} h => length_map (as := ch) (·.1) ▸ (lvW (low := low) full true).inv (hs := []) h
    goes := fun hP _ ch p _ _ _ an ws fee dp _ _ _ ss co tab ok h e ⟨x, eb⟩ pv hR nd sg fk ap => by
      subst eb
      rw [← length_map (as := ch) (·.1)] at pv ap ⊢
      obtain ⟨k, st, tb, _, a, b, c, d, _⟩ := (lvW (low := low) full true).goes hP ss co tab ok h e ⟨x, rfl⟩ pv hR nd sg fk ap
      obtain ⟨_, _, e⟩ := e
      obtain ⟨_, c', _, u⟩ := goesW (low := low) hP h e ((ch.map (·.1)).length - dp) tab (fun k y m => (hR k y m).1) nd sg fk
      cases a.symm.trans (congrArg (Option.map _) (congrArg (Option.map _) pv))
      cases c.symm.trans (Eq.trans (congrArg (fun g => runS (F := FactW W) _ _ _ _ _ ((filter g _).map stepW ++ _))
        (funext fun s => by rcases s with ⟨_ | _ | _, _⟩ | _ <;> rfl)) c')
      have fc : Pack.facts o P [(p.body o P Hs x fee ws, (ch.map (·.1)).length - dp, an.word o P)] = (range p.q.cells.length).flatMap fun j =>
          [.v ((p.body o P Hs x fee ws).vpub o P (an.word o P) j), .s (p.q.hd.spub o P j)] := by
        simp only [Pack.facts, Body.facts, hP.on, flatMap_cons, flatMap_nil, append_nil, ← h.lenAs]; rfl
      obtain ⟨fs, k1, k2⟩ := keyed_some ((p.body o P Hs x fee ws).vpub o P (an.word o P)) _ _ (((p.links o P).map fun y => (y, vkL o y)).map fun y => (y.1.1, y.2))
        ((by simp only [map_map]; rfl : _ = (p.links o P).map (·.1)).trans (links_fst h))
      rw [← fc] at k1 k2
      refine ⟨_, _, _, fs, a, b, c, d, (congrArg _ (mkKw _)).trans <| (congrArg (Option.bind · _) (congrArg (Option.map _) (appN (low := low) (pass_one _) ap))).trans
        (congrArg (Option.map _) (Eq.trans (congr (congrArg _ (congrArg _ (append_nil _))) (append_nil _)) k1)), k2.trans (Perm.of_eq (clW (low := low) (full := full) (ride := true) _ _)).symm.subset, fun lk q j y m => ?_⟩
      exact congrArg (Option.bind · _) ((q _ (((Safe.X.keyed_ok k1).2 _ (u j y m).1).resolve_left nofun).2).trans (u j y m).2) }
variable {two : Bool} (hP : P.Ok) (nv : P.vt.on = false) (hl : two = true → P.lag = 0) (hN : 0 < P.maxN) (hw : P.win.toNat < 2 ^ 63) (R : Nat)
include hP nv hl hN hw
theorem meets_W (full mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo (designW P two R full) mde g ∧ LedgerRules.Solo (designWf P two R full 1) mde g := fun g m =>
  ⟨meets_like hP nv hl hN hw (Safe.X.kindW P two R full) (fun _ => lvW full false) mde g m,
   meets_like hP nv hl hN hw (Safe.X.kindW P two R full true) (fun _ => lvW full true) mde g m⟩
theorem meets_Kw (full mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo (designWf P two R full 2) mde g :=
  meets_like hP nv hl hN hw (Safe.X.kindKw P two R full) (fun _ => lvKw full) mde
theorem meets_WP (full cap mde) [Flo P (hGap P two R)] : ∀ g ∈ eleven, LedgerRules.Solo (fun W _ o => ChainCircuits.prof o (designW P two R full W o) cap) mde g :=
  meets_like hP nv hl hN hw ((Safe.X.kindW P two R full).prof cap) (fun _ => (lvW full false).prof cap) mde
end LedgerRules.ChainCircuits.Variants
#print axioms LedgerRules.ChainCircuits.Variants.meets_W
