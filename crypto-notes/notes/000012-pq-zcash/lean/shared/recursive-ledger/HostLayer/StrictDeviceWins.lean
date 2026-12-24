import HostLayer.StrictDeviceMoves
import LedgerRules.GameWinReductions
import LedgerRules.SafeKnow
/-! Win conditions agree. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.StrictDevice
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Swap c} {Gd : World c → Prop}
  {E : Env W} {w : World Y.core} {X : List (Doc W)} {mde : Mode} {n : Node Y.core}
def Rel (Gd : World c → Prop) (v : World Y.core) (v' : World c) : Prop := Ok Gd v ∧ ∃ X, v' = put v X
theorem step_put (S : Y.Law E Gd) (h : Ok Gd w) (m) :
    OR (Rel Gd) (step E w m) (step E (put w X) (reM m)) :=
  (step_sim S h m).imp fun v _ e _ ⟨_, _, r, _⟩ => ⟨step_ok S h e, _, r⟩
theorem run_put (S : Y.Law E Gd) : ∀ (ms : List (Move Y.core)) {w X}, Ok Gd w →
    OR (Rel Gd) (run E w ms) (run E (put w X) (ms.map reM))
  | [], _, _, h => .some ⟨h, _, rfl⟩
  | m :: r, w, X, h => by
    unfold run; rw [map_cons, foldlM_cons, foldlM_cons]
    exact (step_put S h m).bind fun _ _ _ _ ⟨a, _, b⟩ => b ▸ run_put S r a
theorem or_map {α β} {f : α → β} {a b} (h : OR (fun x y => y = f x) a b) : b = a.map f := by cases h with | none => rfl | some r => subst r; rfl
theorem or_of {α β} {f : α → β} {a b} (h : b = Option.map f a) : OR (fun x y => y = f x) a b := by subst h; cases a; exact .none; exact .some rfl
theorem mine_put (S : Y.Law E Gd) (h : Ok Gd w) (t vs) : tryMine E (put w X) t vs = (tryMine E w t vs).map reN := or_map <|
  (step_put S h (.mine t vs)).bind fun v _ _ _ ⟨_, _, b⟩ => by
    subst b; exact OR.guard (by rw [put_len.2.2, put_len.2.2]) fun _ => or_of getLast?_map
theorem fresh_re (n : Node Y.core) : fresh (reN n) = (fresh n).map reX := by simp only [fresh, filter_map]; rfl
theorem after_re (n : Node Y.core) (u) : after (reN n) u = (after n u).map reX := by simp only [after, filter_map]; rfl
theorem or_grd {b : Bool} : OR (fun _ _ => True) (guard (b = true) : Option Unit) (guard (b = true) : Option Unit) := by cases b; exact .none; exact .some trivial
theorem Ok.got (S : Y.Law E Gd) (h : Ok Gd w) (g) : Ok Gd { w with got := w.got ++ g } := h.imp fun _ => S.got g
theorem sweep_put (S : Y.Law E Gd) (h : Ok Gd w) (a m t d only) :
    sweep E (put w X) a m t d only = sweep E w a m t d only := OR.isSome (R := fun _ _ => True) <|
  OR.img (put_node t) fun n e => OR.guard .rfl fun _ => by
    dsimp only
    rw [put_len.1, put_len.2.1]
    refine OR.bind (run_put (X := X) S _ (h.got S _)) fun v _ _ _ ⟨k, Z, b⟩ => ?_
    subst b
    refine OR.img (mine_put S k ..) fun b _ => OR.guard ?_ fun _ => ?_
    · rw [put_plan, put_node, e]
      erw [put_disk (w := w) (X := X) a.1 d]
      simp only [Option.any_map, Option.map_some, Option.any_some, put_run', Function.comp_def]
      rfl
    · rw [fresh_re, any_map]; exact or_grd
theorem held_put : held (put w X) (reN n) = held w n := by simp only [held, after_re, all_map]; rfl
theorem seeds_put : seedsOn (put w X) (reN n) = seedsOn w n := by simp only [seedsOn, put_plansOf, flatMap_map]; rfl
theorem planAt_put (x) : planAt (put w X) (reX x) = (planAt w x).map reP := by
  simp only [planAt, put_planOf]; cases planOf w x.head.txid; rfl; exact put_plan _
theorem due_put (r) : due E (put w X) (reP r) (reN n) = due E w r n := by
  simp only [due, put_node, after_re, seeds_put, show plansOf (put w X) = _ from funext put_plansOf, ← map_flatMap, any_map, all_map, Option.any_map]; rfl
theorem live_re (l : List (Exec Y.core)) : live (l.map reX) = live l := by simp only [live, foldlM_map]; rfl
theorem put_packL : (put w X).packL = w.packL.map (Prod.map reK id) := by
  simp only [World.packL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
theorem clean_put (u) : allClean (put w X) (reN n) u = allClean w n u := by simp only [allClean, put_node, Option.all_map]
theorem by_re (t y) : byStranger E t (reN n) y = byStranger E t n y := by simp only [byStranger, fresh_re, all_map]; rfl
theorem bodies_put (v) : bodies (put w X) v = bodies w v := by simp only [bodies, put_pack, Option.map_map]; rfl
theorem notes_put : allNotes (put w X) = allNotes w := by
  simp only [allNotes, put, filterMap_map, flatMap_map, fresh_re]; rfl
variable (S : Y.Law E Gd) (h : Ok Gd w)
include S h
theorem lost_put (t) : lost E (put w X) t (reN n) = lost E w t n := by
  simp only [lost, held_put, sweep_put S h]
theorem voided_put (t) : voided E (put w X) t (reN n) = (voided E w t n).map reK := by
  simp only [voided, put_packL, filter_map, map_map]
  refine congrArg (map _) (congrArg (filter · _) (funext fun ⟨k, v⟩ => ?_))
  simp only [Function.comp_def, Prod.map, id, mine_put S h, put_node, Option.any_map, Option.isNone_map, fresh_re, after_re, all_map, put_plansOf,
    due_put, put_madeBy]; rfl
theorem apart_put (t u v) : apart E (put w X) t u v = apart E w t u v := by
  simp only [apart, mine_put S h, Option.any_map, Function.comp_def, fresh_re, ← map_append, filterMap_map, planAt_put, ← map_filterMap, map_map, all_map,
    due_put, flatMap_map]
theorem aggOk_put (t u v dp) : aggOk E (put w X) t u v dp = aggOk E w t u v dp := by
  unfold aggOk; dsimp only; rw [put_len.2.1, put_len.2.2]
  have := run_put (X := X) S [.agg 0 t (.lift dp) [u], .agg 0 t (.lift dp) [v], .agg 0 t .merge [w.packs.length, w.packs.length + 1], .agg 0 t .cut [w.packs.length + 2, w.packs.length + 1],
      .mine t [v], .agg 0 w.nodes.length .cut [w.packs.length + 2, w.packs.length + 1]] h
  simp only [map, reM] at this
  generalize run E w _ = a at this; generalize run E (put w X) _ = b at this
  cases this with
  | none => rfl
  | some r =>
    obtain ⟨k, Z, rfl⟩ := r
    simp only [Option.any_some, bodies_put, put_pack, mine_put S k, Option.any_map, Option.isSome_map, Option.isNone_map]; rfl
theorem session_put (a m mode lo hi birth t d) : OR (fun x y => Rel Gd x.1 y.1 ∧ y.2 = x.2)
    (session E w a m mode lo hi birth t d) (session E (put w X) a m mode lo hi birth t d) :=
  OR.img (put_node t) fun n e => by
    dsimp only
    rw [show ((put w X).disks.filter (·.1 == a.1)).length = (w.disks.filter (·.1 == a.1)).length from rfl]
    refine OR.bind (run_put (X := X) S _ (h.got S _)) fun v _ _ _ ⟨k, Z, b⟩ => ?_
    subst b
    exact OR.same fun q _ => OR.guard (by simp only [put_disk]; rfl) fun _ => .some ⟨⟨k, Z, rfl⟩, rfl⟩
theorem synced_put (ms a m u t) : synced E (put w X) ms a m u t (reN n) = synced E w ms a m u t n := by
  simp only [synced, filter_map, any_map, put_node, Option.all_map, sweep_put S h, Function.comp_def]
  refine congrArg (any ms) (funext fun md => congrArg (any _) (funext fun x => congrArg (ite _ _) (congrArg (all _) (funext fun v =>
    congrArg (Option.all · _) (funext fun n' => congrArg (_ || ·) (OR.isSome (R := fun _ _ => True) ?_))))))
  refine (session_put S h ..).bind fun ⟨w1, d⟩ ⟨_, _⟩ _ _ ⟨⟨k, Z, b⟩, e⟩ => ?_
  dsimp only at b e k; subst b e
  have fin : ∀ (x : World Y.core × Nat) (y : World c × Nat), Rel Gd x.1 y.1 ∧ y.2 = x.2 → OR (fun _ _ => True)
      (guard (sweep E x.1 a m t x.2 (some ((diskOf x.1 a.1 x.2).2.flatMap fun y => (c.docFact y.1).words)) = true) : Option Unit)
      (guard (sweep E y.1 a m t y.2 (some ((diskOf y.1 a.1 y.2).2.flatMap fun y => (c.docFact y.1).words)) = true) : Option Unit) := by
    rintro ⟨x, d⟩ ⟨_, _⟩ ⟨⟨k, Z, b⟩, e⟩; dsimp only at b e k ⊢; subst b e
    rw [sweep_put S k, put_disk]; unfold guard; split; exact .some trivial; exact .none
  dsimp only; by_cases q : (tagEpoch Y.core n' == tagEpoch Y.core n) = true
  · erw [ite_eq_left q, ite_eq_left q]; exact fin (_, _) (_, _) ⟨⟨k, Z, rfl⟩, rfl⟩
  · erw [ite_eq_right q, ite_eq_right q]; exact (session_put S k ..).bind fun x y _ _ r => fin x y r
omit S h in
theorem undel_put (a b) : undelegable E (put w X) a b (reN n) = undelegable E w a b n := by simp only [undelegable, put_planL, any_map]; krfl
omit S h in
theorem late_put : late E (put w X) (reN n) = late E w n := by simp only [late, put_planL, any_map, put_run']; krfl
omit S h in
theorem outputs_put (p d) : outputs E (put w X) (reN n) p d = outputs E w n p d := by
  simp only [outputs, put_planL, filter_map, flatMap_map, put_note]; krfl
theorem pm_put (r d t f dp) : ((step E (put w X) (.prove r d t f dp [])).bind fun w' => tryMine E w' t [(put w X).packs.length]) =
    ((step E w (.prove r d t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]).map reN := or_map <|
  (step_put S h (.prove r d t f dp [])).bind fun _ _ _ _ ⟨k, _, b⟩ => by subst b; rw [put_len.2.1]; exact or_of (mine_put S k ..)
theorem stalled_put (rb fs t) : stalled E (put w X) rb fs t (reN n) = stalled E w rb fs t n := by
  simp only [stalled, pm_put S h, put_planL, any_map, Function.comp_def, Prod.map, id, due_put, put_node, Option.any_map, held_put, fresh_re]; krfl
theorem winAt_put (t g) :
    winAt E (put w X) t (reN n) g = winAt E w t n g := by
  have nd : (put w X).nodes = w.nodes.map reN := rfl
  cases g
  case reprove | bump | refork => simp only [winAt, stalled_put S h]
  case faithful =>
    have b : ∀ i : Option Nat, i.bind (put w X).plan? = (i.bind w.plan?).map reP := fun i => by cases i; rfl; exact put_plan _
    simp only [winAt, put_planL, put_packL, any_map, b, Option.any_map]
    refine congrArg (_ && ·) (congr (congrArg _ (Bool.eq_iff_iff.2 ?_)) (by krfl))
    simp only [any_eq_true]
    refine exists_congr fun ⟨r, j⟩ => and_congr_right fun m => ?_
    cases k : r.closed
    · simp [k]
    · dsimp only [Function.comp, Prod.map]; erw [h.shut S (mem_planL.1 m) k, k]; krfl
  case receive =>
    simp only [winAt, any_map, all_map, after_re, filter_map, length_map, Function.comp_def]; krfl
  case graft =>
    have a : ∀ i : Nat, ((put w X).names[i]?).bind (·.note) = (w.names[i]?).bind (·.note) := fun i => by
      simp only [put, getElem?_map]; cases w.names[i]? <;> rfl
    have b : ∀ i : Option Nat, i.bind (put w X).plan? = (i.bind w.plan?).map reP := fun i => by cases i; rfl; exact put_plan _
    simp only [winAt, fresh_re, any_map, Function.comp_def, put_nmS, a, b, put_madeBy, Option.any_map]; rfl
  all_goals
    have b : ∀ i : Option Nat, i.bind (put w X).plan? = (i.bind w.plan?).map reP := fun i => by cases i; rfl; exact put_plan _
    simp only [winAt, flatMap_map, late_put, outputs_put, fresh_re, after_re, live_re, any_map, all_map, map_map, filter_map, length_map, Function.comp_def, held_put, notes_put, nd, put_plansOf, isEmpty_map,
      put_planL, put_packL, b, Option.any_map, Option.all_map, planAt_put, sweep_put S h, lost_put S h, show byStranger E t (reN n) = _ from funext (by_re t), mine_put S h, voided_put S h, clean_put,
      Option.isNone_map, fair_put, apart_put S h, aggOk_put S h, undel_put, synced_put S h, put_pack, getElem?_map, Option.map_map, Prod.map, id]
    try krfl
theorem win_put (g) : win mde E (put w X) g = win mde E w g := by
  simp only [win, fair_put, fair0_put, show (put w X).nodes = w.nodes.map reN from rfl, zipIdx_map, any_map, Function.comp_def, Prod.map, id, winAt_put S h]
omit h
/-- a run with the stricter device is a run with the first one that ends in the same wins; and back, if the hostile requests are kept by sp -/
theorem run_both (ms) : OR (fun v v' => ∀ mde g, win mde E v' g = win mde E v g) (run E (World.start Y.core) ms) (run E (World.start c) (ms.map reM)) :=
  (run_put (X := []) (w := World.start Y.core) S ms ⟨[], S.start⟩).imp fun _ _ _ _ ⟨k, _, e⟩ _ g => e ▸ win_put S k g
end LedgerRules.StrictDevice
#print axioms LedgerRules.StrictDevice.run_both
