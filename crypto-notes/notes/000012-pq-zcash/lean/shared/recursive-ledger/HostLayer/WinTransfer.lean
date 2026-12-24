import HostLayer.ErasedWorld
import HostLayer.FreshProofDisk
import LedgerRules.GameWinReductions
import LedgerRules.SafeKnow
/-! Win conditions on a cached core are those of the erased world. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Cached c} {priv : Bool} {I : (Acct → c.PK) → Y.D → Prop}
  {E : Env W} {w : World Y.core} {X : List (Doc W)} {mde : Mode} {n : Node Y.core}
variable (Y priv I E) in
def Sim : Prop := ∀ w X m, Ok priv I E w → (priv = true → theft m = false) → Goal E w X m ∧ ∀ v, step E w m = some v → Ok priv I E v
def Rel (priv : Bool) (I : (Acct → c.PK) → Y.D → Prop) (E : Env W) (v : World Y.core) (v' : World c) : Prop := Ok priv I E v ∧ ∃ X, v' = put v X
theorem step_put (S : Sim Y priv I E) (h : Ok priv I E w) (m) (t : priv = true → theft m = false := by exact fun _ => rfl) :
    OR (Rel priv I E) (step E w m) (step E (put w X) (reM m)) :=
  (S w X m h t).1.imp fun v _ e _ ⟨_, _, r, _⟩ => ⟨(S w X m h t).2 v e, _, r⟩
theorem run_put (S : Sim Y priv I E) : ∀ (ms : List (Move Y.core)) {w X}, Ok priv I E w → (∀ m ∈ ms, priv = true → theft m = false) →
    OR (Rel priv I E) (run E w ms) (run E (put w X) (ms.map reM))
  | [], _, _, h, _ => .some ⟨h, _, rfl⟩
  | m :: r, w, X, h, t => by
    unfold run; rw [map_cons, foldlM_cons, foldlM_cons]
    exact (step_put S h m (t m (.head _))).bind fun _ _ _ _ ⟨a, _, b⟩ => b ▸ run_put S r a fun x y => t x (.tail _ y)
theorem or_map {α β} {f : α → β} {a b} (h : OR (fun x y => y = f x) a b) : b = a.map f := by cases h with | none => rfl | some r => subst r; rfl
theorem or_of {α β} {f : α → β} {a b} (h : b = Option.map f a) : OR (fun x y => y = f x) a b := by subst h; cases a; exact .none; exact .some rfl
theorem mine_put (S : Sim Y priv I E) (h : Ok priv I E w) (t vs) : tryMine E (put w X) t vs = (tryMine E w t vs).map reN := or_map <|
  (step_put S h (.mine t vs)).bind fun v _ _ _ ⟨_, _, b⟩ => by
    subst b; exact OR.guard (by rw [put_len.2.2, put_len.2.2]) fun _ => or_of getLast?_map
theorem fresh_re (n : Node Y.core) : fresh (reN n) = (fresh n).map reX := by simp only [fresh, filter_map]; rfl
theorem after_re (n : Node Y.core) (u) : after (reN n) u = (after n u).map reX := by simp only [after, filter_map]; rfl
theorem acc_put (L : Y.Law priv I) (h : Ok priv I E w) {t : Nat} (e : w.nodes[t]? = some n) (p d b x) :
    (Y.accept (keys c E p) (diskOf w p d).1 n.chain b x).1 = (c.accept (keys c E p) c.disk0 n.chain b x).1 := L.acceptAny b x (h.load L p d).1 (h.at e).1
theorem any_pr {α β γ δ} {a : Option (α × β × γ)} {b : Option (α × β × δ)} (h : a.map (fun r => (r.1, r.2.1)) = b.map fun r => (r.1, r.2.1))
    (f : β → Bool) : (a.any fun y => f y.2.1) = b.any fun y => f y.2.1 := by
  have := congrArg (Option.any fun y : α × β => f y.2) h; rwa [Option.any_map, Option.any_map] at this
theorem or_grd {b : Bool} : OR (fun _ _ => True) (guard (b = true) : Option Unit) (guard (b = true) : Option Unit) := by cases b; exact .none; exact .some trivial
theorem any_pr' {α β γ δ} {a : Option (α × β × γ)} {b : Option (α × β × δ)} (h : a.map (fun r => (r.1, r.2.1)) = b.map fun r => (r.1, r.2.1))
    {f g} (k : ∀ x y z u, g (x, y, u) = f (x, y, z)) : b.any g = a.any f := by
  rcases a with _ | ⟨_, _, _⟩ <;> rcases b with _ | ⟨_, _, _⟩ <;> cases h; rfl; exact k ..
theorem Ok.got (h : Ok priv I E w) (g) : Ok priv I E { w with got := g } := ⟨h.node, h.disk, h.shut⟩
theorem sweep_put (L : Y.Law priv I) (S : Sim Y priv I E) (h : Ok priv I E w) (a m t d only) :
    sweep E (put w X) a m t d only = sweep E w a m t d only := OR.isSome (R := fun _ _ => True) <|
  OR.img (put_node t) fun n e => OR.guard (by rw [put_disk]; exact (congrArg (· = true) (acc_put L h e ..)).to_iff) fun _ => by
    dsimp only
    rw [put_len.1, put_len.2.1]
    refine OR.bind (run_put (X := X) S _ (h.got _) (by simp [theft])) fun v _ _ _ ⟨k, Z, b⟩ => ?_
    subst b
    refine OR.img (mine_put S k ..) fun b _ => OR.guard ?_ fun _ => ?_
    · rw [put_plan, put_node, e]
      erw [put_disk (w := w) (X := X) a.1 d]
      simp only [Option.any_map, Option.map_some, Option.any_some, put_run', Function.comp_def]
      refine (congrArg (· = true) (congrArg (Option.all · only) (funext fun ws => congrArg (Option.any · _) (funext fun x => ?_)))).to_iff
      exact congrArg (_ && ·) (any_pr (L.prove _ _ _ _ _ _ (h.load L a.1 d).1 (h.at e).1).1 fun s => (runSteps E v _ _ _ s).isSome)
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
variable (L : Y.Law priv I) (S : Sim Y priv I E) (h : Ok priv I E w)
include L S h
theorem lost_put (t) : lost E (put w X) t (reN n) = lost E w t n := by
  simp only [lost, held_put, sweep_put L S h]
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
      .mine t [v], .agg 0 w.nodes.length .cut [w.packs.length + 2, w.packs.length + 1]] h (by simp [theft])
  simp only [map, reM] at this
  generalize run E w _ = a at this; generalize run E (put w X) _ = b at this
  cases this with
  | none => rfl
  | some r =>
    obtain ⟨k, Z, rfl⟩ := r
    simp only [Option.any_some, bodies_put, put_pack, mine_put S k, Option.any_map, Option.isSome_map, Option.isNone_map]; rfl
theorem session_put (a m mode lo hi birth t d) : OR (fun x y => Rel priv I E x.1 y.1 ∧ y.2 = x.2)
    (session E w a m mode lo hi birth t d) (session E (put w X) a m mode lo hi birth t d) :=
  OR.img (put_node t) fun n e => by
    dsimp only
    rw [show ((put w X).disks.filter (·.1 == a.1)).length = (w.disks.filter (·.1 == a.1)).length by simp only [put, filter_map, length_map]; rfl]
    refine OR.bind (run_put (X := X) S _ (h.got _) (by simp [theft])) fun v _ _ _ ⟨k, Z, b⟩ => ?_
    subst b
    exact OR.same fun q _ => OR.guard (by simp only [put_disk]; rfl) fun _ => .some ⟨⟨k, Z, rfl⟩, rfl⟩
theorem synced_put (ms a m u t) : synced E (put w X) ms a m u t (reN n) = synced E w ms a m u t n := by
  simp only [synced, filter_map, any_map, put_node, Option.all_map, sweep_put L S h, Function.comp_def]
  refine congrArg (any ms) (funext fun md => congrArg (any _) (funext fun x => congrArg (ite _ _) (congrArg (all _) (funext fun v =>
    congrArg (Option.all · _) (funext fun n' => congrArg (_ || ·) (OR.isSome (R := fun _ _ => True) ?_))))))
  refine (session_put L S h ..).bind fun ⟨w1, d⟩ ⟨_, _⟩ _ _ ⟨⟨k, Z, b⟩, e⟩ => ?_
  dsimp only at b e k; subst b e
  have fin : ∀ (x : World Y.core × Nat) (y : World c × Nat), Rel priv I E x.1 y.1 ∧ y.2 = x.2 → OR (fun _ _ => True)
      (guard (sweep E x.1 a m t x.2 (some ((diskOf x.1 a.1 x.2).2.flatMap fun y => (c.docFact y.1).words)) = true) : Option Unit)
      (guard (sweep E y.1 a m t y.2 (some ((diskOf y.1 a.1 y.2).2.flatMap fun y => (c.docFact y.1).words)) = true) : Option Unit) := by
    rintro ⟨x, d⟩ ⟨_, _⟩ ⟨⟨k, Z, b⟩, e⟩; dsimp only at b e k ⊢; subst b e
    rw [sweep_put L S k, put_disk]; unfold guard; split; exact .some trivial; exact .none
  dsimp only; by_cases q : (tagEpoch Y.core n' == tagEpoch Y.core n) = true
  · erw [ite_eq_left q, ite_eq_left q]; exact fin (_, _) (_, _) ⟨⟨k, Z, rfl⟩, rfl⟩
  · erw [ite_eq_right q, ite_eq_right q]; exact (session_put L S k ..).bind fun x y _ _ r => fin x y r
theorem undel_put {t : Nat} (e : w.nodes[t]? = some n) (a b) : undelegable E (put w X) a b (reN n) = undelegable E w a b n := by
  simp only [undelegable, put_planL, any_map]
  refine congrArg (any _) (funext fun ⟨r, _⟩ => congrArg (_ && ·) (congrArg (_ || ·) ?_))
  exact any_pr' (L.prove _ _ _ _ _ _ (L.inv0 _) (h.at e).1).1 fun _ _ _ _ => by krfl
theorem late_put {t : Nat} (e : w.nodes[t]? = some n) : late E (put w X) (reN n) = late E w n := by
  simp only [late, put_planL, any_map, put_run']
  refine congrArg (any _) (funext fun ⟨r, _⟩ => congrArg (_ && ·) ?_)
  exact any_pr' (L.prove _ _ _ _ _ _ (L.inv0 _) (h.at e).1).1 fun _ _ _ _ => by krfl
omit S in
/-- plans, packs and asks from disk d are those from the empty disk -/
theorem outputs_eq {t : Nat} (e : w.nodes[t]? = some n) (p d) : outputs E w n p d = outputs E w n p 0 := by
  have v := (h.at e).1; have a := (h.load L p d).1; have b := (h.load L p 0).1
  have k {α β γ} {x y : Option (α × β × Y.D)} (f : α → β → γ) (q : x.map (fun r => (r.1, r.2.1)) = y.map fun r => (r.1, r.2.1)) :
      x.map (fun r => f r.1 r.2.1) = y.map fun r => f r.1 r.2.1 := by
    have := congrArg (Option.map fun r : α × β => f r.1 r.2) q; rwa [Option.map_map, Option.map_map] at this
  have p1 := fun q co => k (fun x y => Doc.cons (c.docPlan x) (c.docPart y)) ((L.part q co a v).1.trans (L.part q co b v).1.symm)
  have p2 := fun pl sg f dp co => k (fun x _ => c.docPack x) ((L.prove pl sg [] f dp co a v).1.trans (L.prove pl sg [] f dp co b v).1.symm)
  have p3 := fun x pol ex co => congrArg (Option.map c.docAsk) ((L.ask x pol ex co a v).1.trans (L.ask x pol ex co b v).1.symm)
  simp only [Option.map_map, Function.comp_def] at p3
  unfold outputs; dsimp only
  refine congr (congrArg _ (congrArg (flatMap · _) (funext fun ⟨r, _⟩ => congr (congrArg _ (congrArg ([·]) (p1 ..))) ?_))) (congrArg (filterMap · _) (funext fun ev => ?_))
  · exact congrArg (flatMap · _) (funext fun f => congrArg (map · _) (funext fun dp => congrArg (ite _ · _) (p2 ..)))
  · cases ev <;> first | rfl | exact congrArg (ite _ · _) (congrArg (Option.map · _) (funext fun m => p3 ..))
/-- games that do not list disks -/
theorem winAt_put {t : Nat} (e : w.nodes[t]? = some n) (g) (hg : g ∉ [Game.stateless, .reprove, .bump, .refork]) :
    winAt E (put w X) t (reN n) g = winAt E w t n g := by
  have nd : (put w X).nodes = w.nodes.map reN := rfl
  cases g
  case stateless | reprove | bump | refork => exact absurd (by decide) hg
  case receive =>
    have ac : ∀ k b x, (Y.accept k Y.d0 n.chain b x).1 = (c.accept k c.disk0 n.chain b x).1 := fun _ _ _ => L.acceptAny _ _ (L.inv0 _) (h.at e).1
    simp only [winAt, any_map, all_map, after_re, filter_map, length_map, Function.comp_def, ac]; krfl
  case graft =>
    have a : ∀ i : Nat, ((put w X).names[i]?).bind (·.note) = (w.names[i]?).bind (·.note) := fun i => by
      simp only [put, getElem?_map]; cases w.names[i]? <;> rfl
    have b : ∀ i : Option Nat, i.bind (put w X).plan? = (i.bind w.plan?).map reP := fun i => by cases i; rfl; exact put_plan _
    simp only [winAt, fresh_re, any_map, Function.comp_def, put_nmS, a, b, put_madeBy, Option.any_map]; rfl
  all_goals
    have b : ∀ i : Option Nat, i.bind (put w X).plan? = (i.bind w.plan?).map reP := fun i => by cases i; rfl; exact put_plan _
    simp only [winAt, late_put L S h e, fresh_re, after_re, live_re, any_map, all_map, map_map, filter_map, length_map, Function.comp_def, held_put, notes_put, nd, put_plansOf, isEmpty_map,
      put_planL, put_packL, b, Option.any_map, Option.all_map, planAt_put, sweep_put L S h, lost_put L S h, show byStranger E t (reN n) = _ from funext (by_re t), mine_put S h, voided_put L S h, clean_put,
      Option.isNone_map, fair_put, apart_put L S h, aggOk_put L S h, undel_put L S h e, synced_put L S h, put_pack, getElem?_map, Option.map_map, Prod.map, id]
    try krfl
theorem pm_put (r d t f dp) : ((step E (put w X) (.prove r d t f dp [])).bind fun w' => tryMine E w' t [(put w X).packs.length]) =
    ((step E w (.prove r d t f dp [])).bind fun w' => tryMine E w' t [w.packs.length]).map reN := or_map <|
  (step_put S h (.prove r d t f dp [])).bind fun _ _ _ _ ⟨k, _, b⟩ => by subst b; rw [put_len.2.1]; exact or_of (mine_put S k ..)
omit S h in
theorem alike {n : Node c} {p a} : Alike E n p a c.disk0 := L.unit a c.disk0 ▸ .rfl'
variable (cv : Cover c) {G} (i : Inv E (put w X) G) {t : Nat} (e : w.nodes[t]? = some n)
include cv i e
theorem stalled_put (rb fs) : stalled E w rb fs t n = true → stalled E (put w X) rb fs t (reN n) = true := by
  have e' : (put w X).nodes[t]? = some (reN n) := by rw [put_node, e]; rfl
  simp only [stalled, put_planL, any_map, Function.comp_def, Prod.map, id, due_put, put_node, Option.any_map, held_put,
    any_eq_true, Bool.and_eq_true]
  rintro ⟨⟨r, j⟩, m, a, ⟨an, dp⟩, m2, ⟨b, b'⟩, f, m3, g, d, _, z⟩
  refine ⟨(r, j), m, a, (an, dp), m2, ⟨b, b'⟩, f, m3, g, 0, by simp [diskIds], ?_⟩
  obtain ⟨na, q, _⟩ := (Option.any_eq_true _ _).1 b
  rw [← prove_disk (d := d) (na := reN na) cv i e' (mem_zipIdx_iff_getElem?.1 m2) (by rw [put_node, q]; rfl) fun _ => alike L, pm_put L S h, Option.any_map]
  simp only [Function.comp_def, fresh_re, any_map]; exact z
theorem winAt_to (g) (hg : g ≠ .stateless) : winAt E w t n g = true → winAt E (put w X) t (reN n) g = true := by
  by_cases q : g ∈ [Game.stateless, .reprove, .bump, .refork]
  · simp only [mem_cons, not_mem_nil, or_false] at q
    rcases q with rfl | rfl | rfl | rfl; exact absurd rfl hg
    all_goals (simp only [winAt]; exact stalled_put L S h cv i e _ _)
  · rw [winAt_put L S h e g q]; exact id
theorem no_stateless {Q} (cl : Clean Q (put w X)) (mem : ∀ K x, x ∈ K → Q x → E.knows K x = true) : winAt E w t n .stateless = false := by
  have e' : (put w X).nodes[t]? = some (reN n) := by rw [put_node, e]; rfl
  rw [Bool.eq_false_iff]
  simp only [winAt, ne_eq, Bool.or_eq_true, any_eq_true, bne_iff_ne, Bool.and_eq_true]
  rintro (((⟨a, _, x, _, d, _, z⟩ | ⟨y, hy, d, m, z⟩) | ⟨a, _, d, _, z⟩) | ⟨_, ⟨p, d, tab⟩, hy, z⟩)
  · exact z ((acc_put L h e ..).trans (L.acceptAny _ _ (L.inv0 _) (h.at e).1).symm)
  · refine z ?_
    rw [← sweep_put (X := X) L S h, ← sweep_put (X := X) L S h]
    exact sweep_disk cv i e' (i.credit y (held_read.1 hy).1).1 (held_credited (w := w) hy)
      (Nat.le_trans (diskIds_le m) (Nat.le_of_eq (by simp only [put, filter_map, length_map]; rfl))) (alike L)
  · exact z (outputs_eq L h e ..)
  · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, can, all_eq_true] at z
    refine z fun x hx => ?_
    rcases (h.disk _ hy).2 x hx with q | ⟨_, ⟨y, a, b, q⟩ | ⟨r, y, a, b, _, q⟩ | ⟨v, k, a, q⟩⟩
    · exact mem _ _ (by simp [q]) (cl.K x q)
    · refine mem _ _ ?_ (cl.inbox y a x q)
      simp only [mem_append, mem_flatMap, mem_filter]; exact .inl (.inl (.inl (.inr ⟨y, ⟨a, beq_iff_eq.2 b⟩, q⟩)))
    · refine mem _ _ ?_ ((cl.plan (r := r) (x := reP y) (by rw [put_plan, a]; rfl)).plan x q)
      simp only [mem_append, mem_flatMap, mem_filter]
      exact .inl (.inl (.inr ⟨(y, r), ⟨mem_filterMap.2 ⟨(some y, r), mem_zipIdx_iff_getElem?.2 (Option.join_eq_some_iff.1 a), rfl⟩, beq_iff_eq.2 b⟩, q⟩))
    · have a' := Option.join_eq_some_iff.1 a
      refine mem _ _ ?_ ((cl.packs (reK k) (mem_map.2 ⟨_, mem_of_getElem? a', rfl⟩)).1 x q)
      simp only [mem_append, mem_flatMap]
      exact .inl (.inr ⟨(k, v), mem_filterMap.2 ⟨(some k, v), mem_zipIdx_iff_getElem?.2 a', rfl⟩, q⟩)
omit e
theorem win_to (g) (hg : g ≠ .stateless) : win mde E w g = true → win mde E (put w X) g = true := by
  simp only [win, fair_put, fair0_put, Bool.and_eq_true, any_eq_true]
  rintro ⟨a, ⟨n, t⟩, m, z⟩
  have e := mem_zipIdx_iff_getElem?.1 m
  exact ⟨a, (reN n, t), mem_zipIdx_iff_getElem?.2 (by rw [put_node, e]; rfl), winAt_to L S h cv i e g hg z⟩
end LedgerRules.HostCore
