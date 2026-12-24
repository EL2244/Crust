import DevicePrivacy.LedgerRules.OtherWireForms
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One move under two wire forms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms.BlockCheck
open List
variable {W : Type} [DecidableEq W] {c : Core W} {F : Alt c} {F' : AltR c} {w : World (alt c F)} {X : List W × List (Doc W)} {E : Env W}
theorem w_plan (k : E.knows X.1 = E.knows w.K) (p d tip q tape) : Goal F' E w X (.plan p d tip q tape) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  rw [show payee E (put F' w X) = payee E w from funext fun y => by cases y; rfl; exact congrArg (fun f : W → Bool => if f _ = true then _ else _) k]
  refine OR.same fun outs _ => OR.same fun chg _ => ?_
  dsimp only
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks
  erw [hk, show noteAt (put F' { w with hkeys := hks } X) = noteAt { w with hkeys := hks } from funext put_note, put_len.1]
  generalize hi : mapM (m := Option) _ q.ins = ins
  erw [hi]
  rcases ins with _ | ins
  · exact .some (po (by simp only [put, map_append]; rfl))
  · dsimp only
    generalize hz : c.part _ _ _ _ _ = z
    erw [hz]
    rcases z with _ | ⟨pl, pt, dk'⟩
    · exact .some (po (by simp only [put, map_append]; rfl))
    · refine .some ?_
      rw [show align (c := rj c F') (c.made pl 0).1 outs = align (c := alt c F) (c.made pl 0).1 outs by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      exact po (by simp only [put, map_append]; rfl) rfl (.same trivial) (fold_K ..)
theorem w_press (r to) : Goal F' E w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po
  · dsimp only [Option.map_some]
    rw [show device (rj c F') E x.p (c.sreq x.plan x.p) = device (alt c F) E x.p (c.sreq x.plan x.p) from rfl]
    generalize device (alt c F) E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po
    · exact po (by simp only [put, map_set]; rfl))
theorem w_prove (pv : ∀ a b ch p ss hs f d co z, c.prove a b ch p ss hs f d co = some z → F'.door z.1 = true) (r d tip fee dp help) : Goal F' E w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World (alt c F) × PackRec (alt c F))) = a
  generalize hb : (Option.filter _ ((put F' w _).plan? r) >>= _ : Option (World (rj c F') × PackRec (rj c F'))) = b
  have : OR (fun x y => y = (put F' x.1 X, reK F' x.2) ∧ x.1.K = w.K) a b := by
    subst ha hb
    refine OR.img (put_filter (F' := F') (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run (k := none) (k' := none) rfl]
    refine OR.same fun z q => OR.same fun _ _ => ?_
    erw [if_pos (pv _ _ _ _ _ _ _ _ _ z q)]; exact OR.same fun _ _ => .some ⟨by erw [put_name]; rfl, rfl⟩
  rw [put_len.2.1]
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => obtain ⟨rfl, z⟩ := z; exact po (by simp only [put, map_append]; rfl) rfl (.same trivial) z
theorem w_send (v to) : Goal F' E w X (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put F' w X).packs.length) _ _)
  rw [put_len.2.1]; split; exact .none
  refine .some ?_
  generalize (if sees E to = true then [v] else []) = s
  erw [put_pack (w := { w with sent := s ++ w.sent }) (X := X)]
  generalize World.pack? (c := alt c F) _ v = a
  unfold shown; rcases a with _ | k
  · cases sees E to; exact po rfl rfl .unseen; exact po rfl rfl (.none _)
  · dsimp only [Option.map_some]; erw [put_owed (w := { w with sent := s ++ w.sent }) (X := X)]
    cases sees E to; exact po rfl rfl .unseen; exact po rfl rfl (.send ..)
theorem no_app {c : Core W} {w : World c} {tip b tab held packs hon} (q : ∀ s, c.apply s b = none) : btry E w tip b tab held packs hon = none := by
  unfold btry extend; simp only [q]; cases w.nodes[tip]? <;> simp
theorem no_chk {w : World (rj c F')} {tip b tab held packs hon} (q : F'.chk b = false) : btry E w tip b tab held packs hon = none :=
  no_app fun _ => if_neg (by rw [q]; exact nofun)
theorem w_block {i tip b tab held packs hon} (g : if hon then True else ∃ st, i = .tup 3 [.n tip, F.docBlk b, st])
    (ck : ∀ z, btry E w tip b tab held packs hon = some z → F'.chk b = true) :
    Po false w.K X i (addBlock E w tip b tab held packs hon) (addBlock E (put F' w X) tip b tab held packs hon) := by
  have ex : F'.chk b = true → OR (fun z z' => z' = (reN F' z.1, z.2)) (extend E w tip b tab held) (extend E (put F' w X) tip b tab held) := fun q => OR.img (put_node tip) fun n _ =>
    OR.img (r := id) ((if_pos q).trans Option.map_id'.symm) fun ⟨st, fs, ss⟩ _ => OR.same fun tb _ => OR.guard (by unfold extOk; dsimp only; rw [map_map]; rfl) fun _ => .some (by
      simp only [put_planOf, put_len.2.2, reN, map_append, map_map, all_map]; rfl)
  have fm : ∀ {β} (f : PackRec (rj c F') → β), (packs.filterMap (put F' w X).pack?).map f = (packs.filterMap w.pack?).map (f ∘ reK F') := fun f => by
    rw [show (put F' w X).pack? = _ from funext put_pack, ← map_filterMap, map_map]
  have : OR (fun z z' => z' = (reN F' z.1, z.2)) (btry E w tip b tab held packs hon) (btry E (put F' w X) tip b tab held packs hon) := by
    cases q : F'.chk b
    · rw [no_chk q, Option.eq_none_iff_forall_ne_some.2 fun z e => nomatch q.symm.trans (ck z e)]; exact .none
    unfold btry; simp only [flatMap_def]; rw [fm]
    show OR _ (ite (coinsOk (c := alt c F) ?x _ = true) _ _) (ite (coinsOk (c := alt c F) ?x _ = true) _ _)
    cases coinsOk (c := alt c F) _ _; exact .none; exact ex q
  rw [addBlock_eq, addBlock_eq]
  generalize btry E w _ _ _ _ _ _ = z at this; generalize btry E _ _ _ _ _ _ _ = z' at this
  cases this with
  | none =>
    refine po rfl (by rw [put_node]; cases w.nodes[tip]? <;> rfl) ?_
    cases hon; exact let ⟨_, g⟩ := g; .forgeNo _ _ _ g; exact .no
  | @some z z' r =>
    subst r
    have x : bxs (put F' w X) (reN F' z.1, z.2) = (bxs w z).map (reX F') := by simp only [bxs, put_len.2.2, filter_map]; rfl
    dsimp only [Option.map_some, Option.getD_some]; rw [x]
    generalize bxs w _ = xs
    have ml : bmail E (put F' w X) (xs.map (reX F')) = bmail E w xs := by simp only [bmail, flatMap_map, put_madeBy, put_len.2.2]; rfl
    have s : bw E (put F' w X) (xs.map (reX F')) = put F' (bw E w xs) X := by
      unfold bw bchg
      rw [put_chg, ml, ← put_nameS, ← put_name]
      simp only [flatMap_map, map_flatMap, map_map]; rfl
    rw [s, show (put F' (bw E w xs) X).names = (bw E w xs).names.map (reA F') from rfl]; generalize (bw E w xs).names = ns
    unfold bfin; rw [ml, put_len.2.2, map_map]
    erw [put_owed (w := { w with names := ns }) (X := X), ← map_filterMap, ← map_filterMap, fm]
    refine po (by simp only [put, map_append]; rfl) ?_ ?_
    · rw [zip_map_left, map_map]
      refine congrArg (fun f => Ev.block _ _ _ _ (mergeSort (bpos _ (map f _)) fle) _ _) (funext fun y => ?_)
      show bform E (put F' { w with names := ns } X) _ b (reX F' y.1, y.2) = _
      simp only [bform, put_planOf, put_verOf, show nmS E (put _ _ _) = _ from funext put_nmS, put_nm] <;> rfl
    · cases hon; exact let ⟨_, g⟩ := g; .forge _ _ _ _ _ g; exact .mine _ _ _ _
def Dr (F' : AltR c) (w : World (alt c F)) (op : AggOp) (args : List Nat) : Prop := ∀ ch co (ks : List (PackRec (alt c F))) z, args.mapM w.pack? = some ks → (∀ y ∈ ks, some y ∈ w.packs) → (op = .merge → ks ≠ []) →
  F.agg ch op (ks.map (·.pack)) co = some z → F'.door z.1 = true
theorem w_agg (h : Wd F F'.toAlt E) (ha : AggOk F'.toAlt E w) (a tip op args) (dr : Dr F' w op args) : Goal F' E w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]; erw [show (put F' w X).taint = w.taint from rfl]
  generalize (if args.any w.taint.contains = true then [w.packs.length] else []) = tt
  generalize hx : (List.mapM _ args >>= _ : Option (PackRec (alt c F))) = x
  generalize hy : (List.mapM _ args >>= _ : Option (PackRec (rj c F'))) = y
  have : OR (fun x y => y = reK F' x) x y := by
    subst hx hy
    refine OR.img (put_packs (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) args) fun ks u => ?_
    have m : ∀ y ∈ ks, some y ∈ w.packs := fun y m => let ⟨_, _, e⟩ := mapM_mem u y m; pack?_mem e
    extract_lets p1 j1 p2 j2
    have k : (op = .merge → ks ≠ []) → ∀ an, OR (fun x y => y = reK F' x) (j1 an) (j2 an) := fun ne an => by
      have e1 : p1 = pubA F E w.t n (ks.map (·.pack)) := by simp only [p1, pubA, flatMap_map, map_map]; rfl
      have e2 : p2 = pubA F'.toAlt E w.t (WireForms.reN F'.toAlt n) (ks.map (·.pack)) := by simp only [p2, pubA, flatMap_map, map_map]; rfl
      clear_value p1 p2; subst e1 e2
      simp only [j1, j2, map_map, flatMap_map, all_map, find?_map, Option.map_map, h.agg, ← map_take, ← apply_ite (List.map (reK F'))]
      refine OR.same fun ⟨k, st⟩ z => ?_
      obtain ⟨G, g1, g2, g3⟩ := ha n (mem_of_getElem? e) op ks _ m z
      refine OR.guard (by erw [h.pack, can_on g1 g2]) fun _ => ?_
      erw [put_runG (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) g1 st g3, if_pos (dr _ _ ks _ u m ne z)]
      exact OR.same fun _ _ => .some (by simp only [Function.comp_def, h.inj]; rfl)
    clear_value j1 j2
    cases op
    · exact OR.same fun _ _ => k nofun _
    all_goals (dsimp only; rw [head?_map, Option.map_map]; exact OR.same fun _ q => k (fun _ z => by subst z; cases q) _)
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po (by simp only [put, map_append]; rfl)
structure Jk (F : Alt c) (F' : AltR c) (E : Env W) : Prop where
  un : ∀ b, (F'.chk b = true → F'.un b = b) ∧ (F'.chk b = false → F'.un (F'.junk b) = b ∧ F'.chk (F'.junk b) = false)
  no : ∀ s b, c.apply s (F'.junk b) = none
  can : ∀ K b, can E K (F.docBlk (F'.junk b)) = can E K (F.docBlk b)
  pv : ∀ a b ch p ss hs f d co z, c.prove a b ch p ss hs f d co = some z → F'.door z.1 = true
  sv : ∀ ch q co, c.serve ch q co = ([], none)
def okM (F' : AltR c) (E : Env W) (w : World (alt c F)) : Move (alt c F) → Prop
  | .mine tip vs => ∀ ks ch tab held z, vs.mapM w.pack? = some ks → step E w (.mine tip vs) = some (addBlock E w tip (F.mkBlk ch (ks.map (·.pack))) tab held vs true) →
      btry E w tip (F.mkBlk ch (ks.map (·.pack))) tab held vs true = some z → F'.chk (F.mkBlk ch (ks.map (·.pack))) = true
  | .forge _ b _ => F'.chk b = true ∨ ∃ a, F'.chk a = false ∧ b = F'.junk a
  | .agg _ _ op a => Dr F' w op a | .offer k _ => F'.door k = true | _ => True
theorem w_step (h : Wd F F'.toAlt E) (k : E.knows X.1 = E.knows w.K) (hs : ∀ n ∈ w.nodes, ∀ a b,
    E.knows (n.chain.flatMap (fun b => (F'.docBlk b).words) ++ a ++ b) = E.knows (n.chain.flatMap (fun b => (F.docBlk b).words) ++ a ++ b))
    (ha : AggOk F'.toAlt E w) (j : Jk F F' E) {m} (o : okM F' E w m) : Goal F' E w X m := by
  have cn := can_of k
  have rn := fun held => put_run (F' := F') (w := w) (X := X) (k' := some X.1) (k := some w.K) (held := held) (congrArg some cn)
  have ps := fun {t : Nat} n (e : w.nodes[t]? = some n) a b => put_run (F' := F') (w := w) (X := X) (k' := some _) (k := some _) (held := [])
    (congrArg some (can_of (hs n (mem_of_getElem? e) a b)))
  cases m with
  | plan => exact w_plan k .. | join => exact w_join cn .. | press => exact w_press .. | prove => exact w_prove j.pv .. | send => exact w_send ..
  | agg => exact w_agg h ha _ _ _ _ o
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s =>
    exact OR.guard (by erw [cn]) fun _ => by
      rw [show device (rj c F') E p s = device (alt c F) E p s from rfl]
      generalize device (alt c F) E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some po
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip => exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by rw [put_note]; exact .some po
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.img (put_node tip) fun n e => by
      dsimp only; rw [put_len.2.1]; erw [ps n e, ps n e]
      exact .some (po (by cases q <;> simp only [j.sv, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.bind_none, put, World.save, map_append, map_cons, map_nil] <;> rfl))
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard (by erw [cn]) fun _ => OR.same fun ⟨p, _⟩ _ => OR.img (put_node tip) fun n _ => by
      erw [rn]; exact OR.same fun _ _ => .some po
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun mx => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some (po rfl rfl .no)
      | some ks =>
        dsimp only [Option.map_some]; simp only [map_map, flatMap_map]; erw [h.mk']
        exact .some (w_block trivial fun z => o ks _ _ _ z u (by simp only [step, e, u, mx, guard, ite_true, flatMap_map]; rfl))
  | forge tip b st =>
    rcases o with o | ⟨a, o, rfl⟩
    · rw [Goal, reM, isJ, (j.un b).1 o, o]
      exact OR.guard (by erw [cn, h.blk]) fun _ => by erw [rn]; exact OR.same fun _ _ => .some (w_block ⟨_, rfl⟩ fun _ _ => o)
    · rw [Goal, reM, isJ, ((j.un a).2 o).1, ((j.un a).2 o).2]
      refine OR.guard (by erw [cn, h.blk, j.can]) fun _ => ?_
      erw [rn]; refine OR.same fun _ _ => .some ?_
      rw [addBlock_eq, addBlock_eq, no_chk o, no_app (c := alt c F) (j.no · a)]
      exact ⟨w, _, _, _, rfl, by unfold bno; rw [put_node]; cases w.nodes[tip]? <;> rfl, ⟨_, a, _, o, rfl, rfl, rfl⟩, rfl⟩
  | offer p st =>
    exact OR.guard (by erw [cn, h.pack]; rfl) fun _ => by
      erw [rn]; dsimp only; erw [if_pos o]; exact OR.same fun _ _ => .some (po (by simp only [put, map_append, length_map]; rfl) (by simp only [put_planOf, put_verOf, put_len.2.1]) (.offer ..))
  | deliver a n tip => exact OR.guard (by rw [put_len.2.2]; erw [cn]) fun _ => by erw [put_chg, put_name]; exact .some (po rfl (by rw [put_nm] <;> rfl) (.same trivial) (by obtain ⟨_, e⟩ := chg_names w [sv n]; rw [e]; rfl))
  | credit a i d tip =>
    exact OR.img (put_node tip) fun n e => by
      rw [put_note]
      exact .some ((fun (b : Bool) z s t e d => by cases b <;> exact fun g => po rfl rfl g : ∀ (b : Bool) z s t e d, DE F F'.toAlt .nil e d d →
        Po false w.K X .nil (((if b then { w with credits := z } else w).save a.1 s t).emit e d)
          (((if b then { put F' w X with credits := z } else put F' w X).save a.1 s t).emit e d)) _ _ _ _ _ _ (.same trivial))
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | note i => exact .some (by rw [put_note]; exact po)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po
      | _ => exact .some po
theorem w_adm {tip vs} : (step E (put F' w X) (.mine tip vs)).isSome = (step E w (.mine tip vs)).isSome :=
  OR.isSome (R := fun _ _ => True) (OR.img (put_node tip) fun _ _ => OR.guard .rfl fun _ => by rw [put_packs]; cases vs.mapM w.pack? <;> exact .some trivial)
theorem w_admA {a tip op vs} : (step E (put F' w X) (.agg a tip op vs)).isSome = (step E w (.agg a tip op vs)).isSome :=
  OR.isSome (R := fun _ _ => True) (OR.img (put_node tip) fun _ _ => OR.guard .rfl fun _ => .some trivial)
/-- every pack of a run has passed the door -/
theorem doors (nb : ∀ x, c.R F'.bad x = none) {w : World (rj c F')} {G} (i : Inv E w G) {k} (m : some k ∈ w.packs) : F'.door k.pack = true :=
  Bool.of_not_eq_false fun n => by
    have := (i.pack k m).cov.1; dsimp only at this; rw [n] at this
    obtain ⟨y, u, e⟩ := mem_map.1 (this ▸ .head _ : F'.bad ∈ k.tab.map Prod.fst)
    obtain ⟨_, q, _⟩ := i.good y (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨k, mem_filterMap.2 ⟨_, m, rfl⟩, u⟩)))
    rw [e] at q; exact nomatch (nb _).symm.trans q
theorem door_offer (nb : ∀ x, c.R F'.bad x = none) {w v : World (rj c F')} {G} (i : Inv E w G) {k st} (s : step E w (.offer k st) = some v) : F'.door k = true := by
  have j := (step_ok i s).inv
  obtain ⟨_, _, s⟩ := bind_some s; obtain ⟨_, _, s⟩ := bind_some s; cases s
  exact doors nb j (mem_append_right _ (.head _))
end DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms.BlockCheck
