import DevicePrivacy.LedgerRules.WireFormWorlds
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One move under two wire forms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms
open List
variable {W : Type} [DecidableEq W] {c : Core W} {F F' : Alt c} {w : World (alt c F)} {X : List W × List (Doc W)} {E : Env W}
theorem can_of {a b} (k : E.knows a = E.knows b) : can E a = can E b := by funext d; unfold can; rw [k]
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
      rw [show align (c := alt c F') (c.made pl 0).1 outs = align (c := alt c F) (c.made pl 0).1 outs by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      exact po (by simp only [put, map_append]; rfl) rfl (.same trivial) (fold_K ..)
theorem w_press (r to) : Goal F' E w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po
  · dsimp only [Option.map_some]
    rw [show device (alt c F') E x.p (c.sreq x.plan x.p) = device (alt c F) E x.p (c.sreq x.plan x.p) from rfl]
    generalize device (alt c F) E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po
    · exact po (by simp only [put, map_set]; rfl))
theorem w_prove (r d tip fee dp help) : Goal F' E w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World (alt c F) × PackRec (alt c F))) = a
  generalize hb : (Option.filter _ ((put F' w _).plan? r) >>= _ : Option (World (alt c F') × PackRec (alt c F'))) = b
  have : OR (fun x y => y = (put F' x.1 X, reK F' x.2) ∧ x.1.K = w.K) a b := by
    subst ha hb
    refine OR.img (put_filter (F' := F') (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run (k := none) (k' := none) rfl]
    exact OR.same fun _ _ => OR.same fun _ _ => OR.same fun _ _ => .some ⟨by erw [put_name]; rfl, rfl⟩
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
theorem w_block {i tip b tab held packs hon} (g : if hon then True else ∃ st, i = .tup 3 [.n tip, F.docBlk b, st]) :
    Po w.K X i (addBlock E w tip b tab held packs hon) (addBlock E (put F' w X) tip b tab held packs hon) := by
  have ex : OR (fun z z' => z' = (reN F' z.1, z.2)) (extend E w tip b tab held) (extend E (put F' w X) tip b tab held) := OR.img (put_node tip) fun n _ =>
    OR.same fun ⟨st, fs, ss⟩ _ => OR.same fun tb _ => OR.guard (by unfold extOk; dsimp only; rw [map_map]; rfl) fun _ => .some (by
      simp only [put_planOf, put_len.2.2, reN, map_append, map_map, all_map]; rfl)
  have fm : ∀ {β} (f : PackRec (alt c F') → β), (packs.filterMap (put F' w X).pack?).map f = (packs.filterMap w.pack?).map (f ∘ reK F') := fun f => by
    rw [show (put F' w X).pack? = _ from funext put_pack, ← map_filterMap, map_map]
  have : OR (fun z z' => z' = (reN F' z.1, z.2)) (btry E w tip b tab held packs hon) (btry E (put F' w X) tip b tab held packs hon) := by
    unfold btry; simp only [flatMap_def]; rw [fm]
    show OR _ (ite (coinsOk (c := alt c F) ?x _ = true) _ _) (ite (coinsOk (c := alt c F) ?x _ = true) _ _)
    cases coinsOk (c := alt c F) _ _; exact .none; exact ex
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
/-- what the two wire forms owe -/
structure Wd (F F' : Alt c) (E : Env W) : Prop where
  pack : ∀ K k, can E K (F'.docPack k) = can E K (F.docPack k)
  blk : ∀ K b, can E K (F'.docBlk b) = can E K (F.docBlk b)
  mk' : ∀ ch ks, F'.mkBlk ch ks = F.mkBlk ch ks
  agg : F'.agg = F.agg
  inj : ∀ a b, (F'.docPack a == F'.docPack b) = (F.docPack a == F.docPack b)
/-- the words that a stranger holds -/
def pubA (F : Alt c) (E : Env W) (t : Nat) (n : Node (alt c F)) (ks : List c.Pack) : List W :=
  pruned (alt c F) n ++ ks.flatMap (fun k => (F.docPack k).words) ++ (List.range (16 + (ks.map fun k => (F.docPack k).size).sum)).map (E.coin t)
def AggOk (F' : Alt c) (E : Env W) (w : World (alt c F)) : Prop := ∀ n ∈ w.nodes, ∀ op (ks : List (PackRec (alt c F))) z, (∀ y ∈ ks, some y ∈ w.packs) →
  F.agg n.chain op (ks.map (·.pack)) (E.coin w.t) = some z → ∃ G : W → Prop,
    (∀ x, G x → E.knows (pubA F' E w.t (reN F' n) (ks.map (·.pack))) x = E.knows (pubA F E w.t n (ks.map (·.pack))) x) ∧ (F.docPack z.1).Cl G ∧ ∀ s ∈ z.2, StG G s
theorem w_agg (h : Wd F F' E) (ha : AggOk F' E w) (a tip op args) : Goal F' E w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]; erw [show (put F' w X).taint = w.taint from rfl]
  generalize (if args.any w.taint.contains = true then [w.packs.length] else []) = tt
  generalize hx : (List.mapM _ args >>= _ : Option (PackRec (alt c F))) = x
  generalize hy : (List.mapM _ args >>= _ : Option (PackRec (alt c F'))) = y
  have : OR (fun x y => y = reK F' x) x y := by
    subst hx hy
    refine OR.img (put_packs (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) args) fun ks u => ?_
    have m : ∀ y ∈ ks, some y ∈ w.packs := fun y m => let ⟨_, _, e⟩ := mapM_mem u y m; pack?_mem e
    extract_lets p1 j1 p2 j2
    have k : ∀ an, OR (fun x y => y = reK F' x) (j1 an) (j2 an) := fun an => by
      have e1 : p1 = pubA F E w.t n (ks.map (·.pack)) := by simp only [p1, pubA, flatMap_map, map_map]; rfl
      have e2 : p2 = pubA F' E w.t (reN F' n) (ks.map (·.pack)) := by simp only [p2, pubA, flatMap_map, map_map]; rfl
      clear_value p1 p2; subst e1 e2
      simp only [j1, j2, map_map, flatMap_map, all_map, find?_map, Option.map_map, h.agg, ← map_take, ← apply_ite (List.map (reK F'))]
      refine OR.same fun ⟨k, st⟩ z => ?_
      obtain ⟨G, g1, g2, g3⟩ := ha n (mem_of_getElem? e) op ks _ m z
      refine OR.guard (by erw [h.pack, can_on g1 g2]) fun _ => ?_
      erw [put_runG (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) g1 st g3]
      exact OR.same fun _ _ => .some (by simp only [Function.comp_def, h.inj]; rfl)
    clear_value j1 j2
    cases op
    · exact OR.same fun _ _ => k _
    all_goals (dsimp only; rw [head?_map, Option.map_map]; exact OR.same fun _ _ => k _)
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po (by simp only [put, map_append]; rfl)
theorem w_step (h : Wd F F' E) (k : E.knows X.1 = E.knows w.K) (hs : ∀ n ∈ w.nodes, ∀ a b,
    E.knows (n.chain.flatMap (fun b => (F'.docBlk b).words) ++ a ++ b) = E.knows (n.chain.flatMap (fun b => (F.docBlk b).words) ++ a ++ b))
    (ha : AggOk F' E w) (m) : Goal F' E w X m := by
  have cn := can_of k
  have rn := fun held => put_run (F' := F') (w := w) (X := X) (k' := some X.1) (k := some w.K) (held := held) (congrArg some cn)
  have ps := fun {t : Nat} n (e : w.nodes[t]? = some n) a b => put_run (F' := F') (w := w) (X := X) (k' := some _) (k := some _) (held := [])
    (congrArg some (can_of (hs n (mem_of_getElem? e) a b)))
  cases m with
  | plan => exact w_plan k .. | join => exact w_join cn .. | press => exact w_press .. | prove => exact w_prove .. | send => exact w_send ..
  | agg => exact w_agg h ha ..
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s =>
    exact OR.guard (by erw [cn]) fun _ => by
      rw [show device (alt c F') E p s = device (alt c F) E p s from rfl]
      generalize device (alt c F) E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some po
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip => exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by rw [put_note]; exact .some po
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.img (put_node tip) fun n e => by
      dsimp only; rw [put_len.2.1]; erw [ps n e, ps n e]
      exact .some (po (by simp only [put, World.save, map_append, map_cons, map_nil, Option.map_bind, Option.map_map, Function.comp_def]; rfl))
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard (by erw [cn]) fun _ => OR.same fun ⟨p, _⟩ _ => OR.img (put_node tip) fun n _ => by
      erw [rn]; exact OR.same fun _ _ => .some po
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some (po rfl rfl .no)
      | some ks =>
        dsimp only [Option.map_some]; simp only [map_map, flatMap_map]; erw [h.mk']
        exact .some (w_block trivial)
  | forge tip b st => exact OR.guard (by erw [cn, h.blk]) fun _ => by erw [rn]; exact OR.same fun _ _ => .some (w_block ⟨_, rfl⟩)
  | offer p st =>
    exact OR.guard (by erw [cn, h.pack]; rfl) fun _ => by
      erw [rn]; exact OR.same fun _ _ => .some (po (by simp only [put, map_append, length_map]; rfl) (by simp only [put_planOf, put_verOf, put_len.2.1]) (.offer ..))
  | deliver a n tip => exact OR.guard (by rw [put_len.2.2]; erw [cn]) fun _ => by erw [put_chg, put_name]; exact .some (po rfl (by rw [put_nm] <;> rfl) (.same trivial) (by obtain ⟨_, e⟩ := chg_names w [sv n]; rw [e]; rfl))
  | credit a i d tip =>
    exact OR.img (put_node tip) fun n e => by
      rw [put_note]
      exact .some ((fun (b : Bool) z s t e d => by cases b <;> exact fun g => po rfl rfl g : ∀ (b : Bool) z s t e d, DE F F' .nil e d d →
        Po w.K X .nil (((if b then { w with credits := z } else w).save a.1 s t).emit e d)
          (((if b then { put F' w X with credits := z } else put F' w X).save a.1 s t).emit e d)) _ _ _ _ _ _ (.same trivial))
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | note i => exact .some (by rw [put_note]; exact po)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po
      | _ => exact .some po
end DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms
