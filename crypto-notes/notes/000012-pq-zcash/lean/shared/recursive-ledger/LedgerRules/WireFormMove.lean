import LedgerRules.NoPackWorlds
/-! One move under two wire forms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.WireForms.DroppedParts
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {c : Core W} {F F' : Alt c} {w : World (pf o c F)} {X : List W × List (Doc W)} {E : Env W}
theorem mapM_cg {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl | a :: l, h => by rw [mapM_cons, mapM_cons, h a (.head _), mapM_cg fun x m => h x (.tail _ m)]
theorem w_plan (p d tip q tape) (k : ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → E.knows X.1 x = E.knows w.K x) : Goal F' E w X (.plan p d tip q tape) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  have py : ∀ y ∈ q.chg :: q.outs.map (·.1), payee E (put F' w X) y = payee E w y := fun y m => by
    cases y; rfl; exact congrArg (fun f : Bool => if f = true then _ else _) (k _ m)
  refine OR.img (r := id) ((mapM_cg fun y m => by dsimp only; rw [py _ (.tail _ (mem_map_of_mem (fst_mem_of_mem_zipIdx m)))]; rfl).trans Option.map_id'.symm) fun outs _ =>
    OR.img (r := id) ((py _ (.head _)).trans Option.map_id'.symm) fun chg _ => ?_
  dsimp only [id]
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
      rw [show align (c := alt c F') (c.made pl 0).1 outs = align (c := pf o c F) (c.made pl 0).1 outs by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      exact po (by simp only [put, map_append]; rfl) rfl (.same trivial) (fold_K ..)
theorem w_press (r to) : Goal F' E w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po
  · dsimp only [Option.map_some]
    rw [show device (alt c F') E x.p (c.sreq x.plan x.p) = device (pf o c F) E x.p (c.sreq x.plan x.p) from rfl]
    generalize device (pf o c F) E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po
    · exact po (by simp only [put, map_set]; rfl))
theorem w_prove (r d tip fee dp help) : Goal F' E w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World (pf o c F) × PackRec (pf o c F))) = a
  generalize hb : (Option.filter _ ((put F' w _).plan? r) >>= _ : Option (World (alt c F') × PackRec (alt c F'))) = b
  have : OR (fun x y => y = (put F' x.1 X, reK F' x.2) ∧ x.1.K = w.K) a b := by
    subst ha hb
    refine OR.img (put_filter (F' := F') (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run (k := none) (k' := none) rfl]
    generalize z : c.prove _ _ _ _ _ _ _ _ _ = y; erw [z]; rcases y with _ | y; exact .none
    exact OR.same fun _ _ => OR.same fun _ _ => .some ⟨by erw [put_name]; rfl, rfl⟩
  rw [put_len.2.1]
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => obtain ⟨rfl, z⟩ := z; exact po (by simp only [put, map_append]; rfl) rfl (.same trivial) z
theorem w_send (v to) (g : sees E to = false) : Goal F' E w X (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put F' w X).packs.length) _ _)
  rw [put_len.2.1]; split; exact .none
  refine .some ?_
  generalize (if sees E to = true then [v] else []) = s
  erw [put_pack (w := { w with sent := s ++ w.sent }) (X := X)]
  generalize World.pack? (c := pf o c F) _ v = a
  unfold shown; rcases a with _ | k
  · rw [g]; exact po rfl rfl .unseen
  · dsimp only [Option.map_some]; erw [put_owed (w := { w with sent := s ++ w.sent }) (X := X)]
    rw [g]; exact po rfl rfl .unseen
theorem w_block {i tip b tab held packs hon} (g : if hon then True else ∃ st, i = .tup 3 [.n tip, F'.docBlk b, st]) :
    Po w.K X i (addBlock E w tip b tab held packs hon) (addBlock E (put F' w X) tip b tab held packs hon) := by
  have ex : OR (fun z z' => z' = (reN F' z.1, z.2)) (extend E w tip b tab held) (extend E (put F' w X) tip b tab held) := OR.img (put_node tip) fun n _ =>
    OR.same fun ⟨st, fs, ss⟩ _ => OR.same fun tb _ => OR.guard (by unfold extOk; dsimp only; rw [map_map]; rfl) fun _ => .some (by
      simp only [put_planOf, put_len.2.2, reN, map_append, map_map, all_map]; rfl)
  have fm : ∀ {β} (f : PackRec (alt c F') → β), (packs.filterMap (put F' w X).pack?).map f = (packs.filterMap w.pack?).map (f ∘ reK F') := fun f => by
    rw [show (put F' w X).pack? = _ from funext put_pack, ← map_filterMap, map_map]
  have : OR (fun z z' => z' = (reN F' z.1, z.2)) (btry E w tip b tab held packs hon) (btry E (put F' w X) tip b tab held packs hon) := by
    unfold btry; simp only [flatMap_def]; rw [fm]
    show OR _ (ite (coinsOk (c := pf o c F) ?x _ = true) _ _) (ite (coinsOk (c := pf o c F) ?x _ = true) _ _)
    cases coinsOk (c := pf o c F) _ _; exact .none; exact ex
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
/-- the words that a stranger holds -/
def pubA (c : Core W) (E : Env W) (t : Nat) (n : Node c) (ks : List c.Pack) : List W :=
  pruned c n ++ ks.flatMap (fun k => (c.docPack k).words) ++ (List.range (16 + (ks.map fun k => (c.docPack k).size).sum)).map (E.coin t)
def AggOk (F' : Alt c) (E : Env W) (w : World (pf o c F)) : Prop := ∀ n ∈ w.nodes, ∀ op (ks : List (PackRec (pf o c F))) z, (∀ y ∈ ks, some y ∈ w.packs) →
  F.agg n.chain op (ks.map (·.pack.1)) (E.coin w.t) = some z → (∃ G : W → Prop,
    (∀ x, G x → E.knows (pubA (alt c F') E w.t (reN F' n) (ks.map (·.pack.1))) x = E.knows (pubA (pf o c F) E w.t n (ks.map (·.pack))) x) ∧
    (F.docPack z.1).Cl G ∧ ∀ s ∈ z.2, StG G s) ∧
    can E (pubA (pf o c F) E w.t n (ks.map (·.pack))) (.bag ((parts o c op (ks.map (·.pack)) z.1).map ChainCircuits.Piece.doc)) = true ∧
    ∀ x ∈ ks, F.docPack x.pack.1 = F.docPack z.1 → x.pack.2 = parts o c op (ks.map (·.pack)) z.1
theorem find_congr {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl | a :: l, h => by rw [find?_cons, find?_cons, h a (.head _), find_congr fun x m => h x (.tail _ m)]
theorem w_agg (h : Wd F F' E) (ha : AggOk F' E w) (a tip op args) : Goal F' E w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]; erw [show (put F' w X).taint = w.taint from rfl]
  generalize (if args.any w.taint.contains = true then [w.packs.length] else []) = tt
  generalize hx : (List.mapM _ args >>= _ : Option (PackRec (pf o c F))) = x
  generalize hy : (List.mapM _ args >>= _ : Option (PackRec (alt c F'))) = y
  have : OR (fun x y => y = reK F' x) x y := by
    subst hx hy
    refine OR.img (put_packs (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) args) fun ks u => ?_
    have m : ∀ y ∈ ks, some y ∈ w.packs := fun y m => let ⟨_, _, e⟩ := mapM_mem u y m; pack?_mem e
    extract_lets p1 j1 p2 j2
    have k : ∀ an, OR (fun x y => y = reK F' x) (j1 an) (j2 an) := fun an => by
      have e1 : p1 = pubA (pf o c F) E w.t n (ks.map (·.pack)) := by simp only [p1, pubA, flatMap_map, map_map]; rfl
      have e2 : p2 = pubA (alt c F') E w.t (reN F' n) (ks.map (·.pack.1)) := by simp only [p2, pubA, flatMap_map, map_map]; rfl
      clear_value p1 p2; subst e1 e2
      simp only [j1, j2, map_map, flatMap_map, all_map, find?_map, Option.map_map, h.agg, ← map_take, ← apply_ite (List.map (reK F'))]
      generalize z : F.agg _ _ _ _ = y; erw [z]; rcases y with _ | ⟨k, st⟩; exact .none
      obtain ⟨⟨G, g1, g2, g3⟩, g4, g5⟩ := ha n (mem_of_getElem? e) op ks _ m z
      refine OR.guard (by erw [h.pack, can_on g1 g2]; rw [can_iff] at g4; simp only [can_iff, Doc.words, mem_append, or_imp, forall_and]; exact and_iff_left g4) fun _ => ?_
      erw [put_runG (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) g1 st g3]
      refine OR.same fun _ _ => .some ?_
      rw [find_congr (l := ks) (p := (fun x : PackRec (alt c F') => F'.docPack x.pack == F'.docPack k) ∘ reK F') (q := fun x => (pf o c F).docPack x.pack == (pf o c F).docPack (k, parts o c op (ks.map (·.pack)) k)) fun x u => (h.inj x.pack.1 k).trans (Bool.eq_iff_iff.2 (by
        rw [beq_iff_eq, beq_iff_eq]; exact ⟨fun e => by dsimp only; rw [e, g5 x u e], fun e => (Doc.cons.inj e).1⟩))]
      rfl
    clear_value j1 j2
    cases op
    · exact OR.same fun _ _ => k _
    all_goals (dsimp only; rw [head?_map, Option.map_map]; exact OR.same fun _ _ => k _)
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po (by simp only [put, map_append]; rfl)
def oneM (E : Env W) : Move c → Prop
  | .send _ to => sees E to = false | .offer .. => False | .plan _ _ _ _ tape => tape = 0 | _ => True
/-- what a move reads of the coalition's words -/
def Kn (E : Env W) (a b : List W) : Move c → Prop
  | .plan _ _ _ q _ => ∀ x, .word x ∈ q.chg :: q.outs.map (·.1) → E.knows a x = E.knows b x
  | .join .. => ∀ h, can E a (c.docPart h) = can E b (c.docPart h)
  | .pressX .. | .answer .. | .forge .. | .offer .. | .deliver .. => E.knows a = E.knows b | _ => True
theorem kn_of {a b} (k : E.knows a = E.knows b) (m : Move c) : Kn E a b m := by
  cases m <;> first | exact k | trivial | exact fun _ => congrFun (can_of k) _ | exact fun _ _ => congrFun k _
def basM : Move c → Prop | .offer .. => False | .plan _ _ _ _ tape => tape = 0 | _ => True
theorem oneM.bas {m : Move c} (h : oneM E m) : basM m := by cases m <;> first | exact h | trivial
theorem w_step' (h : Wd F F' E) (hs : ∀ n ∈ w.nodes, ∀ a b,
    E.knows (n.chain.flatMap (fun b => (F'.docBlk b).words) ++ a ++ b) = E.knows (n.chain.flatMap (fun b => (F.docBlk b).words) ++ a ++ b))
    (ha : AggOk F' E w) (hv : ∀ ch q co, c.serve ch q co = ([], none)) {m} (k : Kn E X.1 w.K m) (g : oneM E m) : Goal F' E w X m := by
  have rn := fun cn held => put_run (E := E) (F' := F') (w := w) (X := X) (k' := some X.1) (k := some w.K) (held := held) (congrArg some cn)
  have ps := fun {t : Nat} n (e : w.nodes[t]? = some n) a b => put_run (F' := F') (w := w) (X := X) (k' := some _) (k := some _) (held := [])
    (congrArg some (can_of (hs n (mem_of_getElem? e) a b)))
  cases m with
  | plan => exact w_plan _ _ _ _ _ k | join => exact w_join (c := c) (funext fun h => k h) .. | press => exact w_press .. | prove => exact w_prove .. | send => exact w_send _ _ g
  | agg => exact w_agg h ha ..
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s =>
    have cn := can_of k
    exact OR.guard (by erw [cn]) fun _ => by
      rw [show device (alt c F') E p s = device (pf o c F) E p s from rfl]
      generalize device (pf o c F) E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some po
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip => exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by rw [put_note]; exact .some po
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.img (put_node tip) fun n e => by
      dsimp only; rw [put_len.2.1]; erw [ps n e, ps n e]
      exact .some (po (by cases q <;> simp only [hv, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.bind_none, put, World.save, map_append, map_cons, map_nil, Option.map_bind, Option.map_map, Function.comp_def] <;> rfl))
  | answer a d tip =>
    have cn := can_of k
    exact OR.same fun s _ => OR.guard (by erw [cn]) fun _ => OR.same fun ⟨p, _⟩ _ => OR.img (put_node tip) fun n _ => by
      erw [rn cn]; exact OR.same fun _ _ => .some po
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some (po rfl rfl .no)
      | some ks =>
        dsimp only [Option.map_some]; simp only [map_map, flatMap_map]; erw [h.mk']
        exact .some (w_block trivial)
  | forge tip b st => have cn := can_of k; exact OR.guard (by erw [cn, h.blk]) fun _ => by erw [rn cn]; exact OR.same fun _ _ => .some (w_block ⟨_, rfl⟩)
  | offer => cases g
  | deliver a n tip => have cn := can_of k; exact OR.guard (by rw [put_len.2.2]; erw [cn]) fun _ => by erw [put_chg, put_name]; exact .some (po rfl (by rw [put_nm] <;> rfl) (.same trivial) (by obtain ⟨_, e⟩ := chg_names w [sv n]; rw [e]; rfl))
  | credit a i d tip =>
    exact OR.img (put_node tip) fun n e => by
      rw [put_note]
      exact .some ((fun (b : Bool) z s t e d => by cases b <;> exact fun g => po rfl rfl g : ∀ (b : Bool) z s t e d, DE F' F .nil e d d →
        Po w.K X .nil (((if b then { w with credits := z } else w).save a.1 s t).emit e d)
          (((if b then { put F' w X with credits := z } else put F' w X).save a.1 s t).emit e d)) _ _ _ _ _ _ (.same trivial))
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | note i => exact .some (by rw [put_note]; exact po)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po
      | _ => exact .some po
theorem w_step (h : Wd F F' E) (k : E.knows X.1 = E.knows w.K) (hs : ∀ n ∈ w.nodes, ∀ a b,
    E.knows (n.chain.flatMap (fun b => (F'.docBlk b).words) ++ a ++ b) = E.knows (n.chain.flatMap (fun b => (F.docBlk b).words) ++ a ++ b))
    (ha : AggOk F' E w) (hv : ∀ ch q co, c.serve ch q co = ([], none)) {m} (g : oneM E m) : Goal F' E w X m := w_step' h hs ha hv (kn_of k m) g
/-- what a move writes beside its image -/
def extra : Move (pf o c F) → Doc W | .offer k _ => .bag (k.2.map ChainCircuits.Piece.doc) | _ => .nil
theorem w_adm (h : Wd F F' E) (k : E.knows X.1 = E.knows w.K) {m : Move (pf o c F)} (g : ¬ oneM E m) :
    (step E w m).isSome = ((step E (put F' w X) (reM F' m)).isSome && can E X.1 (extra m)) := by
  have z : ∀ {a : Option (World (pf o c F))} {b : Option (World (alt c F'))}, OR (fun _ _ => True) a b → a.isSome = (b.isSome && can E X.1 .nil) :=
    fun r => r.isSome.symm.trans (Bool.and_true _).symm
  cases m with
  | mine tip vs => exact z (OR.img (put_node tip) fun _ _ => OR.guard .rfl fun _ => by rw [put_packs]; cases vs.mapM w.pack? <;> exact .some trivial)
  | plan => exact z ((w_plan _ _ _ _ _ fun _ _ => congrFun k _).imp fun _ _ _ _ _ => trivial)
  | send v to =>
    refine z ?_
    show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put F' w X).packs.length) _ _)
    rw [put_len.2.1]; split; exact .none; exact .some trivial
  | offer p st =>
    have cn := can_of k
    have sp : can E w.K ((pf o c F).docPack p) = (can E w.K (F.docPack p.1) && can E w.K (extra (.offer p st))) := all_append
    rw [cn]; cases x : can E w.K (extra (.offer p st))
    · rw [x, Bool.and_false] at sp; simp only [step, sp, Bool.false_and, Bool.and_false]; rfl
    · rw [x, Bool.and_true] at sp; rw [Bool.and_true]
      refine (OR.isSome (R := fun _ _ => True) (OR.guard (by erw [sp, cn, h.pack]; rfl) fun _ => ?_)).symm
      erw [put_run (F' := F') (w := w) (X := X) (k' := some X.1) (k := some w.K) (congrArg some cn)]; exact OR.same fun _ _ => .some trivial
  | _ => exact absurd trivial g
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
def isProve {c : Core W} : Move c → Bool | .prove .. => true | _ => false
theorem step_packs' {c : Core W} {w v : World c} {m} (hv : ∀ ch q co, (c.serve ch q co).2 = none) (g : basM m) (h : step E w m = some v) :
    ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ (isProve m = true ∧ ∃ a b ch p ss hs f d z, c.prove a b ch p ss hs f d (E.coin w.t) = some (k.pack, z)) ∨
      ∃ ch op co st, ∃ ks : List (PackRec c), (∀ y ∈ ks, some y ∈ w.packs) ∧ c.agg ch op (ks.map (·.pack)) co = some (k.pack, st) := by
  have bl : ∀ {tip b tab held vs hon}, (addBlock E w tip b tab held vs hon).packs = w.packs := by
    intros; rw [addBlock_eq]; cases btry E w _ _ _ _ _ _ <;> rfl
  have sn : ∀ {z k}, some k ∈ w.packs ++ [z] → some k ∈ w.packs ∨ z = some k := fun m => (mem_append.1 m).imp_right fun m => (mem_singleton.1 m).symm
  have fd : ∀ {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) (u : World c),
      (a.foldl (fun u x => u.name (f x) (g x) (k x)) u).packs = u.packs := fun f g k a => by
    induction a with | nil => exact fun _ => rfl | cons _ _ i => exact fun _ => i _
  intro k
  cases m with
  | plan | join =>
    steps h <;> cases h <;> try exact .inl
    all_goals
      generalize hw : List.foldl _ _ _ = w1
      exact fun m => .inl ((Perm.of_eq (show w1.packs = w.packs from hw ▸ fd ..)).subset m)
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h; obtain ⟨_, -, h⟩ := bind_some h
    cases h; refine fun m => (sn m).imp_right fun hr => .inl ⟨rfl, ?_⟩
    replace hr := Option.map_eq_some_iff.1 hr; obtain ⟨_, hr, rfl⟩ := hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, q, hr⟩ := bind_some hr
    obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr
    exact ⟨_, _, _, _, _, _, _, _, _, q⟩
  | agg _ _ op =>
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h
    refine fun m => (sn m).imp_right fun hr => .inr ?_
    obtain ⟨ks, u, hr⟩ := bind_some hr
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr
                  exact ⟨_, _, _, _, ks, fun y m => let ⟨_, _, e⟩ := mapM_mem u y m; pack?_mem e, gg⟩)
  | serve =>
    obtain ⟨⟨_, q⟩, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    cases q <;> cases h <;> refine fun m => .inl ((sn m).resolve_right ?_) <;> simp [hv]
  | offer => cases g
  | mine | forge => steps h <;> cases h <;> first | exact .inl | exact fun m => .inl (bl ▸ m)
  | deliver _ n => steps h; cases h; obtain ⟨_, e⟩ := chg_eq w [sv n]; rw [e]; exact .inl
  | _ => steps h <;> cases h <;> exact .inl
theorem step_packs {c : Core W} {w v : World c} {m} (hv : ∀ ch q co, (c.serve ch q co).2 = none) (g : oneM E m) (h : step E w m = some v) :
    ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ (isProve m = true ∧ ∃ a b ch p ss hs f d z, c.prove a b ch p ss hs f d (E.coin w.t) = some (k.pack, z)) ∨
      ∃ ch op co st, ∃ ks : List (PackRec c), (∀ y ∈ ks, some y ∈ w.packs) ∧ c.agg ch op (ks.map (·.pack)) co = some (k.pack, st) := step_packs' hv g.bas h
end LedgerRules.Criterion.TwoOrders.WireForms.DroppedParts
