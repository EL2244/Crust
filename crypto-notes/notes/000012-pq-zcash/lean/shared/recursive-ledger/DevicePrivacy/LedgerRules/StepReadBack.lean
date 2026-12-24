import LedgerRules.SafeKnow
import LedgerRules.GameMeaning
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One step, read back: what is shown, what the coalition gains, which plans, packs and notes appear (no co-payers, no disk). -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
variable {W : Type} [DecidableEq W] {c : Core W} (E : Env W) (w : World c)
def rl (l : List Role) : Doc W := .list (l.map Role.doc)
def Owed (ns : List c.Note) : Prop := ∀ m ∈ ns, ∃ h, m ∈ madeBy w h
/-- entry of the view; new proofs, signatures, revealed seeds -/
inductive Emit : Doc W → Tab c → List (W × W) → List Nat → Prop
  | nil : Emit .nil [] [] []
  | num (k) : Emit (.n k) [] [] []
  | no (l) : Emit (.cons (rl l) (.n 0)) [] [] []
  | press (l) {x : PlanRec c} : some x ∈ w.plans → Emit (.cons (rl l) (c.docSReq (c.sreq x.plan x.p))) [] [] []
  | pressN {s} : can E w.K (c.docSReq s) = true → Emit (.cons (c.docSReq s) (.n 0)) [] [] []
  | pressX {p s D ss} : can E w.K (c.docSReq s) = true → (∃ a ∈ E.accts, a.1 = p) → device c E p s = some (D, ss) →
      Emit (.cons (c.docSReq s) (docSigs ss)) [] ss []
  | job0 (l) : Emit (.cons (rl l) (.cons (.n 0) (docSigs []))) [] [] []
  | job (l) {x : PlanRec c} (ch f dp) : some x ∈ w.plans → Emit (.cons (rl l) (.cons (c.job (keys c E x.p) ch x.plan x.sigs f dp).1
      (docSigs (c.job (keys c E x.p) ch x.plan x.sigs f dp).2))) [] ((c.job (keys c E x.p) ch x.plan x.sigs f dp).2.filter w.log.contains) []
  | send (l b) {k : PackRec c} {ns} : some k ∈ w.packs → Owed w ns →
      Emit (.cons (rl l) (.list [.n b, relW E k.rel, c.docPack k.pack, .bag (ns.map c.docNote)])) k.tab ((c.claims k.pack).2.filter w.log.contains) []
  | ask (l q) : Emit (.cons (rl l) (c.docAsk q)) [] [] []
  | answer {fs : List c.Fact} : (∀ f ∈ fs, can E w.K (c.docFact f) = true) → Emit (.list (fs.map c.docFact)) [] [] []
  | refused (tip) {b} : can E w.K (c.docBlk b) = true → Emit (.list [.n tip, c.docBlk b]) [] [] []
  | block (tip) {rs b ns tb ss st st'} : (∀ d ∈ rs, ∃ t, d = relW E t) → (can E w.K (c.docBlk b) = true ∨
        ∃ ch, ∃ ks : List (PackRec c), (∀ k ∈ ks, some k ∈ w.packs) ∧ b = c.mkBlk ch (ks.map (·.pack))) →
      c.apply st b = some (st', tb.map Prod.fst, ss) → Owed w ns → Emit (.list [.n tip, .list rs, c.docBlk b, .bag (ns.map c.docNote)]) tb ss []
  | offer (t) {k cl} : can E w.K (c.docPack k) = true → cl.map Prod.fst = (c.claims k).1 → Emit (.cons (relW E t) (c.docPack k)) cl [] []
  | note {m} : can E w.K (c.docNote m) = true ∨ (∃ i, noteAt w i = some m) → Emit (c.docNote m) [] [] []
  | pk (a) : Emit (.w (pkOf c E a)) [] [] []
  | pak (a : Acct) : Emit (c.docPak (keys c E a.1 a)) [] [] []
  | host {a : Acct} : a ∈ E.accts → Emit (c.docPK (keys c E a.1 a)) [] [] []
  | seed (p) {ns : List c.Note} : (∀ m ∈ ns, ∃ y ∈ w.inbox, y.2.1 = m) → Emit (.cons (.w (E.seed p)) (.bag (ns.map c.docNote))) [] [] [p]
  | nseed (k) : Emit (.w (E.nseed k)) [] [] []
  | plan (b) {x : PlanRec c} : some x ∈ w.plans → x.closed = true → Emit (.list [.n b, c.docPlan x.plan, docSigs x.sigs]) [] x.sigs []
inductive NewPlan (x : PlanRec c) : Prop
  | born {dk ch co dk'} : c.part (keys c E x.p) dk ch x.req co = some (x.plan, x.part, dk') → (∃ a ∈ E.accts, a.1 = x.p) →
      (∀ y ∈ x.req.ins, ∃ i, noteAt w i = some y.2) → (∀ y ∈ x.req.chg :: x.req.outs.map (·.1), ∃ z, payee E w z = some y) →
      (∀ y ∈ x.req.memo, ∃ a b, y = E.memo a b) → x.outs = align (c.made x.plan 0).1 x.req.outs → x.closed = false → x.sigs = [] → NewPlan x
  | join {y od} : some y ∈ w.plans → c.join y.plan [] od = some x.plan → x.outs = y.outs.map (·.map (c.closeOut x.plan)) →
      x.p = y.p → x.sigs = y.sigs → NewPlan x
  | press {y D} : some y ∈ w.plans → device c E y.p (c.sreq y.plan y.p) = some (D, x.sigs) → x.plan = y.plan → x.outs = y.outs →
      x.p = y.p → x.closed = y.closed → NewPlan x
inductive NewPack (k : c.Pack) : Prop
  | prove {x dk ch hs f d t st dk'} : some x ∈ w.plans → c.prove (keys c E x.p) dk ch x.plan x.sigs hs f d (E.coin t) = some (k, st, dk') → NewPack k
  | agg {ch op co st} {ks : List (PackRec c)} : (∀ y ∈ ks, some y ∈ w.packs) → c.agg ch op (ks.map (·.pack)) co = some (k, st) → NewPack k
  | offer : can E w.K (c.docPack k) = true → NewPack k
  | serve {ch q co} : (c.serve ch q co).2 = some k → NewPack k
/-- before the emit -/
structure Pre (v : World c) (F : Tab c) (S : List (W × W)) (B : List Nat) : Prop where
  view : v.view = w.view := by rfl
  K : v.K = w.K := by rfl
  KF : v.KF = F ++ w.KF := by rfl
  KS : v.KS = S ++ w.KS := by rfl
  bad : v.bad = B ++ w.bad := by rfl
  plans : ∀ x, some x ∈ v.plans → some x ∈ w.plans ∨ NewPlan E w x := by exact fun _ => .inl
  packs : ∀ k, some k ∈ v.packs → some k ∈ w.packs ∨ NewPack E w k.pack := by exact fun _ => .inl
  got : ∀ m ∈ v.got, m ∈ w.got ∨ can E w.K (c.docNote m) = true := by exact fun _ => .inl
  inbox : ∀ y ∈ v.inbox, y ∈ w.inbox ∨ can E w.K (c.docNote y.2.1) = true ∨ ∃ h, y.2.1 ∈ madeBy w h := by exact fun _ => .inl
  heard : (∀ y ∈ w.heard, y.2 < w.asks.length) → ∀ y ∈ v.heard, y.2 < v.asks.length := by exact fun h => h
def Tr (v : World c) : Prop := ∃ u e d F S B, v = World.emit u e d ∧ Pre E w u F S B ∧ Emit E w d F S B
variable {E w} {v : World c}
theorem Tr.mk {u e d F S B} (b : Emit E w d F S B) (a : Pre E w u F S B) : Tr E w (World.emit u e d) := ⟨u, e, d, F, S, B, rfl, a, b⟩
theorem Tr.shown {u e to d} (b : ∀ l, Emit E w (.cons (rl l) d) [] [] []) (a : Pre E w u [] [] []) : Tr E w (World.emit u e (shown E to d)) := by
  unfold LedgerRules.shown; split
  · exact .mk (b _) a
  · exact .mk .nil a
theorem snoc_or {α} {l : List α} {a x} {Q : Prop} (q : x = a → Q) (m : x ∈ l ++ [a]) : x ∈ l ∨ Q :=
  (List.mem_append.1 m).imp_right fun m => q (List.mem_singleton.1 m)
theorem plan_mem {r x} {f : PlanRec c → Bool} (h : (w.plan? r).filter f = some x) : some x ∈ w.plans ∧ f x = true :=
  ⟨mem_plans.2 ⟨r, (Option.filter_eq_some_iff.1 h).1⟩, (Option.filter_eq_some_iff.1 h).2⟩
theorem owed_ok (u : World c) (e : u.plans = w.plans) (ts) : Owed w (owed E u ts) := fun _ hm =>
  let ⟨_, _, hm⟩ := List.mem_flatMap.1 hm
  ⟨_, by have := (List.mem_filter.1 hm).1; unfold madeBy plansOf World.planL at this ⊢; rwa [e] at this⟩
theorem chg_names (w : World c) (ss) : ∃ ns, w.nameChg ss = { w with names := ns } := fold_names (fun w _ => fold_names (fun _ _ => ⟨_, rfl⟩) _ w) _ w
theorem tr_block {tip b tab held packs hon} (g : if hon then ∃ ch, ∃ ks : List (PackRec c), (∀ k ∈ ks, some k ∈ w.packs) ∧
    b = c.mkBlk ch (ks.map (·.pack)) else can E w.K (c.docBlk b) = true) : Tr E w (addBlock E w tip b tab held packs hon) := by
  unfold addBlock
  split
  · cases hon
    · exact .mk (.refused _ g) {}
    · exact .mk (.num _) {}
  rename_i n tb ss x
  replace x := (ite_some x).2
  extract_lets id xs mail w1 w2 fm w3 w4
  obtain ⟨ns, e⟩ : ∃ ns, w1 = { w with names := ns } := chg_names w _
  clear_value w1
  subst e
  replace x := bind_some x; obtain ⟨n0, a, x⟩ := x
  replace x := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := x
  replace x := bind_some x; obtain ⟨_, re, x⟩ := x
  replace x := bind_some x; obtain ⟨_, -, x⟩ := x
  cases x
  refine .mk (.block _ (fun d hd => ?_) (by cases hon; exact .inl g; exact .inr g) (restrict_fst re ▸ ap) (owed_ok w4 rfl _))
    { inbox := fun y hy => (List.mem_append.1 hy).imp_right fun hy => .inr ?_ }
  · obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hd
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, rfl⟩
  · obtain ⟨_, _, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, hm, hy⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨_, hm⟩
theorem tr_plan {p d tip q tape} (h : step E w (.plan p d tip q tape) = some v) : Tr E w v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  have g := guard_some.1 g
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at g
  dsimp only at h
  split at h
  · cases h; exact .mk .nil { plans := fun _ => snoc_or nofun }
  rename_i ins hi
  split at h
  · cases h; exact .mk .nil { plans := fun _ => snoc_or nofun }
  rename_i pl pt dk hp
  generalize List.eraseDups (w.hkeys ++ _) = hks at h hi
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
  cases h
  refine .mk .nil { plans := fun _ => snoc_or fun e => ?_ }
  cases e
  refine .born hp g.1.2 (fun y hy => ?_) (List.forall_mem_cons.2 ⟨⟨_, hc⟩, List.forall_mem_map.2 fun o hy => ?_⟩)
    (List.forall_mem_map.2 fun _ _ => ⟨_, _, rfl⟩) rfl rfl rfl
  · obtain ⟨z, _, b⟩ := mapM_mem hi y hy
    obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
    exact ⟨z.2, (Option.filter_eq_some_iff.1 b').1⟩
  · obtain ⟨z, _, b⟩ := mapM_mem ho o hy
    obtain ⟨m, b', rfl⟩ := Option.map_eq_some_iff.1 b
    exact ⟨_, b'⟩
theorem tr_reveal {x} (nd : ∀ p d, x ≠ .disk p d) (h : step E w (.reveal x) = some v) : Tr E w v := by
  obtain ⟨g, h⟩ := ite_none h
  cases x with
  | pk a => cases h; exact .mk (.pk a) {}
  | pak a => cases h; exact .mk (.pak a) {}
  | host a => cases h; exact .mk (.host (by simpa [revOk] using g)) {}
  | seed p =>
    cases h
    refine .mk (.seed p fun m hm => ?_) {}
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hm)
    cases (ite_some e).2; exact ⟨y, hy, rfl⟩
  | note j =>
    cases h
    cases e : noteAt w j with
    | none => exact .mk (.num _) {}
    | some m => exact .mk (.note (.inr ⟨_, e⟩)) {}
  | nseed k => cases h; exact .mk (.nseed k) {}
  | disk p d => exact absurd rfl (nd p d)
  | plan r =>
    cases h
    split
    · exact .mk (.num _) {}
    · exact .mk (.plan _ (plan_mem ‹_›).1 (plan_mem ‹_›).2) {}
theorem set_or {α} {l : List α} {a x r} {Q : Prop} (q : x = a → Q) (m : x ∈ l.set r a) : x ∈ l ∨ Q := (List.mem_or_eq_of_mem_set m).imp_right q
theorem alone_of (j : c.joint = false) {r hon} {hos : List c.Part} {od} (g : joinOk E w r hon hos.length od = true) : hon = [] ∧ hos = [] := by
  simp only [joinOk, j, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.length_eq_zero_iff] at g
  exact g.1.1.2
theorem step_tr (j : c.joint = false) {m} (nd : ∀ p d, m ≠ .reveal (.disk p d)) (h : step E w m = some v) : Tr E w v := by
  cases m with
  | plan => exact tr_plan h
  | reveal => exact tr_reveal (fun p d e => nd p d (e ▸ rfl)) h
  | nop => cases h; exact .mk .nil {}
  | part => have := (ite_none h).1; rw [j] at this; cases this
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    obtain ⟨rfl, rfl⟩ := alone_of j g.1.1.2
    dsimp only at h
    generalize hw : List.foldl _ w _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
    cases h
    refine .mk .nil { plans := fun y => set_or fun hy => ?_ }
    replace hy := bind_some hy.symm; obtain ⟨x, hx, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨ps, hp, hy⟩ := hy
    replace hy := bind_some hy; obtain ⟨pl, hj, hy⟩ := hy
    cases hy; cases hp
    exact .join (mem_plans.2 ⟨_, hx⟩) hj rfl rfl rfl
  | press r to =>
    cases (ite_none h).2
    split
    · exact .shown .no {}
    rename_i x hx
    dsimp only
    split
    · exact .shown (.press · (plan_mem hx).1) {}
    · exact .shown (.press · (plan_mem hx).1) { plans := fun y => set_or fun e => by cases e; exact .press (plan_mem hx).1 ‹_› rfl rfl rfl rfl }
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at g
    split at h <;> cases h
    · exact .mk (.pressN g.1) {}
    · exact .mk (.pressX g.1 g.2 ‹_›) {}
  | prove =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨an, -, h⟩ := h
    replace h := bind_some h; obtain ⟨na, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
    cases h
    cases res with
    | none => exact .mk .nil { packs := fun _ => snoc_or nofun }
    | some y =>
      replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
      replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨tb, rs, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      cases e
      exact .mk .nil { packs := fun _ => snoc_or fun e => by cases e; exact .prove (plan_mem hx).1 pr }
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    unfold LedgerRules.shown
    cases sees E to
    · exact .mk .nil {}
    · cases e : (w.plan? r).filter (·.closed) with
      | none => exact .mk (.job0 _) {}
      | some x => exact .mk (.job _ _ _ _ (plan_mem e).1) {}
  | send i to =>
    cases ite_none' h
    generalize (if sees E to then [i] else []) ++ w.sent = l
    split
    · exact .shown .no {}
    · unfold LedgerRules.shown
      cases sees E to
      · exact .mk .nil {}
      · exact .mk (.send _ _ (pack?_mem (w := { w with sent := l }) ‹_›) (owed_ok _ rfl _)) {}
  | agg a tip op args =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    refine .mk .nil { packs := fun k => snoc_or fun e => ?_ }
    replace e := bind_some e.symm; obtain ⟨ks, hh, e⟩ := e
    cases op <;>
    · dsimp only at e
      replace e := bind_some e; obtain ⟨an, -, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨k', st⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨_, -, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      cases e
      exact .agg (mapM_pack hh) pr
  | ask a i d tip pol to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize Option.bind (Option.filter _ _) _ = res at h
    cases h
    refine .shown (fun l => by cases res; exact .no l; exact .ask l _) { heard := fun q y hy => ?_ }
    show y.2 < (w.asks ++ [_]).length
    rw [List.length_append]
    rcases List.mem_append.1 hy with hy | hy
    · split at hy <;> simp at hy; rw [hy]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (q y hy)
  | serve =>
    replace h := bind_some h; obtain ⟨⟨p, q⟩, hq, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    refine .mk .nil { packs := fun k => snoc_or fun e => ?_ }
    obtain ⟨k', a, hk⟩ := Option.bind_eq_some_iff.1 e.symm
    obtain ⟨cl, re, rfl⟩ := Option.map_eq_some_iff.1 hk
    cases q with
    | none => cases a
    | some q => exact .serve a
  | answer t d tip st fs =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, h⟩ := h
    cases h
    exact .mk (.answer (List.all_eq_true.1 (guard_some.1 g))) {}
  | mine =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact .mk (.num _) {}
    · exact tr_block ⟨_, _, mapM_pack ‹_›, rfl⟩
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    exact tr_block (guard_some.1 g :)
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    obtain ⟨tb', -, re⟩ := Option.bind_eq_some_iff.1 e
    have g := (Bool.and_eq_true_iff.1 (guard_some.1 g)).1
    cases h
    exact .mk (.offer _ g (restrict_fst re)) { packs := fun k => snoc_or fun e => by cases e; exact .offer g }
  | deliver _ x =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    cases h; obtain ⟨_, e⟩ := chg_names w [sv x]; rw [e]
    exact .mk (.note (.inl g.1.1)) { inbox := fun _ => snoc_or fun e => .inl (e ▸ g.1.1), got := fun _ => snoc_or fun e => e ▸ g.1.1 }
  | credit a i d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    have e : ∀ (b : Bool) k, Emit E w (if b then .n k else .nil) [] [] [] := fun b k => by cases b; exact .nil; exact .num _
    have p : ∀ (b : Bool) l p d t, Pre E w (World.save (if b then { w with credits := l } else w) p d t) [] [] [] :=
      fun b _ _ _ _ => by cases b <;> exact {}
    exact .mk (e ..) (p ..)
/-- induction along a run that steals no disk -/
theorem run_tr (j : c.joint = false) {I : World c → Prop} (hs : ∀ w G v, Inv E w G → I w → Tr E w v → I v) (nd : noDisk v.ev.reverse = true) :
    ∀ {ms : List (Move c)} {w G}, Inv E w G → I w → run E w ms = some v → I v
  | [], _, _, _, i, h => by cases h; exact i
  | m :: ms, w, G, k, i, h => by
    obtain ⟨u, a, b⟩ := run_cons h
    refine run_tr j hs nd (step_ok k a).inv (hs w G u k i (step_tr j (fun p d e => ?_) a)) b
    subst e; cases (ite_none a).2
    exact nomatch List.all_eq_true.1 nd _ (List.mem_reverse.2 ((run_ok (step_ok k a).inv b).1.le.ev.subset (.head _)))
theorem mem_emit {u : World c} {e d x} : x ∈ (u.emit e d).K ↔ x ∈ d.words ∨ x ∈ u.K := by
  show x ∈ List.foldl _ u.K d.words ↔ _
  generalize u.K = l
  induction d.words generalizing l with
  | nil => simp
  | cons a r ih => rw [List.foldl_cons, ih]; split <;> simp_all <;> grind
end DevicePrivacy.LedgerRules.Criterion
