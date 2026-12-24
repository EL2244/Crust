import HostLayer.CachedMoveSimulation
/-! Ok is kept by every move; runs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Cached c} {w v : World Y.core} {X : List (Doc W)} {E : Env W}
  {priv : Bool} {Inv : (Acct → c.PK) → Y.D → Prop}
theorem fold_mem {x : W} : ∀ (l k : List W), x ∈ l ∨ x ∈ k → x ∈ l.foldl (fun l x => if l.contains x then l else x :: l) k
  | [], _, h => h.resolve_left nofun
  | y :: r, k, h => fold_mem r _ (by
      dsimp only; split
      next q => rcases h with h | h; rcases mem_cons.1 h with rfl | h; exact .inr (contains_iff_mem.1 q); exact .inl h; exact .inr h
      next => rcases h with h | h; rcases mem_cons.1 h with rfl | h; exact .inr (mem_cons_self ..); exact .inl h; exact .inr (mem_cons_of_mem _ h))
theorem get_app {α} {l r : List (Option α)} {i : Nat} {y} (h : (l[i]?).join = some y) : ((l ++ r)[i]?).join = some y := by
  rw [getElem?_append_left, h]; by_cases q : i < l.length; exact q; rw [getElem?_eq_none (Nat.le_of_not_lt q)] at h; cases h
theorem get_new {α} {l : List (Option α)} {z} {i : Nat} {y} (h : ((l ++ [z])[i]?).join = some y) : (l[i]?).join = some y ∨ z = some y := by
  by_cases q : i < l.length
  · rw [getElem?_append_left q] at h; exact .inl h
  · rw [getElem?_append_right (Nat.le_of_not_lt q)] at h; right; cases e : i - l.length <;> simp_all
theorem get_set {α} {l : List (Option α)} {z} {r i : Nat} : ((l.set r z)[i]?).join = if r = i then (if r < l.length then z else none) else (l[i]?).join := by
  rw [getElem?_set]; split; split <;> rfl; rfl
structure Le (w v : World Y.core) : Prop where
  K : w.K ⊆ v.K
  ev : w.ev ⊆ v.ev
  box : w.inbox ⊆ v.inbox
  pack : ∀ i k, w.pack? i = some k → v.pack? i = some k
  plan : ∀ r y, w.plan? r = some y → joined w r → ∃ z, v.plan? r = some z ∧ z.p = y.p ∧ z.plan = y.plan
theorem Le.j (l : Le w v) {r} : joined w r → joined v r := fun ⟨a, b, d, e, m⟩ => ⟨a, b, d, e, l.ev m⟩
theorem Le.g (l : Le w v) {p x} : Given priv w p x → Given priv v p x
  | .inl a => .inl (l.K a)
  | .inr ⟨q, .inl ⟨y, m, a⟩⟩ => .inr ⟨q, .inl ⟨y, l.box m, a⟩⟩
  | .inr ⟨q, .inr (.inl ⟨r, y, e, a, j, m⟩)⟩ => let ⟨z, e', b, d⟩ := l.plan r y e j; .inr ⟨q, .inr (.inl ⟨r, z, e', b.trans a, l.j j, d ▸ m⟩)⟩
  | .inr ⟨q, .inr (.inr ⟨i, k, e, m⟩)⟩ => .inr ⟨q, .inr (.inr ⟨i, k, l.pack _ _ e, m⟩)⟩
theorem Ok.grow (h : Ok priv Inv E w) (l : Le w v) (s : ∀ r y, v.plan? r = some y → (y.closed = true ∨ y.txid.isSome = true) → joined v r)
    (a : v.nodes = w.nodes := by rfl) (b : v.disks = w.disks := by rfl) : Ok priv Inv E v :=
  ⟨fun n m => let x := h.node n (a ▸ m); ⟨x.1, fun _ q => l.K (x.2 q)⟩, fun y m => let x := h.disk y (b ▸ m); ⟨x.1, fun z q => l.g (x.2 z q)⟩, s⟩
theorem Ok.emit (h : Ok priv Inv E w) {e d} : Ok priv Inv E (w.emit e d) :=
  have l : Le w (w.emit e d) := ⟨fun _ m => fold_mem _ _ (.inr m), fun _ => mem_cons_of_mem _, fun _ => id, fun _ _ => id, fun _ y e _ => ⟨y, e, rfl, rfl⟩⟩
  h.grow l fun r y e q => l.j (h.shut r y e q)
theorem Ok.pack (h : Ok priv Inv E w) (k) : Ok priv Inv E { w with packs := w.packs ++ k } :=
  h.grow ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => get_app, fun _ y e _ => ⟨y, e, rfl, rfl⟩⟩ h.shut
theorem Ok.mail (h : Ok priv Inv E w) (k) : Ok priv Inv E { w with inbox := w.inbox ++ k } :=
  h.grow ⟨fun _ => id, fun _ => id, fun _ => mem_append_left _, fun _ _ => id, fun _ y e _ => ⟨y, e, rfl, rfl⟩⟩ h.shut
theorem Ok.plan (h : Ok priv Inv E w) (z) (a : ∀ y ∈ z, y.closed = false ∧ y.txid = none) : Ok priv Inv E { w with plans := w.plans ++ [z] } :=
  h.grow ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id, fun _ y e _ => ⟨y, get_app e, rfl, rfl⟩⟩ fun r y e q =>
    (get_new e).elim (fun e => h.shut r y e q) fun e => by have := a y e; simp [this.1, this.2] at q
theorem Ok.save (h : Ok priv Inv E w) {p d} (t) (a : Inv (keys c E p) d) (b : ∀ x ∈ (Y.doc d).words, Given priv w p x) : Ok priv Inv E (w.save p d t) :=
  ⟨h.node, fun y m => (mem_append.1 m).elim (h.disk y) fun m => by obtain rfl := mem_singleton.1 m; exact ⟨a, b⟩, h.shut⟩
theorem Ok.pub (L : Y.Law priv Inv) (h : Ok priv Inv E w) {p d} {t : Nat} {n} (e : w.nodes[t]? = some n) :
    ∀ x ∈ (Y.doc (diskOf w p d).1).words ++ blkW c n.chain, Given priv w p x := fun x m =>
  (mem_append.1 m).elim ((h.load L p d).2 x) fun m => .inl ((h.at e).2 m)
local macro "re(" h:term ")" : term => `(by exact (let z := $h; ⟨z.node, z.disk, z.shut⟩))
theorem Ok.block (h : Ok priv Inv E w) {tip b tab held packs hon} : Ok priv Inv E (addBlock E w tip b tab held packs hon) := by
  have ex : OR (fun z _ => ∃ n ∈ w.nodes, z.1.chain = b :: n.chain ∧ Valid c z.1.chain z.1.st) (extend E w tip b tab held) (extend E w tip b tab held) :=
    OR.same fun n e => OR.same fun ⟨st, fs, ss⟩ a => OR.same fun tb _ => OR.guard .rfl fun _ => .some ⟨n, mem_of_getElem? e, rfl, .cons (h.at e).1 a⟩
  rw [addBlock_eq]
  cases u : btry E w tip b tab held packs hon with
  | none => exact h.emit
  | some z =>
    unfold btry at u; split at u <;> first | cases u | skip
    all_goals split at u <;> first | cases u | skip
    all_goals
      obtain ⟨_, _, n, m, e, g⟩ := ex.left u
      dsimp only [Option.map_some, Option.getD_some]; unfold bfin
      generalize hd : Doc.list _ = d; generalize Ev.block .. = ev
      have k := (h.mail (bmail E w (bxs w z))).emit (e := ev) (d := d)
      refine ⟨fun y q => (mem_append.1 q).elim (k.node y) fun q => ?_, k.disk, k.shut⟩
      obtain rfl := mem_singleton.1 q
      refine ⟨g, fun x q => fold_mem _ _ ?_⟩
      rw [e] at q; rcases mem_append.1 q with q | q
      · left; rw [← hd]; simp only [Doc.list, Doc.words, mem_append]; exact .inr (.inr (.inl q))
      · exact .inr ((h.node n m).2 q)
theorem step_ok' (L : Y.Law priv Inv) (h : Ok priv Inv E w) (m) : OR (fun v _ => Ok priv Inv E v) (step E w m) (step E w m) := by
  cases m with
  | nop => exact .some h.emit
  | plan p d tip q tape =>
    refine OR.same fun n e => OR.guard .rfl fun _ => OR.same fun outs _ => OR.same fun chg _ => ?_
    dsimp only
    generalize mapM (m := Option) _ q.ins = ins
    rcases ins with _ | ins
    · exact .some (Ok.emit re(h.plan none nofun))
    · dsimp only
      generalize hz : Y.part _ _ _ _ _ = z
      rcases z with _ | ⟨pl, pt, dk⟩
      · exact .some (Ok.emit re(h.plan none nofun))
      · refine .some (Ok.emit ?_)
        have := (L.part _ _ (h.load L p d).1 (h.at e).1).2 _ hz
        generalize hv : foldl _ _ _ = u
        obtain ⟨s, rfl⟩ : ∃ s, u = _ := hv ▸ fold_name (c := Y.core) ..
        exact re((h.save _ this.1 fun x m => h.pub L e x (this.2 m)).plan _ fun y q => by cases q; exact ⟨rfl, rfl⟩)
  | part r => exact OR.ite rfl fun _ => .some h.emit
  | join r hon hos od =>
    refine OR.guard .rfl fun g => .some ?_
    generalize (w.plan? r >>= _ : Option (PlanRec Y.core)) = y
    generalize hv : foldl _ w _ = u
    obtain ⟨s, rfl⟩ : ∃ s, u = _ := hv ▸ fold_name (c := Y.core) ..
    have nj : ¬ joined w r := fun ⟨_, _, _, _, m⟩ => by
      have := all_eq_true.1 (Bool.and_eq_true_iff.1 g).2 _ m; simp at this
    refine h.grow ⟨fun _ m => fold_mem _ _ (.inr m), fun _ => mem_cons_of_mem _, fun _ => id, fun _ _ => id, fun i z e j => ⟨z, ?_, rfl, rfl⟩⟩ fun i z e q => ?_
    · exact get_set.trans (by rw [if_neg fun q : r = i => nj (q ▸ j)]; exact e)
    · by_cases a : r = i
      · subst a; exact ⟨_, _, _, _, mem_cons_self ..⟩
      · obtain ⟨_, _, _, _, m⟩ := h.shut i z (by have := get_set.symm.trans e; rwa [if_neg a] at this) q
        exact ⟨_, _, _, _, mem_cons_of_mem _ m⟩
  | press r to =>
    refine OR.ite rfl fun _ => .some ?_
    split; exact h.emit
    next x e =>
      dsimp only; split; exact h.emit
      obtain ⟨e, cl⟩ := Option.filter_eq_some_iff.1 e
      have lt : r < w.plans.length := by
        by_cases q : r < w.plans.length; exact q; rw [World.plan?, getElem?_eq_none (Nat.le_of_not_lt q)] at e; cases e
      refine Ok.emit ?_
      refine h.grow ⟨fun _ => id, fun _ => id, fun _ => id, fun _ _ => id, fun i z f j => ?_⟩ fun i z f q => ?_
      · by_cases a : r = i
        · subst a; cases e.symm.trans f; exact ⟨_, get_set.trans ((if_pos rfl).trans (if_pos lt)), rfl, rfl⟩
        · exact ⟨z, get_set.trans (by rw [if_neg a]; exact f), rfl, rfl⟩
      · by_cases a : r = i
        · exact a ▸ h.shut r x e (.inl cl)
        · exact h.shut i z (by have := get_set.symm.trans f; rwa [if_neg a] at this) q
  | pressX p s => exact OR.guard .rfl fun _ => by split <;> exact .some (Ok.emit re(h))
  | prove r d tip fee dp help =>
    refine OR.same fun n e => OR.same fun an _ => OR.same fun na _ => OR.guard .rfl fun _ => .some (Ok.emit ?_)
    generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World Y.core × PackRec Y.core)) = a
    have : OR (fun x _ => Ok priv Inv E { x.1 with packs := w.packs ++ [some x.2] }) a a := by
      subst ha
      refine OR.same fun x f => OR.same fun hs _ => OR.same fun ⟨k, st, dk⟩ g => OR.same fun tb _ => OR.same fun cl _ => .some ?_
      have := (L.prove _ _ _ _ _ _ (h.load L x.p d).1 (h.at e).1).2 _ g
      obtain ⟨f, tx⟩ := Option.filter_eq_some_iff.1 f
      generalize hk : (PackRec.mk .. : PackRec Y.core) = pk
      have o := h.pack [some pk]
      suffices z : Ok priv Inv E (World.save { w with packs := w.packs ++ [some pk] } x.p dk tb) from ⟨z.node, z.disk, z.shut⟩
      refine o.save tb this.1 fun y m => (mem_append.1 (this.2 m)).elim (o.pub L e y) fun m => ?_
      cases priv; cases m
      exact .inr ⟨rfl, .inr ((mem_append.1 m).elim (fun m => .inl ⟨r, x, f, rfl, h.shut r x f (.inr tx), m⟩)
        fun m => .inr ⟨w.packs.length, pk, by simp [World.pack?], hk ▸ m⟩)⟩
    rcases a with _ | a
    · exact h.pack _
    · exact (this.left rfl).elim fun _ q => q.2
  | job r tip _ _ to => exact OR.same fun n e => OR.same fun an _ => .some (Ok.emit (by split; exact re(h); exact h))
  | send v to =>
    show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ w.packs.length) _ _)
    split; exact .none
    refine .some ?_
    split; exact Ok.emit re(h)
    exact Ok.emit (by cases sees E to <;> exact re(h))
  | agg => exact OR.same fun n e => OR.guard .rfl fun _ => .some (Ok.emit re(h.pack _))
  | ask a i d tip pol to =>
    refine OR.same fun n e => OR.guard .rfl fun _ => ?_
    have ld := h.load L a.1 d; have pb := h.pub (p := a.1) (d := d) L e
    generalize diskOf w a.1 d = dk at ld pb ⊢; obtain ⟨dk, tab⟩ := dk; refine .some (Ok.emit ?_)
    generalize hz : Option.bind (Option.filter _ _) _ = z
    rcases z with _ | z
    · exact re(h.save tab ld.1 ld.2)
    · obtain ⟨y, _, g⟩ := Option.bind_eq_some_iff.1 hz
      have := (L.ask _ _ _ _ ld.1 (h.at e).1).2 _ g
      exact re(h.save tab this.1 fun x m => pb x (this.2 m))
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.same fun n e => .some (Ok.emit (
      let a := L.absorb _ (h.load L p d).1 (h.at e).1; let o := h.pack _; o.save _ a.1 fun x m => o.pub L e x (a.2 m)))
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard .rfl fun _ => OR.same fun ⟨p, _⟩ _ => OR.same fun n e => OR.same fun _ _ => .some (Ok.emit (
      let a := L.absorb _ (h.load L p d).1 (h.at e).1; h.save _ a.1 fun x m => h.pub L e x (a.2 m)))
  | mine tip vs => exact OR.same fun n e => OR.guard .rfl fun _ => by split; exact .some h.emit; exact .some h.block
  | forge tip b st => exact OR.guard .rfl fun _ => OR.same fun _ _ => .some h.block
  | offer p st => exact OR.guard .rfl fun _ => OR.same fun _ _ => .some (Ok.emit re(h.pack _))
  | deliver a n tip => exact OR.guard .rfl fun _ => .some (by obtain ⟨_, e⟩ := chg_eq w [sv n]; rw [e]; exact Ok.emit re(h.mail _))
  | credit a i d tip =>
    refine OR.same fun n e => ?_
    have ld := h.load L a.1 d; have pb := h.pub (p := a.1) (d := d) L e
    dsimp only
    generalize diskOf w a.1 d = dk at ld pb ⊢; obtain ⟨dk, tab⟩ := dk; refine .some (Ok.emit ?_)
    generalize hz : Option.filter _ _ = z
    have k : ∀ (b : Bool) z s, Ok priv Inv E (w.save a.1 s tab) → Ok priv Inv E ((if b then { w with credits := z } else w).save a.1 s tab) :=
      fun b _ _ q => by cases b; exact q; exact re(q)
    refine k _ _ _ ?_
    rcases z with _ | z
    · exact h.save tab ld.1 ld.2
    · have := L.accept _ _ ld.1 (h.at e).1 (contains_iff_mem.1 (Option.filter_eq_some_iff.1 hz).2)
      refine h.save tab this.2.1 fun x m => (mem_append.1 (this.2.2 m)).elim (pb x) fun m => ?_
      cases priv; cases m
      obtain ⟨_, q0, m⟩ := mem_flatMap.1 m; obtain ⟨y, q, rfl⟩ := mem_map.1 q0; have q := mem_filter.1 q
      exact .inr ⟨rfl, .inl ⟨y, q.1, eq_of_beq (Bool.and_eq_true_iff.1 q.2).1, m⟩⟩
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | plan r => refine .some ?_; split <;> exact Ok.emit re(h)
      | _ => exact .some (Ok.emit re(h))
theorem step_ok (L : Y.Law priv Inv) (h : Ok priv Inv E w) {m} (e : step E w m = some v) : Ok priv Inv E v :=
  ((step_ok' L h m).left e).elim fun _ q => q.2
/-- RUNS: the cached core and the diskless core play alike; with no stolen disk the views are equal too -/
theorem run_simV (L : Y.Law priv Inv) : ∀ (ms : List (Move Y.core)) {w : World Y.core} (h : Ok priv Inv E w) (a : priv = true → ∀ m ∈ ms, theft m = false) (X),
    OR (fun v v' => Ok priv Inv E v ∧ ∃ X', v' = put v X' ∧ ((∀ m ∈ ms, theft m = false) → X = w.view → X' = v.view)) (run E w ms) (run E (put w X) (ms.map reM))
  | [], _, h, _, X => .some ⟨h, X, rfl, fun _ => id⟩
  | m :: r, w, h, a, X => by
    simp only [run, map_cons, foldlM_cons]
    refine OR.bind (step_sim (X := X) L h m fun q => a q m (mem_cons_self ..)) fun v _ e _ ⟨d, d', q, vw, s⟩ => ?_
    subst q
    exact (run_simV L r (step_ok L h e) (fun q y n => a q y (mem_cons_of_mem _ n)) _).imp fun _ _ _ _ ⟨o, Z, q, g⟩ =>
      ⟨o, Z, q, fun t x => g (fun y n => t y (mem_cons_of_mem _ n)) (by rw [vw, s (t m (mem_cons_self ..)), x])⟩
theorem run_sim (L : Y.Law priv Inv) (h : Ok priv Inv E w) (ms) (a : priv = true → ∀ m ∈ ms, theft m = false) (X) :
    OR (fun v v' => Ok priv Inv E v ∧ ∃ X', v' = put v X') (run E w ms) (run E (put w X) (ms.map reM)) :=
  (run_simV L ms h a X).imp fun _ _ _ _ ⟨o, Z, q, _⟩ => ⟨o, Z, q⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.run_simV
