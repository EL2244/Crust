import Ogive.Proof.Pairs.MatchDull
/-! # The moves that run real code on both sides -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
/-- The same real code, with a map on the right. -/
theorem Low.same (h : Low s c t ℓ T t' κ) {p : Pairs.Code slots Γ α} (n : NoDraw p) (f : α → β) : Le A s c (run p t) (ℓ, T) (Named.run (f <$> p) t') κ
    fun r l r' κ' => r.1 = eval (shown c T) p ∧ r'.1 = f r.1 ∧ κ'.1 = κ.1 ∧ Low s c r.2 l.1 l.2 r'.2 κ' := by
  refine .both (Hush.run n t) (Firm.run (noDraw_map _ n) t') fun _ => ?_
  obtain ⟨t₂, u, e, k⟩ := h.both A (p := p) (p' := f <$> p) (asked_map ..).symm
  rw [e, eval_run t (h.tabs.agrees A).pub, asked_run t (h.tabs.agrees A).pub]
  exact ⟨rfl, eval_map .., rfl, k⟩
/-- The keeper stays tidy, and gains no pool. -/
def Stays (i : Γ.Party) (k k' : Keeper slots Γ) : Prop := Tidy i k' ∧ ((∀ pid, k.pools pid = none) → ∀ pid, k'.pools pid = none)
section
variable {i : Γ.Party} {k : Keeper slots Γ} (h : Tidy i k)
include h
theorem stays_block (x b) : Stays i k (k.setBlock x b) := ⟨h.setBlock x b, fun e => by simpa only [Keeper.setBlock] using e⟩
omit h in
theorem stays_pool {k' : Keeper slots Γ} {pid P} (e : k.pools pid = some P) (m : Tidy i k') : Stays i k k' := ⟨m, fun n => by rw [n] at e; cases e⟩
theorem stays_take (pid a K sd) : Leaves (fun r => Stays i k r.2) (takeBlock k pid a K sd) := by
  refine Post.orElse (L := .prog) (stays_block h _ _) <| Post.need fun P p => ?_
  split
  · exact Post.test fun _ => Post.skip fun _ => (Post.prog.option).pure (stays_pool p ((h.setBlock _ _).release _))
  · exact Post.fail
theorem stays_commit (A pid a K) : Leaves (fun r => Stays i k r.2) (commitA A i pid k a K) := by
  refine Post.prog.bind (P := fun r => Stays i k r.2) (Post.leaves_imp (commit_commits A i k pid a K) fun r m => ?_) fun ⟨r, k'⟩ m => ?_
  · rcases m with ⟨-, m⟩ | ⟨P, o, -, m⟩
    · rw [m]; exact ⟨h, id⟩
    have e : k.pools pid = some P := o.1
    have n : Tidy i (k.setPool pid { P with next := a + K }) := h.setPool e rfl
    refine stays_pool e ?_
    rcases m with ⟨-, m⟩ | ⟨-, m | m⟩ <;> rw [m] <;> simp only [Keeper.act]
    exacts [n.setBlock _ _, n, n.drop _]
  · dsimp only; split
    · exact Post.skip (L := .prog) fun _ => Post.skip fun _ => m
    · exact m
theorem stays_open (pid a K cm sum x) : Leaves (fun r => Stays i k r.2) (linked pid k a x (Ogive.open i k pid a K cm sum)) := by
  refine Post.elim (L := .prog) (stays_block h _ _) fun P e => Post.prog.map (Post.leaves_imp (open_opens i k pid a K cm sum) fun r m => ?_)
  have e := (Option.filter_eq_some_iff.1 e).1
  have n : Tidy i r.2 := by rcases m with ⟨-, m⟩ | ⟨-, -, ct, -, m⟩ <;> rw [m] <;> exact h.setBlock _ _
  refine stays_pool e ?_
  dsimp only; split_ifs
  exacts [n.setPool (P := P) (by rw [m.pools]; exact e) rfl, n]
theorem stays_call (A rest d₁ n value) : Leaves (fun r => Stays i k r.2) (callA A rest k d₁ n value) :=
  Post.orElse (L := .prog) ⟨h.shut _, fun e => by simpa only [Keeper.setList] using e⟩ <| Post.need fun _ _ => Post.need fun _ p => Post.skip fun _ =>
    Post.skip fun _ => Post.skip fun _ => (Post.prog.option).pure (stays_pool p ((h.shut _).release _))
end
variable {a : Rho × Mat} {σ : State slots Γ} {φ : Front.State slots Γ}
abbrev Done (a : Rho × Mat) (s : Pair) (c : Cells slots Γ) {α : Type} (r : (α × State slots Γ) × Shade slots Γ) (l : Trace slots Γ × Written slots Γ)
    (r' : (α × Front.State slots Γ) × Shade slots Γ) (κ : Named.Deep slots Γ) : Prop := r.1.1 = r'.1.1 ∧ (Lost r.1.2 ∨ Rel a.2 s c (r.1.2, r.2) l (r'.1.2, r'.2) κ)
/-- A step at one keeper, by the same real code. -/
theorem at_same (u : Upper a.2 s c σ φ κ.1.key) (h : Low s c t ℓ T t' κ) (i) {p : Keeper slots Γ → Pairs.Code slots Γ (α × Keeper slots Γ)} (n : NoDraw (p (σ.keepers i)))
    (k : Leaves (fun r => Stays i (σ.keepers i) r.2) (p (σ.keepers i))) {f : α × Keeper slots Γ → α × Front.State slots Γ}
    (e : ∀ r, f r = (r.1, { φ with keepers := update φ.keepers i (r.2.map (After.read (held a.2 s c))) })) :
    Le a.2 s c (σ.at i (fun k => run (p k)) t) (ℓ, T) (Named.run (f <$> p (σ.keepers i)) t') κ (Done a s c) := by
  rw [← id_map (Named.run _ t')]
  refine .map ((h.same n f).mono fun r l r' κ' _ ⟨e₁, e₂, e₃, m⟩ => ?_)
  have k := leaves_eval k (shown c T)
  rw [← e₁] at k
  simp only [Done, id, e₂, e, true_and]
  exact .inr ⟨e₃ ▸ u.at a.2 i k.1 fun o => k.2 ((u.idle o).2.2 i), m⟩
theorem run_map' (p : Pairs.Code slots Γ α) (j : α → β) : j <$> Named.run p = Named.run (j <$> p) := by
  funext t; show _ = (p.bind _).serve _ t; rw [Law.serve_bind]; rfl
theorem vector_eq (u : Upper a.2 s c σ φ κ.1.key) {r} (e : σ.key = some r) : φ.star + image a.2 r = sumOf a s r := by rw [(u.keyed r e).2.1]; rfl
variable (u : Upper a.2 s c σ φ κ.1.key) (h : Low s c t ℓ T t' κ)
include u h
theorem stay {o : α} : Le a.2 s c (pure ((o, σ), t)) (ℓ, T) (pure ((o, φ), t')) κ (Done a s c) := .pure fun _ => ⟨rfl, .inr ⟨u, h⟩⟩
theorem holds_deal (r) : Le a.2 s c (answer true a s (.deal r) σ t) (ℓ, T) (Named.answer a (.deal r) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, u.dealt]
  by_cases d : σ.dealt
  · simp only [d, if_true]; exact stay u h
  have k : σ.key = none := Option.eq_none_iff_forall_ne_some.2 fun r e => d (u.keyed r e).1
  have k' : κ.1.key.isSome = false := by rw [u.core, k]; rfl
  simp only [d, Bool.false_eq_true, if_false]
  refine .both trivial (((Firm.low _).map _) t') fun _ => ?_
  rw [evR_map, evR_low]
  simp only [Named.host, k', Bool.false_eq_true, if_false, eval_pure]
  refine ⟨rfl, ?_⟩
  by_cases o : ∀ g, Γ.ρ.Checked (piecesOf Γ s r g)
  · have f : (some r).filter (fun rest => ∀ g, Γ.ρ.Checked (piecesOf Γ s rest g)) = some r := by rw [Option.filter_some, if_pos (decide_eq_true o)]
    refine .inr ⟨{ u with dealt := rfl, key := by rw [eval_codePure, f]; rfl, core := f.symm, keyed := fun r' e => ?_, idle := fun e => ?_ }, { h with }⟩
    · rw [eval_codePure, f] at e; cases e
      refine ⟨rfl, rfl, ?_, ?_⟩
      · simpa only [piecesOf, update_of_ne (succ_ne _)] using o (hidden Γ + 1)
      · simpa only [piecesOf, update_self] using o (hidden Γ)
    · rw [eval_codePure, f] at e; cases e
  · exact .inl ⟨rfl, by rw [eval_codePure, Option.filter_some, if_neg fun e => o (of_decide_eq_true e)]⟩
theorem holds_toss (i S J) : Le a.2 s c (answer true a s (.toss i S J) σ t) (ℓ, T) (Named.answer a (.toss i S J) φ t') κ (Done a s c) := by
  have k : φ.key.isSome = σ.key.isSome := by rw [u.key, Option.isSome_map]
  simp only [answer, Named.answer, Named.plain, Pairs.answer, toss, k]
  split_ifs with e
  · refine .draw _ fun r => .pure fun _ => ⟨rfl, .inr ⟨{ u with runs := ?_, idle := fun n => ?_ }, h⟩⟩
    · exact congrArg (· ++ _) u.runs
    · have := e.1; rw [show σ.key = none from n] at this; cases this
  · exact stay u h
theorem holds_keep (n r) : Le a.2 s c (answer true a s (.keep n r) σ t) (ℓ, T) (Named.answer a (.keep n r) φ t') κ (Done a s c) := by
  have u' : Upper a.2 s c { σ with runs := σ.runs.set n none } { φ with runs := φ.runs.set n none } κ.1.key :=
    { u with runs := congrArg (·.set n none) u.runs, idle := fun e => ⟨(u.idle e).1, by rw [(u.idle e).2.1]; rfl, (u.idle e).2.2⟩ }
  simp only [answer, Named.answer, Named.plain, Pairs.answer, keep, u.runs] at u' ⊢
  rcases e : (σ.runs[n]?.join).filter fun x => r x.p = x.r with _ | x <;> simp only [e]
  · exact stay u' h
  have k : σ.key ≠ none := fun k => by rw [(u.idle k).2.1] at e; cases e
  simp only [Option.elim_some, State.at, Pairs.State.at, Functor.map_map, run_map']
  rw [← id_map (Named.run _ t')]
  refine .map ((h.same (noDraw_H _) _).mono fun y l y' κ' _ ⟨_, e₂, e₃, m⟩ => ?_)
  simp only [Done, id, e₂, true_and]
  refine .inr ⟨?_, m⟩
  have := u'.at a.2 (x.S x.p) ((u.tidy _).keep y.1 ⟨x.S, x.p, y.1, x.J, 0, ⟨none⟩⟩) fun n => (k n).elim
  rw [Keeper.map_keep, ← congrFun u.keepers] at this
  exact e₃ ▸ this
theorem holds_take (i pid b K sd) : Le a.2 s c (answer true a s (.take i pid b K sd) σ t) (ℓ, T) (Named.answer a (.take i pid b K sd) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, Named.plain, Pairs.answer, Pairs.State.at, run_map', congrFun u.keepers i, takeBlock_map, Functor.map_map]
  exact at_same u h i (p := fun k => takeBlock k pid b K sd) (noDraw_takeBlock ..) (stays_take (u.tidy i) ..) fun _ => rfl
theorem holds_commitA {i} (n : ¬ InB i) (pid b K) :
    Le a.2 s c (answer true a s (.commit i pid b K) σ t) (ℓ, T) (Named.answer a (.commit i pid b K) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, Named.plain, Pairs.answer, Pairs.State.at, run_map', congrFun u.keepers i, commitA_real, Functor.map_map, if_neg n]
  refine at_same u h i (p := fun k => commitA a.2 i pid k b K) ?_ (stays_commit (u.tidy i) ..) fun _ => rfl
  refine noDraw_bind (Ogive.noDraw_commit ..) fun ⟨r, k⟩ => ?_
  dsimp only; split
  exacts [noDraw_bind (noDraw_link _ _ _) fun _ => noDraw_bind (noDraw_F _) fun _ => trivial, trivial]
theorem holds_openA {i} (n : ¬ InB i) (pid b K cm sum x) :
    Le a.2 s c (answer true a s (.open i pid b K cm sum x) σ t) (ℓ, T) (Named.answer a (.open i pid b K cm sum x) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, Named.plain, Pairs.answer, if_neg n, u.attempts, linked_run]
  split_ifs with e
  · simp only [Pairs.State.at, State.at, congrFun u.keepers i, openA_real, run_map', Functor.map_map]
    rw [← id_map (Named.run _ t')]
    have d : NoDraw (linked pid (σ.keepers i) b x (Ogive.open i (σ.keepers i) pid b K cm sum)) :=
      noDraw_elim trivial fun _ => noDraw_map _ (Ogive.noDraw_open ..)
    refine .map ((h.same d _).mono fun r l r' κ' _ ⟨e₁, e₂, e₃, m⟩ => ?_)
    have k := leaves_eval (stays_open (u.tidy i) pid b K cm sum x) (shown c T)
    have o := u.at a.2 i k.1 fun o => k.2 ((u.idle o).2.2 i)
    erw [← e₁] at o
    simp only [Done, id, e₂, true_and]
    refine .inr ⟨e₃ ▸ ?_, m⟩
    split_ifs
    exacts [{ o with attempts := rfl }, o]
  · exact stay u h
theorem holds_callA {i} (n : ¬ InB i) (d₁ m value) :
    Le a.2 s c (answer true a s (.call i d₁ m value) σ t) (ℓ, T) (Named.answer a (.call i d₁ m value) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, if_neg n, u.key]
  rcases k : σ.key with _ | r
  · exact stay u h
  simp only [Option.map_some, Option.elim_some, Named.stepAt, run_map', congrFun u.keepers i]
  rw [callA_real a.2 _ _ r _ _ _ _ (fun _ _ _ _ => rfl) fun l e => let ⟨_, _, _, _, g, o⟩ := (u.tidy i).2 _ l e; After.read_plain _ (o n).1 (o n).2 g, Functor.map_map]
  refine at_same u h i (p := fun k => callA a.2 r k d₁ m value) ?_ (stays_call (u.tidy i) ..) fun _ => rfl
  exact noDraw_orElse <| noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ => noDraw_optionBind (noDraw_need _) fun _ =>
    noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_up (noDraw_tested _ _ _ _ _ _)) fun _ => trivial
theorem holds_flagsA {i} (n : ¬ InB i) (d₁ start m coin) :
    Le a.2 s c (answer true a s (.flags i d₁ start m coin) σ t) (ℓ, T) (Named.answer a (.flags i d₁ start m coin) φ t') κ (Done a s c) := by
  simp only [answer, Named.answer, if_neg n, u.key]
  rcases k : σ.key with _ | r
  · exact stay u h
  simp only [Option.map_some, Option.elim_some, Named.stepAt, State.at, congrFun u.keepers i, vector_eq u k]
  have g := h.tabs.agrees (s := s) a.2
  have d := Dull.flagsA g.pub a.2 (sumOf a s r) r i (σ.keepers i) d₁ start m coin
  refine .map (.both (d.quiet t) (Firm.run (Pairs.noDraw_flags ..) t') fun _ => ?_)
  obtain ⟨t₂, w, e, o⟩ := (h.dull d).right a.2 (realFlags_only a.2 (sumOf a s r) (fun _ => r) ((σ.keepers i).map (After.read (held a.2 s c))) d₁ start m coin)
  have f := g.flagsA r t (sumOf a s r) (fun _ => r) i (σ.keepers i) d₁ start m coin (fun _ _ _ _ => rfl)
    fun l e => let ⟨_, _, _, _, g, o⟩ := (u.tidy i).2 _ l e; ⟨(o n).1, (o n).2, g⟩
  rw [e, ← f]
  refine ⟨rfl, .inr ⟨u.at a.2 i ?_ fun o => (nomatch k.symm.trans o), o⟩⟩
  have p : (Post.prog.state _).T (flagsA a.2 (sumOf a s r) r i (σ.keepers i) d₁ start m coin) fun y => Tidy i y.2 :=
    Post.orElse ((u.tidy i).shut _) <| Post.need fun l e => Post.need fun _ _ => Post.skip fun _ => Post.skip fun _ => Post.skip fun _ => Post.lift <|
      Post.skip fun _ => Post.skip fun _ => Post.skip fun _ => (Post.prog.state _).pure ((u.tidy i).setList _ fun _ o => by cases o; exact (u.tidy i).2 _ l e)
  exact leaves_eval (p t) _
omit u h in
theorem holdsSmall : HoldsSmall := fun slots Γ a s c x ⟨σ, t⟩ ⟨ℓ, T⟩ ⟨φ, t'⟩ κ p ⟨u, h⟩ => by
  rcases x with z | m
  · have := h.same (A := a.2) (noDraw_answer z) id
    rw [id_map] at this
    exact .map (this.mono fun r l r' κ' _ ⟨_, e₂, e₃, m⟩ => ⟨e₂.symm, .inr ⟨e₃ ▸ u, m⟩⟩)
  refine .map ?_
  cases m
  exacts [holds_deal u h _, holds_toss u h _ _ _, holds_keep u h _ _, holds_commitA u h p _ _ _, holds_openA u h p _ _ _ _ _ _, holds_take u h _ _ _ _ _, p.elim,
    holds_flagsA u h p _ _ _ _, holds_callA u h p _ _ _]
end Ogive.Pairs.Sym.Fit
