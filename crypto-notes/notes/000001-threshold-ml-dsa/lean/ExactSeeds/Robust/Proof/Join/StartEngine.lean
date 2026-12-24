import ExactSeeds.Robust.Proof.Join.RelRules
/-! # A start on the simulated engine, written out -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Start
open Classical Finset Function Common Common.Prog Setup
open RobustTools (Extra)
open SeedEngine.Setting (User put)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- The tests of a request at holder `j`. -/
def Takes (s : J.E.Func) (j : J.E.H) (y : J.E.Request) : Prop :=
  y.Fits j (s.salt j) () (fun g k o => if s.holds j g then ((s.made g).bind (· k o)).bind (·.1) else none) (s.stood j)
/-- The carried values of a new record. -/
def carIn (s : J.E.Func) (y : J.E.Request) : J.E.Cars := fun k c =>
  ((y.prog.reads k c).bind fun _ => ((s.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0
/-- The record under the name `rid`, or a new one. -/
def recordAt (s : J.E.Func) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : J.E.Record :=
  (s.records rid).getD ⟨x, y, carIn s y, s.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none,
    fun _ => none, False, none⟩
/-- The holder may join under this name. -/
def Free (s : J.E.Func) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : Prop :=
  (recordAt s x y rid).x = x ∧ (recordAt s x y rid).priv j = none
/-- The state after it has joined. -/
def entered (s : J.E.Func) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : J.E.Func :=
  { s with
    salt := update s.salt j none
    records := update s.records rid (some { recordAt s x y rid with priv := update (recordAt s x y rid).priv j (some ()) })
    stand := put s.stand j (s.count j) (.joined rid) }
def deskAfter (d : J.Desk h) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) : J.Desk h :=
  { d with
    state := (if Free d.state.1 j x y rid then entered d.state.1 j x y rid else { d.state.1 with salt := update d.state.1.salt j none },
      d.state.2)
    table := update d.table (.name x) (some rid) }
/-- The name of an input: from the table, or a new one. -/
def nameLaw (T : J.Table) (x : J.E.Name) : PMF J.E.Dg := (T (.name x)).elim (unif _) PMF.pure

theorem user_start (j : J.E.H) (x : J.E.Name) (s : J.E.Func) {y : J.E.Request} (hp : J.X.parse x = some y) :
    SeedEngine.Setting.user J.X (.start j x ()) s = if Takes s j y then
      (fun rid : J.E.Dg => (if Free s j x y rid then some (rid, s.count j) else none,
        if Free s j x y rid then entered s j x y rid else { s with salt := update s.salt j none })) <$> call (SeedEngine.Setting.Hash.name x)
      else pure (none, s) := by
  simp only [SeedEngine.Setting.user, hp]
  by_cases ht : Takes s j y
  · rw [if_pos ht, if_pos (show y.Fits _ _ _ _ _ from ht), ← bind_pure_comp]
    refine congrArg _ (funext fun r => congrArg _ ?_)
    by_cases hf : Free s j x y r
    · rw [if_pos hf, if_pos hf]; exact if_pos hf
    · rw [if_neg hf, if_neg hf]; exact if_neg hf
  · rw [if_neg ht, if_neg (show ¬ y.Fits _ _ _ _ _ from ht)]

section Progs
variable {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (back : J.Back h Q R)

theorem law_base_start (ends) (want) (j : J.E.H) (x : J.E.Name) (d : J.Desk h) (t : τ) :
    lawWith g (base back ends want (.inl (.start j x ())) d) t =
      match J.X.parse x with
      | none => .pure ((none, d), t)
      | some y => if Takes d.state.1 j y then (nameLaw d.table x).map fun rid =>
          ((if Free d.state.1 j x y rid then some (rid, d.state.1.count j) else none, deskAfter d j x y rid), t)
        else .pure ((none, d), t) := by
  obtain ⟨⟨s, v⟩, T, o, we⟩ := d
  cases hp : J.X.parse x with
  | none => simp only [base, SeedEngine.Setting.user, hp]; rfl
  | some y =>
    simp only [base, user_start j x s hp]
    by_cases ht : Takes s j y
    · rw [if_pos ht, if_pos ht]
      simp only [Functor.map_map, serve_map, serve_call, answers, nameLaw]
      cases hT : T (.name x) with
      | some r =>
        have e : update T (.name x) (some r) = T := by rw [← hT]; exact update_eq_self _ _
        simp only [map_pure, lawWith_pure, Option.elim, PMF.pure_map, deskAfter, e]
      | none =>
        simp only [fresh, Functor.map_map, Option.elim, deskAfter]
        rfl
    · rw [if_neg ht, if_neg ht]; rfl
end Progs

/-- The program makes no call, and its results have the property P. -/
def Draws {Q α : Type} {R : Q → Type} (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Draws P (k b)
  | .ask .. => False
/-- Such a program has one law under all hosts. -/
theorem Draws.law {Q α β : Type} {R : Q → Type} {f : β → α} {p : Prog Q R α} (hp : Draws (fun a => ∃ b, f b = a) p) : ∃ μ : PMF β,
    ∀ (Q' : Type) (R' : Q' → Type) (σ τ : Type) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (y : Q') → τ → PMF (R' y × τ)) s t,
      lawWith g (p.serve k s) t = μ.map fun b => ((f b, s), t) := by
  induction p with
  | ret a =>
    obtain ⟨b, rfl⟩ := hp
    exact ⟨.pure b, fun _ _ _ _ _ _ _ _ => by rw [PMF.pure_map]; rfl⟩
  | draw q k ih =>
    choose μ hμ using fun b => ih b (hp b)
    refine ⟨q.bind μ, fun _ _ _ _ k' g s t => ?_⟩
    rw [PMF.map_bind]
    exact congrArg q.bind (funext fun b => hμ b _ _ _ _ k' g s t)
  | ask => exact hp.elim

/-- The commitment of Join, the new state of the simulator of batches, and the new table of the hashes for tallies and locks. -/
abbrev Rest (J : Setup Γ G) := Option J.E.Dg × (J.extra.Mem × J.extra.Sim) × (J.extra.Hash → Option J.E.Dg)
/-- After its call on the preparation, a start only draws. -/
theorem layers_start (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) :
    ∃ k, layers (.inr (.start j x ())) w =
        call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inl (.start j x ())) >>= k ∧
      k none = pure ((.refused, w.sim), w.pages, w.tape) ∧ ∀ y, J.X.parse x = some y → ∀ rid n,
        Draws (fun a => ∃ b : Rest J, ((Extra.Answer.started rid b.1, b.2.1), w.pages, b.2.2) = a) (k (some (rid, n))) := by
  refine ⟨?k, ?a, ?b, ?c⟩
  case a => simp only [layers, Extra.front, Extra.simulator, serve_seq, serve_call, bind_map_left, LawfulMonad.bind_assoc]; rfl
  case b => rfl
  case c =>
    intro y hp rid n
    simp only [hp, SeedEngine.Setting.simulator]
    intro u
    simp only [bind_ret_left, via, serve, map_eq, Prog.bind_eq, pure_eq, Prog.bind, Function.comp_apply]
    simp only [Extra.commits', Bool.false_eq_true, false_and, if_false]
    split_ifs
    · intro d salt
      simp only [bind_ret_left, via, serve, map_eq, Prog.bind_eq, pure_eq, call, Prog.bind, Function.comp_apply, keeps]
      split
      · exact ⟨⟨_, _, _⟩, rfl⟩
      · exact fun _ => ⟨⟨_, _, _⟩, rfl⟩
    · exact ⟨⟨_, _, _⟩, rfl⟩
/-- The rest of a start, after the preparation has answered. -/
def tail (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) (a : Option (J.E.Dg × ℕ)) :
    Prog (J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans)
      ((J.extra.Answer × J.extra.Mem × J.extra.Sim) × J.Pages h × (J.extra.Hash → Option J.E.Dg)) := (layers_start j x w).choose a
theorem tail_law (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) (rid : J.E.Dg) (n : ℕ) : ∃ μ : PMF (Rest J), ∀ y, J.X.parse x = some y →
    ∀ (Q' : Type) (R' : Q' → Type) (σ τ : Type) k (g : (y : Q') → τ → PMF (R' y × τ)) (s : σ) t,
      lawWith g ((tail j x w (some (rid, n))).serve k s) t =
        μ.map fun b => ((((Extra.Answer.started rid b.1, b.2.1), w.pages, b.2.2), s), t) := by
  cases hp : J.X.parse x with
  | none => exact ⟨.pure (none, w.sim, w.tape), fun _ e => by cases e⟩
  | some y =>
    obtain ⟨μ, hμ⟩ := ((layers_start j x w).choose_spec.2.2 y hp rid n).law
    exact ⟨μ, fun _ _ => hμ⟩
/-- The law of the rest of a start under the name rid. -/
def restAt (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) (rid : J.E.Dg) (n : ℕ) : PMF (Rest J) := (tail_law j x w rid n).choose
def restLaw (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) (rid : J.E.Dg) : PMF (Rest J) := restAt j x w rid (w.desk.state.1.count j)

theorem restLaw_congr (j : J.E.H) (x : J.E.Name) {w w' : J.Inner' h} (e : w'.sim = w.sim ∧ w'.pages = w.pages ∧ w'.tape = w.tape)
    (c : w'.desk.state.1.count = w.desk.state.1.count) (rid : J.E.Dg) : restLaw j x w' rid = restLaw j x w rid := by
  rw [restLaw, restLaw, c]
  obtain ⟨_, _, _, _⟩ := w
  obtain ⟨_, _, _, _⟩ := w'
  obtain ⟨rfl, rfl, rfl⟩ := e
  rfl
theorem layers_tail (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) : layers (.inr (.start j x ())) w =
    call (R := Two (User.Ans J.E) (SlotBatch.Prep.Ask.Ans (ρ := J.ρ h))) (.inl (.start j x ())) >>= tail j x w :=
  (layers_start j x w).choose_spec.1
theorem tail_none (j : J.E.H) (x : J.E.Name) (w : J.Inner' h) {Q' σ τ : Type} {R' : Q' → Type} (k)
    (g : (y : Q') → τ → PMF (R' y × τ)) (s : σ) (t) :
    lawWith g ((tail j x w none).serve k s) t = .pure ((((.refused, w.sim), w.pages, w.tape), s), t) := by
  rw [show tail j x w none = _ from (layers_start j x w).choose_spec.2.1]
  rfl
theorem tail_some {j : J.E.H} {x : J.E.Name} (w : J.Inner' h) (rid : J.E.Dg) {y} (hp : J.X.parse x = some y) {Q' σ τ : Type} {R' : Q' → Type}
    (k) (g : (y : Q') → τ → PMF (R' y × τ)) (s : σ) (t) : lawWith g ((tail j x w (some (rid, w.desk.state.1.count j))).serve k s) t =
      (restLaw j x w rid).map fun b => ((((Extra.Answer.started rid b.1, b.2.1), w.pages, b.2.2), s), t) :=
  (tail_law j x w rid _).choose_spec y hp _ _ _ _ k g s t

/-- The answer and the inner state after a start that drew the name rid and the rest u. -/
def innerAfter (w : J.Inner' h) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) (u : Rest J) : J.extra.Answer × J.Inner' h :=
  if Free w.desk.state.1 j x y rid then (.started rid u.1, ⟨u.2.1, w.pages, deskAfter w.desk j x y rid, u.2.2⟩)
  else (.refused, ⟨w.sim, w.pages, deskAfter w.desk j x y rid, w.tape⟩)
/-- The request parses and passes the tests. -/
def Taken (w : J.Inner' h) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) : Prop := J.X.parse x = some y ∧ Takes w.desk.state.1 j y


section Top
variable {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (back : J.Back h Q R)
theorem law_simulate_taken {j : J.E.H} {x : J.E.Name} {w : J.Inner' h} {y : J.E.Request} (ht : Taken w j x y) (t : τ) :
    lawWith g (simulate back (.inr (.start j x ())) w) t =
      (nameLaw w.desk.table x).bind fun rid => (restLaw j x w rid).map fun u => (innerAfter w j x y rid u, t) := by
  rw [simulate, layers_tail, serve_seq, serve_call, lawWith_map, lawWith_seq, law_base_start, ht.1]
  simp only [if_pos ht.2, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun rid => ?_)
  by_cases hf : Free w.desk.state.1 j x y rid
  · simp only [Function.comp, if_pos hf, innerAfter, tail_some w rid ht.1, PMF.map_comp]
    rfl
  · simp only [Function.comp, if_neg hf, innerAfter]
    erw [tail_none]
    simp only [PMF.pure_map]
    exact (PMF.map_const _ _).symm
theorem law_simulate_refused {j : J.E.H} {x : J.E.Name} {w : J.Inner' h} (ht : ∀ y, ¬ Taken w j x y) (t : τ) :
    lawWith g (simulate back (.inr (.start j x ())) w) t = .pure ((.refused, w), t) := by
  rw [simulate, layers_tail, serve_seq, serve_call, lawWith_map, lawWith_seq, law_base_start]
  cases hp : J.X.parse x with
  | none => simp only [PMF.pure_bind]; erw [tail_none]; simp only [PMF.pure_map]
  | some y => simp only [if_neg (fun k => ht y ⟨hp, k⟩), PMF.pure_bind]; erw [tail_none]; simp only [PMF.pure_map]
end Top

/-- The marks after a start that led from `d` to `d'`. -/
def marksAfter (φ : Flags J) (j : J.E.H) (x : J.E.Name) (d d' : J.Desk h) : Flags J := φ.low none (.inl (.start j x ())) d none d'
theorem marksAfter_self (φ : Flags J) (j : J.E.H) (x : J.E.Name) (d : J.Desk h) : marksAfter φ j x d d = φ := by
  obtain ⟨c, m, g, s, t⟩ := φ
  simp only [marksAfter, Flags.low, drawn, Flags.mk.injEq, Option.toFinset_none, union_empty, and_true]
  refine ⟨propext ⟨fun k => ?_, Or.inl⟩, propext ⟨fun k => ?_, Or.inl⟩⟩
  · rcases k with k | ⟨z, v, g, a, b, -⟩ | ⟨r, g, a, b, -⟩ | ⟨g, a, -⟩
    · exact k
    · rw [a] at b; cases b
    · rw [a] at b; cases b
    · cases a
  · rcases k with k | ⟨i, n, r, r', o, a, b, -⟩
    · exact k
    · rw [a] at b; cases b

/-- The host of programs with no call. -/
def shut : (x : Empty) → Unit → PMF ((fun _ => Unit) x × Unit) := Env.closed.answer
theorem law_closed {α : Type} (p : Prog Empty (fun _ => Unit) α) : law p = (lawWith shut p ()).map Prod.fst :=
  PMF.pure_bind _ _
theorem law_watch_taken {j : J.E.H} {x : J.E.Name} {w : J.Inner' h} {y : J.E.Request} (ht : Taken w j x y) (φ : Flags J) :
    law (watch (.inr (.start j x ())) (w, φ)) = (nameLaw w.desk.table x).bind fun rid => (restLaw j x w rid).map fun u =>
      ((innerAfter w j x y rid u).1, (innerAfter w j x y rid u).2, marksAfter φ j x w.desk (deskAfter w.desk j x y rid)) := by
  rw [law_closed, watch, layers_tail, serve_seq, serve_call, lawWith_map, lawWith_seq, marked, lawWith_map,
    law_base_start, ht.1]
  simp only [if_pos ht.2, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun rid => ?_)
  by_cases hf : Free w.desk.state.1 j x y rid
  · simp only [Function.comp, if_pos hf, innerAfter, tail_some w rid ht.1, PMF.map_comp]
    rfl
  · simp only [Function.comp, if_neg hf, innerAfter]
    erw [tail_none]
    simp only [PMF.pure_map]
    exact (PMF.map_const _ _).symm
theorem law_watch_refused {j : J.E.H} {x : J.E.Name} {w : J.Inner' h} (ht : ∀ y, ¬ Taken w j x y) (φ : Flags J) :
    law (watch (.inr (.start j x ())) (w, φ)) = .pure (.refused, w, φ) := by
  rw [law_closed, watch, layers_tail, serve_seq, serve_call, lawWith_map, lawWith_seq, marked, lawWith_map, law_base_start]
  have m := marksAfter_self φ j x w.desk
  cases hp : J.X.parse x with
  | none =>
    simp only [PMF.pure_bind, PMF.pure_map]
    erw [tail_none]
    simp only [PMF.pure_map]
    exact congrArg (fun z => PMF.pure (Extra.Answer.refused, w, z)) m
  | some y =>
    simp only [if_neg (fun k => ht y ⟨hp, k⟩), PMF.pure_bind, PMF.pure_map]
    erw [tail_none]
    simp only [PMF.pure_map]
    exact congrArg (fun z => PMF.pure (Extra.Answer.refused, w, z)) m
end ExactSeeds.Robust.Join.Proof.Start
