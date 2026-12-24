import ExactSeeds.SlotBatch.Proof.Joined.RelRules
/-! # A start on the simulated engine, written out -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Start
open Classical Finset Function Common Common.Prog Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash put)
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
        if Free s j x y rid then entered s j x y rid else { s with salt := update s.salt j none })) <$> call (Hash.name x)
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

theorem started_eq (sim : J.E.Sim) (j : J.E.H) (n : ℕ) (x : J.E.Name) (rid : J.E.Dg) :
    ∃ f : (J.E.H → J.E.Mac) → (J.E.H → J.E.Mac) × J.E.Sim, ∀ y, J.X.parse x = some y →
      SeedEngine.Setting.simulator J.X J.matching (.started j n x rid) sim = f <$> sample (unif _) := by
  cases hp : J.X.parse x with
  | none => exact ⟨fun _ => (0, sim), fun _ e => by cases e⟩
  | some y =>
    simp only [SeedEngine.Setting.simulator, hp]
    exact ⟨_, fun _ _ => bind_pure_comp _ _⟩
/-- The MACs and the state of the simulator after a start, from a uniform draw. -/
def started (sim : J.E.Sim) (j : J.E.H) (n : ℕ) (x : J.E.Name) (rid : J.E.Dg) := (started_eq sim j n x rid).choose

theorem layers_start (j : J.E.H) (x : J.E.Name) (w : J.Inner h) {y : J.E.Request} (hp : J.X.parse x = some y) :
    layers (.start j x ()) w = call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inl (.start j x ())) >>= fun a =>
      (a.elim (pure ((none, w.sim), w.pages)) fun z =>
        (fun u => ((some (z.1, (started w.sim j z.2 x z.1 u).1), (started w.sim j z.2 x z.1 u).2), w.pages)) <$> sample (unif _)) := by
  simp only [layers, SeedEngine.Setting.frontBy, SeedEngine.Setting.front, serve_seq, serve_call, bind_map_left]
  refine congrArg _ (funext fun a => ?_)
  rcases a with _ | ⟨rid, n⟩
  · rfl
  · have e : SeedEngine.Setting.simulator J.X J.matching (.started j n x rid) w.sim = started w.sim j n x rid <$> sample (unif _) :=
      (started_eq w.sim j n x rid).choose_spec y hp
    dsimp only
    rw [e]
    rfl
theorem layers_start_none (j : J.E.H) (x : J.E.Name) (w : J.Inner h) :
    ∃ k, layers (.start j x ()) w = call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inl (.start j x ())) >>= k ∧
      k none = pure ((none, w.sim), w.pages) := by
  refine ⟨?k, ?a, ?b⟩
  case a => simp only [layers, SeedEngine.Setting.frontBy, SeedEngine.Setting.front, serve_seq, serve_call, bind_map_left]; rfl
  case b => rfl

/-- The inner state after a start that drew the name `rid` and the MACs from `u`. -/
def innerAfter (w : J.Inner h) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) (rid : J.E.Dg) (u : J.E.H → J.E.Mac) :
    Option (J.E.Dg × (J.E.H → J.E.Mac)) × J.Inner h :=
  if Free w.desk.state.1 j x y rid then
    (some (rid, (started w.sim j (w.desk.state.1.count j) x rid u).1),
      ⟨(started w.sim j (w.desk.state.1.count j) x rid u).2, w.pages, deskAfter w.desk j x y rid⟩)
  else (none, ⟨w.sim, w.pages, deskAfter w.desk j x y rid⟩)
/-- The request parses and passes the tests. -/
def Taken (w : J.Inner h) (j : J.E.H) (x : J.E.Name) (y : J.E.Request) : Prop := J.X.parse x = some y ∧ Takes w.desk.state.1 j y

section Top
variable {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (back : J.Back h Q R)
theorem law_simulate_taken {j : J.E.H} {x : J.E.Name} {w : J.Inner h} {y : J.E.Request} (ht : Taken w j x y) (t : τ) :
    lawWith g (simulate back (.start j x ()) w) t =
      (nameLaw w.desk.table x).bind fun rid => (unif _).map fun u => (innerAfter w j x y rid u, t) := by
  rw [simulate, layers_start j x w ht.1, serve_seq, serve_call, lawWith_map, lawWith_seq, law_base_start, ht.1]
  simp only [if_pos ht.2, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun rid => ?_)
  by_cases hf : Free w.desk.state.1 j x y rid
  · simp only [Function.comp, if_pos hf, innerAfter, Option.elim, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]
    rfl
  · simp only [Function.comp, if_neg hf, innerAfter, Option.elim, serve_pure, lawWith_pure, PMF.pure_map]
    exact (PMF.map_const _ _).symm
theorem law_simulate_refused {j : J.E.H} {x : J.E.Name} {w : J.Inner h} (ht : ∀ y, ¬ Taken w j x y) (t : τ) :
    lawWith g (simulate back (.start j x ()) w) t = .pure ((none, w), t) := by
  obtain ⟨k, e, hk⟩ := layers_start_none j x w
  rw [simulate, e, serve_seq, serve_call, lawWith_map, lawWith_seq, law_base_start]
  cases hp : J.X.parse x with
  | none => simp only [PMF.pure_bind, hk, serve_pure, lawWith_pure, PMF.pure_map]
  | some y => simp only [if_neg (fun k => ht y ⟨hp, k⟩), PMF.pure_bind, hk, serve_pure, lawWith_pure, PMF.pure_map]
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
theorem law_watch_taken {j : J.E.H} {x : J.E.Name} {w : J.Inner h} {y : J.E.Request} (ht : Taken w j x y) (φ : Flags J) :
    law (watch (.start j x ()) (w, φ)) = (nameLaw w.desk.table x).bind fun rid => (unif _).map fun u =>
      ((innerAfter w j x y rid u).1, (innerAfter w j x y rid u).2, marksAfter φ j x w.desk (deskAfter w.desk j x y rid)) := by
  rw [law_closed, watch, layers_start j x w ht.1, serve_seq, serve_call, lawWith_map, lawWith_seq, marked, lawWith_map,
    law_base_start, ht.1]
  simp only [if_pos ht.2, PMF.bind_map, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun rid => ?_)
  by_cases hf : Free w.desk.state.1 j x y rid
  · simp only [Function.comp, if_pos hf, innerAfter, Option.elim, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp]
    rfl
  · simp only [Function.comp, if_neg hf, innerAfter, Option.elim, serve_pure, lawWith_pure, PMF.pure_map]
    exact (PMF.map_const _ _).symm
theorem law_watch_refused {j : J.E.H} {x : J.E.Name} {w : J.Inner h} (ht : ∀ y, ¬ Taken w j x y) (φ : Flags J) :
    law (watch (.start j x ()) (w, φ)) = .pure (none, w, φ) := by
  obtain ⟨k, e, hk⟩ := layers_start_none j x w
  rw [law_closed, watch, e, serve_seq, serve_call, lawWith_map, lawWith_seq, marked, lawWith_map, law_base_start]
  have m := marksAfter_self φ j x w.desk
  cases hp : J.X.parse x with
  | none =>
    simp only [PMF.pure_bind, hk, serve_pure, lawWith_pure, PMF.pure_map]
    exact congrArg (fun z => PMF.pure (none, w, z)) m
  | some y =>
    simp only [if_neg (fun k => ht y ⟨hp, k⟩), PMF.pure_bind, hk, serve_pure, lawWith_pure, PMF.pure_map]
    exact congrArg (fun z => PMF.pure (none, w, z)) m
end ExactSeeds.SlotBatch.Joined.Proof.Start
