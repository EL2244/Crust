import RobustTools.Proof.BatchToEngineLaws
/-! The relation between the parties and the first world, and the acts that send no message. -/
noncomputable section
namespace RobustTools.Proof.Batch.Engine
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

structure Core (w : E.tallies.Table) (x : E.Held) (sim : E.Sim) (s : G.Real) (a : Aux G) : Prop where
  fit : Fits x.hid.2 w
  hid : s.hid = x.hid.1
  known : s.known = x.known.map (·.1)
  marks : sim.marks = x.known.map (·.2)
  store : s.store = fun _ _ => none
  stood : s.stood = fun _ _ _ => none
  count : s.count = x.count
  salt : s.salt = x.salt
  memory : s.memory = x.memory
  out : ∀ i n, x.out i n = (s.runs i n).result
  own : ∀ i n L, sim.runs i n = some L → x.runs i n = some L ∧ (∃ L₀, living (s.runs i n) = some L₀ ∧ L₀.view.rid = L.view.rid) ∧
    ∃ y, sim.world L.view.rid = some y ∧ y.1 = s.table L.req.prog
  base : ∀ i n L, sim.runs i n = none → living (s.runs i n) = some L → x.runs i n = some L
  las : ∀ i n L, living (s.runs i n) = some L → L.las = 0
  spoiled : ∀ rid, a.spoiled rid → sim.world rid ≠ none
  good : ∀ rid v, sim.verdict rid = some (v, True) → a.good v
def Mid (w : E.tallies.Table) (x : E.Held) (s : Tb G × Tb₁ E) (sim : E.Sim) (s' : RS G × Tb₁ E) : Prop :=
  Core w x sim s'.1.1.1 s'.1.2 ∧ s = (s'.1.1.2.tab, s'.2)
variable (X M) in
def Rel (w : E.tallies.Table) (x : E.Held) (s : Tb G × Tb₁ E) (x' : Hy E × Unit) (s' : RS G × Tb₁ E) : Prop :=
  Mid w x s x'.1.sim s' ∧ x'.1.sim.base.runs = mirrors s'.1.1.1 ∧ ∃ T, Sane X M (s'.1.1.1, T)
/-- A run of a spoiled batch stands behind the course. -/
def Held' (u : Course G) (runs : G.H → ℕ → Option G.Live) : Prop := ∃ j n L, runs j n = some L ∧ L.req = u.req ∧ L.view.rid = u.view.rid
abbrev Dead (u : Course G) (x' : Hy E × Unit) : Prop := Held' u x'.1.sim.runs
abbrev bad₁ (x' : Hy E × Unit) : Prop := x'.1.bad
/-- The core of the first world. -/
abbrev first (X : G.Profile) (M : G.Program → G.Matching) (w : E.tallies.Table) := sourced X M (up₁ (E := E)) peek₁ fun x (_ : Unit) => .pure (Tallying.real w x, ())

variable {w : E.tallies.Table} {x : E.Held} {sim : E.Sim} {s : G.Real} {a : Aux G} {T : Tape G} {U : Tb₁ E} {y : Hy E} {i : G.H} {n : ℕ}
theorem Core.table (c : Core w x sim s a) (P : G.Program) : s.table P = x.table P := by
  rw [Real.table, Held.table, c.hid, c.known]; cases x.known <;> rfl
theorem put_eq {γ : Type} (f : G.H → ℕ → γ) (i n b j k) : Setting.put f i n b j k = if j = i ∧ k = n then b else f j k := by
  by_cases q : j = i
  · subst q; by_cases q' : k = n <;> simp [Setting.put, q']
  · simp [Setting.put, q]

theorem done_law (p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)) (t : RS G × Tb₁ E) : lawWith (below X M) (doneH up₁ y p) t =
    (lawWith (below X M) p t).map fun r => ((r.1.1, ⟨{ r.1.2.1 with base := { r.1.2.1.base with runs := mirrors r.2.1.1.1 } },
      y.flag ∨ ¬ Sane X M r.2.1.1, y.odd ∨ r.1.2.2⟩), r.2) := by
  rw [doneH, lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  rw [lawWith_seq, show r.2 = (r.2.1, r.2.2) from rfl, fresh_law, PMF.pure_bind]; rfl

/-- What an act shows before its look. -/
abbrev Before (w : E.tallies.Table) (D : (G.H → ℕ → Option G.Live) → Prop) (p : PMF ((α × E.Held) × Tb G × Tb₁ E))
    (p' : PMF ((α × E.Sim × Prop) × RS G × Tb₁ E)) : Prop :=
  Upto (fun r => r.1.2.2) (fun r r' => r.1.1 = r'.1.1 ∧ Mid w r.1.2 r.2 r'.1.2.1 r'.2 ∧ D r'.1.2.1.runs) p p'
theorem upto_done {D} {l : PMF ((α × E.Held) × Tb G × Tb₁ E)} {p' : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} {t}
    (c : Before w D l (lawWith (below X M) p' t)) :
    Upto (fun r => bad₁ r.1.2) (fun r r' => r.1.1 = r'.1.1 ∧ Rel X M w r.1.2 r.2 r'.1.2 r'.2 ∧ D r'.1.2.1.sim.runs) l
      (lawWith (below X M) ((fun r => (r.1, r.2, ())) <$> doneH up₁ y p') t) := by
  rw [lawWith_map, done_law, PMF.map_comp, ← PMF.map_id l]
  refine Upto.map _ _ c (fun r r' ⟨e, m, d⟩ => ?_) fun _ b => .inr (.inr b)
  by_cases q : Sane X M r'.2.1.1
  · exact .inr ⟨e, ⟨⟨{ m.1 with }, m.2⟩, rfl, _, q⟩, d⟩
  · exact .inl (.inl (.inr q))
/-- The runs of spoiled batches keep their requests and names. -/
abbrev Grows' (runs runs' : G.H → ℕ → Option G.Live) : Prop := ∀ u : Course G, Held' u runs → Held' u runs'

theorem same_hash (z : G.Hash) (x') : Same (hostL E) (below X M) (Rel X M w) x x' (hashL z) (up₁ (.hash z)) := by
  rintro _ ⟨⟨⟨s, T⟩, a⟩, U⟩ ⟨⟨c, rfl⟩, r⟩
  have l := left_law (X := X) (E := E) (call z) T U
  have l' := right_law (X := X) (M := M) (E := E) (call z) s T a U
  rw [via_call] at l l'
  rw [l, l']
  exact joint _ _ _ fun _ _ => ⟨rfl, ⟨c, rfl⟩, r⟩
theorem same_hash' (z : E.Hash) (x') : Same (hostL E) (below X M) (Rel X M w) x x' (hashL' z) (hash₁ z) := by
  rintro _ ⟨t, U⟩ ⟨⟨c, rfl⟩, r⟩
  rw [hashL', hash₁, lawWith_call, lawWith_call]
  exact joint (ro (fun _ : E.Hash => unif G.Dg) z U) _ _ fun _ _ => ⟨rfl, ⟨c, rfl⟩, r⟩
theorem same_result (x') : Same (hostL E) (below X M) (Rel X M w) x x' ((parties X hashL).result i n x) ((first X M w).result i n x') := by
  rintro _ ⟨⟨t, a⟩, U⟩ r
  show Coupled _ _ _ (.pure _) (lawWith _ (up₁ (.result i n)) _)
  rw [up_law, plusReal, PMF.pure_map]
  exact .pure ⟨r.1.1.out i n, r⟩

theorem act_fix (k k' x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    (((), ·) <$> (parties X hashL).fix k k' x) (((), ·) <$> (first X M w).fix k k' x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, -, T₀, sane⟩ := r
  have e : ∃ T', T'.tab = T.tab ∧ realHost X (.fix k) (s, T) = .pure ((), { s with known := some (s.known.getD k) }, T') := by
    refine ⟨_, ?_, by simp only [realHost, under, engine₀, engine, lift_pure, pure_bind, lawWith_call_seq, tape, PMF.pure_bind,
      lawWith_pure, PMF.pure_map]; rfl⟩
    split_ifs <;> rfl
  obtain ⟨T', e₁, e⟩ := e
  have e' : ((), ·) <$> (first X M w).fix k k' x' = up₁ (.fix k) >>= fun _ => (fun r => (r.1, r.2, ())) <$> doneH up₁ x'.1 (pure ((), { x'.1.sim with
      base := { x'.1.sim.base with known := some (x'.1.sim.base.known.getD k) }, marks := some (x'.1.sim.marks.getD k') }, False)) := by
    simp only [first, sourced, hyb, map_bind, Functor.map_map]
  rw [Act, e', up_seq, plusReal, e, PMF.pure_map, PMF.pure_bind]
  refine upto_done (D := Grows' x'.1.sim.runs) (Upto.one (.inr ⟨rfl, ⟨{ c with known := ?_, marks := ?_, own := fun i n L q => ?_ }, ?_⟩, fun _ => id⟩))
  · show some (s.known.getD k) = _; rw [show s.known = _ from c.known]; cases x.known <;> rfl
  · show some (x'.1.sim.marks.getD k') = _; rw [c.marks]; cases x.known <;> rfl
  · obtain ⟨b₁, ⟨L₀, b₂, b₃⟩, z, b₄, b₅⟩ := c.own i n L q
    obtain ⟨k₀, hk⟩ := Option.isSome_iff_exists.1 (sane.run b₂).choose_spec.2.2.2.2.2
    exact ⟨b₁, ⟨L₀, b₂, b₃⟩, z, b₄, by rw [b₅]; simp only [Real.table, show s.known = some k₀ from hk, Option.getD_some]⟩
  · exact congrArg (·, U) e₁.symm

theorem act_draw (x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    ((parties X hashL).draw i x) ((first X M w).draw i x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, -⟩ := r
  refine upto_done (D := Grows' x'.1.sim.runs) ?_
  have kn : s.known.isSome = x.known.isSome := by rw [show s.known = _ from c.known]; cases x.known <;> rfl
  rw [lawWith_map, up_law]
  simp only [parties, plusReal, realHost, under, engine₀, kn]
  split_ifs
  · simp only [lawWith_map, lawWith_sample, lawWith_call, tape, PMF.map_comp]
    exact Upto.joint _ _ _ fun g _ => .inr ⟨rfl, ⟨{ c with
      stood := by show update s.stood i s.store = _; rw [show s.stood = _ from c.stood, show s.store = _ from c.store]; exact update_eq_self ..
      count := by show update s.count _ _ = _; rw [show s.count = _ from c.count]; rfl
      salt := by show update s.salt _ _ = _; rw [show s.salt = _ from c.salt]; rfl }, rfl⟩, fun _ => id⟩
  · simp only [lawWith_pure, PMF.pure_map]
    exact Upto.one (.inr ⟨rfl, ⟨c, rfl⟩, fun _ => id⟩)

theorem Sane.unused (h : Sane X M (s, T)) {g : G.Dg} (e : s.salt i = some g) : s.runs i (s.count i) = .unused := by
  obtain ⟨m, Γ, u, k, e₁, -⟩ := h
  have a : m.2.1.F.salt = s.salt := congrArg Real.salt e₁
  have b : m.2.1.F.count = s.count := congrArg Real.count e₁
  rw [← (congrArg Real.runs e₁ : realRun m Γ = s.runs), ← b]
  have := (k.base.salt i g (a ▸ e)).2.2.2.2.1
  show realRun m Γ i _ = _
  unfold realRun
  rw [this, (k.idle _ _ this).1]

theorem act_start (nm priv x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    ((parties X hashL).start i nm priv x) ((first X M w).start i nm priv x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, -, T₀, sane⟩ := r
  refine upto_done (D := Grows' x'.1.sim.runs) ?_
  rw [lawWith_map, up_law]
  replace c : Core w x x'.1.sim s a := c
  simp only [parties, plusReal, real_eq (c := .start i nm priv) (fun _ h => nomatch h) (fun _ h => nomatch h), engine]
  have none' : Before w (Grows' x'.1.sim.runs) (.pure ((none, x), T.tab, U))
      (.pure (((none : Option (ℕ × G.Request × G.Dg)), x'.1.sim, False), ((s, T), a), U)) := Upto.one (.inr ⟨rfl, ⟨c, rfl⟩, fun _ => id⟩)
  cases X.parse nm with
  | none => simpa only [onTape_pure, lawWith_pure, PMF.pure_map, Option.bind_none] using none'
  | some q =>
    dsimp only
    rw [c.memory, c.stood, c.salt]
    split_ifs with fits
    · have l := left_law (X := X) (E := E) (call (.name nm)) T U
      rw [via_call] at l
      simp only [bind_pure_comp, lawWith_map, l, onTape_map, PMF.map_comp]
      have free := Sane.unused sane (c.salt ▸ fits.2.1)
      have zero : s.store.at (some i) = 0 := by rw [c.store]; rfl
      refine Upto.joint _ _ _ fun z _ => .inr ⟨by simp [c.count], ⟨{ c with
        salt := rfl, memory := rfl, stood := rfl, out := fun j k => ?_, own := fun j k L e => ?_, base := fun j k L e e' => ?_,
        las := fun j k L e => ?_ }, rfl⟩, fun _ => id⟩
      · simp only [comp, put_eq]
        split_ifs with b
        · rw [c.out, b.1, b.2, free]; rfl
        · exact c.out j k
      · obtain ⟨b₁, ⟨L₀, b₂, b₃⟩, b₄⟩ := c.own j k L e
        have ne : ¬ (j = i ∧ k = s.count i) := fun b => by rw [b.1, b.2, free] at b₂; cases b₂
        simp only [comp, put_eq, ← c.count, if_neg ne]
        exact ⟨b₁, ⟨L₀, b₂, b₃⟩, b₄⟩
      · simp only [comp, put_eq, ← c.count] at e' ⊢
        split_ifs at e' ⊢
        · rw [← Option.some.inj e', zero]
        · exact c.base j k L e e'
      · simp only [comp, put_eq] at e
        split_ifs at e
        · rw [← Option.some.inj e]; exact zero
        · exact c.las j k L e
    · simpa only [onTape_pure, lawWith_pure, PMF.pure_map, Option.bind_none] using none'

theorem pads_eq (r g u x' t t') (h : Rel X M w x t x' t') (d : Dead u x') : (parties X (hashL (E := E))).pads i r g u x = (first X M w).pads i r g u x' := by
  obtain ⟨j, k, L, e, e₁, e₂⟩ := d
  obtain ⟨-, -, z, b, b'⟩ := h.1.1.own j k L e
  simp only [parties, first, sourced, hyb, Extra.Sim.table, ← e₂, b, Option.map_some, Option.getD_some, b', e₁, h.1.1.table]

end RobustTools.Proof.Batch.Engine
