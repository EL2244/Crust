import RobustTools.Proof.BatchPlan
import RobustTools.Proof.LocksHosts
/-! The worlds between the parties and the layer. All run on the parties of the wider engine. A world counts as one once a call has met
a clash or an act has come out of turn. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G}

/-! ## Cores that name a goal -/

variable (E) in
/-- A core that reads of the tallies only who has committed and, at an opening, the honest sums. -/
structure GoalCore (Q : Type) (R : Q → Type) (τ : Type) where
  fix : (G.Program → G.Table) → E.Marks → τ → Prog Q R τ
  draw : G.H → τ → Prog Q R (Option G.Dg × τ)
  start : G.H → G.Name → G.Priv → τ → Prog Q R (Option (ℕ × G.Request × G.Dg) × τ)
  go : G.H → ℕ → τ → Prog Q R (G.Msg × τ)
  reply : G.H → ℕ → G.Str → τ → Prog Q R (Option (G.View × Option G.Msg) × τ)
  goal : (G.H → ℕ → Option (Course G)) → (last split : Prop) → G.H → ℕ → Bool → Course G → τ → Prog Q R (E.commits.Goal × τ)
  finish : G.H → ℕ → τ → Prog Q R τ
  result : G.H → ℕ → τ → Prog Q R (Option G.Result)
  shows : (G.H → ℕ → Option (Course G)) → (E.tallies.Key → Option E.tallies.Entry) → G.H → ℕ → Course G → τ → Prog Q R (Option E.Opened × τ)
  pads : G.H → ℕ → G.Dg → Course G → τ → Pads G
def GoalCore.core {Q τ : Type} {R : Q → Type} (X : G.Profile) (k : GoalCore E Q R τ) : E.Core Q R τ :=
  { k with
    entry m i n check u x := do
      let κ := tag check u.view
      let a := frame (E := E) X check u.req.prog u.view
      let y ← k.goal m.runs (m.tally.Others κ a.P i) (m.tally.Split κ a) i n check u x
      let d ← sample (unif E.tallies.Entry)
      pure ((y.1.entry a.rings (m.tally.Others κ a.P i) (m.tally.total κ a.P i) d, m.tally.Others κ a.P i ∧ y.1.Tight a.rings), y.2)
    shows m i n u x := k.shows m.runs (fun κ => m.tally.sum κ (u.view.rid, true)) i n u x }

/-! ## The layer with a flag for acts out of turn -/

variable (E) in
structure Hy where (sim : E.Sim) (flag odd : Prop)
def Hy.bad (s : Hy E) : Prop := s.flag ∨ s.odd
/-- All honest preparers run on the view. -/
def Whole (runs : G.H → ℕ → G.Mirror) (i : G.H) (P : G.Program) (v : G.View) : Prop :=
  AllIn runs P v.rid ∧ (∃ n c, runs i n = .live c ∧ c.view = v) ∧ v.len = P.last ∧
    ∀ j ∈ P.preparers \ G.corrupt, ∃ k c, runs j k = .live c ∧ c.view = v
/-- The test on the streams at a spoil. -/
def Gives (X : G.Profile) (y : G.Request) (rid : G.Dg) (T : G.Track) (car : G.Cars) (priv : G.H → Option G.Priv) (s : E.Sim) (t : G.Table) : Prop :=
  (∀ j v z m x, (j, v, z, m) ∈ s.said → v.rid = rid → priv j = some x →
    (rebuilt T car j ⟨y, v, 0, fun _ => none⟩ x).message t j E.entry z = m) ∧
  ∀ v ok, s.verdict rid = some (v, ok) → (ok ↔ ∀ c ∈ X.rings y.prog, testedOn (E := E) y.prog v (t, car) c = 0)
/-- The goal on a spoiled batch. -/
def spoiledGoal (X : G.Profile) (P : G.Program) (v : G.View) (s : E.Sim) : E.commits.Goal := fun c => (s.world v.rid).map fun w =>
  let t := s.offset X w.2.2 true P v c
  (s.shown v.rid).elim (t, (Ideal.span (Set.range (testedOn (E := E) P v (w.1, w.2.1) c))).toAddSubgroup)
    fun β => (t + s.blinded P v (w.1, w.2.1) β c, ⊥)
def unveilsH (X : G.Profile) (sums : E.tallies.Key → Option E.tallies.Entry) (u : Course G) (s : E.Sim) : PMF E.tallies.Blinds :=
  (s.shown u.view.rid).elim (given (unif E.tallies.Blinds) fun β => ∀ v ok w y, s.verdict u.view.rid = some (v, ok) →
    s.world v.rid = some w → sums (tag true v) = some y → ∀ c ∈ X.rings u.req.prog,
      y c = s.offset X w.2.2 true u.req.prog v c + s.blinded u.req.prog v (w.1, w.2.1) β c) .pure

section Core
variable {Q : Type} {R : Q → Type} (X : G.Profile) (M : G.Program → G.Matching) (up : (c : Plus G) → Prog Q R c.Ans)
  (redraw : (G.Table → Prop) → G.Program → E.Sim → Prog Q R G.Table)
/-- An act ends with a look. The third part of its result tells whether it came out of turn. -/
def doneH {α : Type} (s : Hy E) (p : Prog Q R (α × E.Sim × Prop)) : Prog Q R (α × Hy E) := do
  let r ← p
  let y ← fresh up (r.2.1, s.flag)
  pure (r.1, ⟨y.1, y.2, s.odd ∨ r.2.2⟩)
def spoilsH (X : G.Profile) (_M : G.Program → G.Matching) (up : (c : Plus G) → Prog Q R c.Ans)
    (redraw : (G.Table → Prop) → G.Program → E.Sim → Prog Q R G.Table) (y : G.Request) (rid : G.Dg) (T : G.Track) (s : E.Sim) : Prog Q R (E.Sim × Prop) :=
  if s.world rid ≠ none then pure (s, False) else do
    match ← up (.spoil y.prog rid) with
    | none => pure (s, True)
    | some (rest, car, priv) =>
      let t ← redraw (fun t => t.src rid = rest ∧ Gives X y rid T car priv s t) y.prog s
      pure ({ s with
        world := update s.world rid (some (t, car, T))
        runs := fun j n => s.runs j n <|> (copied (s.base.runs j n)).bind fun c =>
          if c.view.rid = rid then (priv j).map (rebuilt T car j c) else none }, False)
def closesH (i : G.H) (u : Course G) (s : E.Sim) : Prog Q R (E.commits.Goal × E.Sim × Prop) :=
  let P := u.req.prog
  let v := u.view
  if s.world v.rid ≠ none then pure (spoiledGoal X P v s, s, s.shown v.rid = none) else do
    match ← up (.track P v.rid) with
    | none => pure (fun _ => none, s, True)
    | some T =>
      let ok : Prop ← up (.probe i P v)
      let s' := { s with verdict := update s.verdict v.rid (some (v, ok)) }
      let odd := s.verdict v.rid ≠ none ∨ ¬ Whole s.base.runs i P v
      if ok then pure (fun c => some (s'.offset X T true P v c, ⊥), s', odd)
      else (fun r => (spoiledGoal X P v r.1, r.1, odd ∨ r.2)) <$> spoilsH X M up redraw u.req v.rid T s'
/-- The run that stands behind a course: its request and name, and its view while the batch is not spoiled. -/
def Behind (s : E.Sim) (i : G.H) (n : ℕ) (u : Course G) : Prop :=
  (∃ c ∈ copied (s.base.runs i n), c.req = u.req ∧ c.view.rid = u.view.rid ∧ (s.world u.view.rid = none → c.view = u.view)) ∧
  (s.world u.view.rid ≠ none → ∃ L ∈ s.runs i n, L.req = u.req ∧ L.view = u.view)
/-- The other honest preparers have closed on the view. -/
def Closed (runs : G.H → ℕ → Option (Course G)) (i : G.H) (u : Course G) : Prop :=
  ∀ l ∈ (u.req.prog.preparers \ G.corrupt).erase i, ∃ n u', runs l n = some u' ∧ u'.req = u.req ∧ u'.view = u.view ∧
    ∀ n' u'', runs l n' = some u'' → u''.view.rid = u.view.rid → n' = n
/-- Each party has one course on the name at most, and all have one request. -/
def Lone (runs : G.H → ℕ → Option (Course G)) (u : Course G) : Prop :=
  ∀ l n u', runs l n = some u' → u'.view.rid = u.view.rid → u'.req = u.req ∧ ∀ n' u'', runs l n' = some u'' → u''.view.rid = u.view.rid → n' = n
/-- The part of an opening that comes before the blinds. -/
def opensH (u : Course G) (s : E.Sim) : Prog Q R (E.Sim × Prop) := do
  let T ← up (.track u.req.prog u.view.rid)
  T.elim (pure (s, s.world u.view.rid = none)) fun T => spoilsH X M up redraw u.req u.view.rid T s
def shownH (runs : G.H → ℕ → Option (Course G)) (i : G.H) (n : ℕ) (u : Course G) (r : E.Sim × Prop) (β : E.tallies.Blinds) : Option E.Opened × E.Sim × Prop :=
  ((r.1.runs i n).map fun L => opened L (r.1.table u.req.prog u.view.rid) (Setting.pick β (r.1.bare.2 u.view.rid)) i,
    { r.1 with shown := update r.1.shown u.view.rid (some β) }, r.2 ∨ ¬ Behind r.1 i n u ∨ ¬ Lone runs u)
def hyb : GoalCore E Q R (Hy E) :=
  let hash (z : G.Hash) : Prog Q R (Setting.Hash.Ans G z) := up (.hash z)
  { fix k k' s := do
      let _ ← up (.fix k)
      (·.2) <$> doneH up s (pure ((), { s.sim with
        base := { s.sim.base with known := some (s.sim.base.known.getD k) }, marks := some (s.sim.marks.getD k') }, False))
    draw i s := doneH up s ((·, s.sim, False) <$> up (.draw i))
    start i x priv s := doneH up s ((·, s.sim, False) <$> up (.start i x priv))
    go i n s := doneH up s <| match s.sim.runs i n, s.sim.base.runs i n with
      | some L, _ => (fun o => (o.1.getD 0, { s.sim with runs := Setting.put s.sim.runs i n (some o.2) }, False)) <$>
          (speaks (E := E) X L (s.sim.table L.req.prog L.view.rid) i).via hash
      | none, .joining c => if s.sim.world c.view.rid ≠ none then pure (0, s.sim, True) else do
        let o ← up (.enter i n)
        ((o.bind (·.2)).getD 0, ·, o = none) <$> keep up i s.sim o c.req.prog
      | _, _ => pure (0, s.sim, True)
    reply i n e s := doneH up s <| match s.sim.runs i n, s.sim.base.runs i n with
      | some L, _ => (fun o => (o.1, { s.sim with runs := Setting.put s.sim.runs i n (some o.2) }, ¬ L.view.len < L.req.prog.last)) <$>
          (hears (E := E) X L (s.sim.table L.req.prog L.view.rid) i e).via hash
      | none, .live c => if s.sim.world c.view.rid ≠ none then pure (none, s.sim, True) else do
        let o ← up (.hear i n e)
        (o, ·, ¬ c.view.len < c.req.prog.last) <$> keep up i s.sim o c.req.prog
      | _, _ => pure (none, s.sim, True)
    goal runs last split i n check u s := doneH up s <|
      (fun r => (r.1, r.2.1, r.2.2 ∨ split ∨ ¬ Behind s.sim i n u ∨ (check ∧ last ∧ ¬ Closed runs i u))) <$>
        if check ∧ last then closesH X M up redraw i u s.sim else pure (fun c => some (s.sim.joined X u.req.prog u.view c, ⊥), s.sim, False)
    finish i n s := (·.2) <$> doneH up s (match s.sim.base.runs i n with
      | .live c => if s.sim.world c.view.rid = none ∧ s.sim.verdict c.view.rid = some (c.view, True) then
          (·, s.sim, ¬ c.view.len = c.req.prog.last) <$> up (.finish i n) else pure ((), s.sim, True)
      | _ => pure ((), s.sim, True))
    result i n _ := up (.result i n)
    shows runs sums i n u s := doneH up s do
      let r ← opensH X M up redraw u s.sim
      shownH runs i n u r <$> sample (unveilsH X sums u r.1)
    pads i r g u s := padsOf (s.sim.table u.req.prog u.view.rid) i r g }

/-! ## Entries from a source -/

/-- What the sender adds to its entry, on the streams of the parties. -/
def ownOf (s : E.Sim) (real : G.Real) (i : G.H) (n : ℕ) (check : Bool) (u : Course G) : E.tallies.Own :=
  let P := u.req.prog
  ((s.runs i n <|> living (real.runs i n)).map fun L =>
    let W := L.world (real.table P)
    ⟨entryOf X check P u.view W s.bare i, fun c a => if check then ∑ b, weights (G.ring c).pts (G.ring c).slot P.preparers (some i) b *
      ((G.ring c).pts.phi ((G.ring c).slot b) G.plus.1 ((G.ring c).pts.x i) * P.tested c (some i) W u.view.seen a b) else 0⟩).getD ⟨0, 0⟩
variable (peek : Prog Q R G.Real) {τ : Type} (source : (x : E.tallies.Ask) → τ → PMF (x.Ans × τ))
/-- The streams of the parties, in place of a draw. -/
def truly : (G.Table → Prop) → G.Program → E.Sim → Prog Q R G.Table := fun _ P _ => (·.table P) <$> peek
/-- The same acts, with entries and blinds from a source. -/
def sourced : E.Core Q R (Hy E × τ) :=
  let k := hyb X M up (truly peek)
  let beside {α : Type} (x : τ) (p : Prog Q R (α × Hy E)) : Prog Q R (α × Hy E × τ) := (fun r => (r.1, r.2, x)) <$> p
  { fix a b s := (·, s.2) <$> k.fix a b s.1
    draw i s := beside s.2 (k.draw i s.1)
    start i x priv s := beside s.2 (k.start i x priv s.1)
    go i n s := beside s.2 (k.go i n s.1)
    reply i n e s := beside s.2 (k.reply i n e s.1)
    entry m i n check u s := do
      let κ := tag check u.view
      let a := frame (E := E) X check u.req.prog u.view
      let y ← k.goal m.runs (m.tally.Others κ a.P i) (m.tally.Split κ a) i n check u s.1
      let real ← peek
      let r ← sample (source (.enter κ i a (ownOf X y.2.sim real i n check u)) s.2)
      pure ((r.1, True), y.2, r.2)
    finish i n s := (·, s.2) <$> k.finish i n s.1
    result i n s := k.result i n s.1
    shows m i n u s := do
      let r ← opensH X M up (truly peek) u s.1.sim
      let β ← sample (source (.open (u.view.rid, true)) s.2)
      beside β.2 (doneH up s.1 (pure (shownH m.runs i n u r β.1)))
    pads i r g u s := k.pads i r g u s.1 }
end Core
/-- The draw of the simulator. -/
def drawn {Q : Type} {R : Q → Type} : (G.Table → Prop) → G.Program → E.Sim → Prog Q R G.Table := fun test P s =>
  (·.mix (s.base.table P)) <$> sample (given (unif G.Table) fun u => test (u.mix (s.base.table P)))

/-! ## Worlds -/

variable (E) in
/-- The calls of a core: the wider engine, a look at the state of its parties, and the hashes for tallies and locks. -/
abbrev Ask₁ := (Plus G ⊕ Unit) ⊕ E.Hash
variable (E) in
abbrev Ans₁ : Ask₁ E → Type := Two (Two Plus.Ans fun _ => G.Real) fun _ => G.Dg
def up₁ (c : Plus G) : Prog (Ask₁ E) (Ans₁ E) c.Ans := call (R := Ans₁ E) (.inl (.inl c))
def peek₁ : Prog (Ask₁ E) (Ans₁ E) G.Real := call (R := Ans₁ E) (.inl (.inr ()))
def hash₁ (z : E.Hash) : Prog (Ask₁ E) (Ans₁ E) G.Dg := call (R := Ans₁ E) (.inr z)
variable (G) in
abbrev RS := (G.Real × Tape G) × Aux G
variable (X : G.Profile) (M : G.Program → G.Matching)
def peeked (y₀ : G.Entry) : (c : Plus G ⊕ Unit) → RS G → PMF (Two Plus.Ans (fun _ => G.Real) c × RS G)
  | .inl c, s => plusReal y₀ X M c s
  | .inr _, s => .pure (s.1.1, s)
variable (E) in
abbrev Tb₁ := Tab fun _ : E.Hash => G.Dg
def below : (c : Ask₁ E) → RS G × Tb₁ E → PMF (Ans₁ E c × RS G × Tb₁ E) :=
  Lock.beside (peeked X M E.entry) (ro fun _ : E.Hash => unif G.Dg)
def hostOf {τ : Type} (core : E.Core (Ask₁ E) (Ans₁ E) τ) (strict : Prop) :
    (c : E.Call) → (E.Mem × τ) × RS G × Tb₁ E → PMF (Call.Ans E c × (E.Mem × τ) × RS G × Tb₁ E) :=
  under (below X M) (Extra.front X (fun z => up₁ (.hash z)) hash₁ core strict)
/-- The value of a world: one on states that `bad` marks, and else the test of the result. -/
def worth₁ {τ α : Type} (core : E.Core (Ask₁ E) (Ans₁ E) τ) (strict : Prop) (x : τ) (bad : τ → Prop) (A : Prog E.Call (Call.Ans E) α)
    (g : α → ℝ≥0∞) : ℝ≥0∞ := mean (unif G.Table) fun t =>
  mean (lawWith (hostOf X M core strict) A ((.start, x), ((realFirst t, Tape.first), .start), fun _ => none))
    fun r => if bad r.2.1.2 then 1 else g r.1
def hyFirst (E : Extra G) : Hy E := ⟨simFirst E, False, False⟩
def tableLaw {H : Type} [Fintype H] {f : ℕ} (T : Tallying H f) : PMF T.Table := unif T.Table
/-- True entries. -/
def world₁ {α : Type} (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) : ℝ≥0∞ := mean (tableLaw E.tallies) fun w =>
  worth₁ X M (sourced X M up₁ peek₁ fun x (_ : Unit) => .pure (Tallying.real w x, ())) False (hyFirst E, ()) (·.1.bad) A g
/-- Goals from values, on the streams of the parties. -/
def world₃ (strict : Prop) {α : Type} (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  worth₁ X M ((hyb X M up₁ (truly peek₁)).core X) strict (hyFirst E) Hy.bad A g
/-- Streams that are drawn again at a spoil. -/
def world₄ {α : Type} (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  worth₁ X M ((hyb X M up₁ drawn).core X) True (hyFirst E) Hy.bad A g

/-- A claim on all settings, callers and tests. -/
def ForAll (p : ∀ (G : Setting) [G.Chosen] (E : Extra G) (_ : G.Profile) (_ : G.Program → G.Matching) (α : Type),
    Prog E.Call (Call.Ans E) α → (α → ℝ≥0∞) → Prop) : Prop :=
  ∀ (G : Setting) [G.Chosen] (E : Extra G) (X : G.Profile) (M : G.Program → G.Matching), Fine E X M →
    ∀ (α : Type) (A : Prog E.Call (Call.Ans E) α) (g : α → ℝ≥0∞), (∀ a, g a ≤ 1) → p G E X M α A g
def HopEngine : Prop := ForAll fun _ _ E X M _ A g => mean (E.real X A) g ≤ world₁ X M A g
def HopValues : Prop := ForAll fun _ _ _ X M _ A g => world₁ X M A g ≤ world₃ X M False A g
def HopStrict : Prop := ForAll fun _ _ E X M _ A g => ∀ N : Extra.Counts, N.Bound A → world₃ X M False A g ≤ world₃ X M True A g +
  (E.commits.bound ⟨N.leaves, N.tops, N.starts + N.replies, N.roots, N.lists⟩ + E.locks.bound N.latches N.readies)
def HopCells : Prop := ForAll fun _ _ _ X M _ A g => world₃ X M True A g ≤ world₄ X M A g
def HopTurns : Prop := ForAll fun _ _ E X M _ A g =>
  world₄ X M A g ≤ mean (runReal E.entry X M (layered X M A)) fun r => if r.1.2 then 1 else g r.1.1

theorem toLayer_of (h₁ : HopEngine) (h₂ : HopValues) (h₃ : HopStrict) (h₄ : HopCells) (h₅ : HopTurns) : ToLayer :=
  fun G _ E X M ok α A N hN g hg => (h₁ G E X M ok α A g hg).trans <| (h₂ G E X M ok α A g hg).trans <|
    (h₃ G E X M ok α A g hg N hN).trans <| add_le_add ((h₄ G E X M ok α A g hg).trans (h₅ G E X M ok α A g hg)) le_rfl

end RobustTools.Proof.Batch
