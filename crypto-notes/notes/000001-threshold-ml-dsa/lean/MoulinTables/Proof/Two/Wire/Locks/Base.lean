import MoulinTables.Proof.Two.Wire.Locks.Defs

/-! # The second host under a function in place of the kept tables, and boards joined with it -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α β : Type}

/-! ## Values under `ω` -/
def cell (c : Slot R) : Code R c.Val := call (R := Slot.Val) c
def hid (a : Name) : Hidden R := (ω (.keys a), ω (.deltas (R.batch a)))
def secs : Label p → Secrets R
  | .commit a => (0, fun _ => hid ω a) | .list _ => 0 | .step v => (ω (.coinKeys v.list.coin), fun i => hid ω (attemptAt v i))
/-- The true value of a key. -/
def val : (c : Key p) → c.Val R
  | .gate n j => (ω (.coinKeys n) j).1
  | .seed a g b => (ω (.keys a) g).1.1 + if b then (ω (.keys a) g).1.2 else 0
  | .tie a j b => (ω (.keys a) (star R C' a j)).2.2.1 j b
  | .label a g i x => fun e => (ω (.keys a) g).2.1 i e + x * ω (.deltas (R.batch a)) g i e
  | .exit a g d => (ω (.keys a) g).2.2.2.exit d
  | .turn a g t => (ω (.keys a) g).2.2.2.2.2 t
def Side.bunchAt (S : Side R) (a : Name) (j : p.Party) (b : Bool) : Bunch R := ((S.named a).getD {}).bunch C C' (hid ω a) a j b
/-- The true point of a spot. -/
def Side.pointAt (S : Side R) : Spot p → Hash R
  | .body v i j => .body v i j (val C' ω (.gate v.list.coin j), (List.range i).map fun n => S.bunchAt C C' ω (attemptAt v n) j false)
  | .lock v i j => .lock v i j (S.bunchAt C C' ω (attemptAt v i) j true)
  | .first a g i x => .first a g i x (val C' ω (.label a g i x)) | .last a g d => .last a g d (val C' ω (.exit a g d))
  | .row a g t k => .row a g t k (val C' ω (.turn a g t)) | .bundle a g b => .bundle a g b (val C' ω (.seed a g b))
/-- The stream of a spot. -/
def spotC : (y : Spot p) → Code R (y.Val R)
  | .body v i j => do pure (← cell (.terms v i j), ← cell (.point v i j))
  | y => cell (.spot y)
/-- Some guess in the log is true. -/
def Bad (l : List (Guess R)) : Prop := ∃ g ∈ l, val C' ω g.1 = g.2

@[simp] theorem fix_pure (a : α) : fix ω (pure a : Wide R α) = pure a := rfl
@[simp] theorem fix_bind (x : Wide R α) (f : α → Wide R β) : fix ω (x >>= f) = fix ω x >>= fun a => fix ω (f a) := via_bind _ _ _
@[simp] theorem fix_map (x : Wide R α) (f : α → β) : fix ω (f <$> x) = f <$> fix ω x := via_map _ _ _
@[simp] theorem fix_look (z : Table R) : fix ω (look z : Wide R _) = pure (ω z) := via_call _ _
@[simp] theorem fix_slot (c : Slot R) : fix ω (slot c) = cell c := via_call _ _
@[simp] theorem fix_hidden (a : Name) : fix ω (hidden a : Wide R _) = pure (hid ω a) := by simp only [hidden, fix_bind, fix_look, pure_bind]; rfl
@[simp] theorem fix_read (c : Key p) : fix ω (c.read C') = pure (val C' ω c) := by
  cases c <;> simp only [Key.read, fix_map, fix_look, fix_hidden, map_pure] <;> rfl
@[simp] theorem fix_spot (y : Spot p) : fix ω (readSpot y) = spotC y := by
  cases y <;> rfl
@[simp] theorem fix_bunch (S : Side R) (a j b) : fix ω (S.bunch C C' a j b) = pure (S.bunchAt C C' ω a j b) := by
  simp only [Side.bunch, fix_map, fix_hidden, map_pure]; rfl
theorem fix_mapM {ι : Type} (l : List ι) (f : ι → Wide R α) (g : ι → α) (h : ∀ i, fix ω (f i) = pure (g i)) : fix ω (l.mapM f) = pure (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, fix_bind, h, ih, pure_bind, fix_pure, List.map_cons]
theorem fix_point (S : Side R) (y : Spot p) : ∃ f, fix ω (S.point C C' y) = pure ⟨S.pointAt C C' ω y, f⟩ := by
  cases y
  case body v i j =>
    exact ⟨id, by simp only [Side.point, fix_bind, fix_read, pure_bind, fix_mapM ω _ _ _ fun n => fix_bunch C C' ω S (attemptAt v n) j false, fix_pure]; rfl⟩
  all_goals exact ⟨id, by simp only [Side.point, fix_map, fix_read, fix_bunch, map_pure]; rfl⟩
theorem fix_anyTrue (l : List (Guess R)) : fix ω (anyTrue C' l) = pure (Bad C' ω l) := by
  induction l with
  | nil => rw [show Bad C' ω [] = False by simp [Bad]]; rfl
  | cons g l ih => simp only [anyTrue, fix_bind, fix_map, fix_read, map_pure, pure_bind, ih, fix_pure]; exact congrArg pure (by simp [Bad])

/-! ## The second host on cells -/
def Side.name (S : Side R) (a : Name) (m : Named R) : Side R := { S with named := update S.named a (some ((S.named a).getD m)) }
def Side.open (S : Side R) (U : Set (Key p)) : Side R := { S with opened := S.opened ∪ {c ∈ U | S.Knows c} }
def ownC (S : Side R) (y : Spot p) : Code R (y.Val R) := if S.Ready y then spotC y else pure y.zero
/-- A call of `Hash`. -/
def hashC (z : Hash R) (S : Side R) : Code R (z.Val × Side R) := if (spotOf z).Mine R C' ∧ Shaped z then
    match (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
    | some g => (·, { S with log := g :: S.log }) <$> cell (.plain z)
    | none => (·, S) <$> if S.pointAt C C' ω (spotOf z) = z then uncast z <$> spotC (spotOf z) else cell (.plain z)
  else (·, S) <$> cell (.plain z)
/-- A showing. -/
def testC (a : Name) (j : p.Party) (k : Bunch R) (S : Side R) : Prop × Side R :=
  if tieKey R C' a j true ∉ S.opened then (False, { S with log := tieGuess C' a j true k :: S.log })
  else (S.named a ≠ none ∧ k = S.bunchAt C C' ω a j true, S)
def hostC : (x : Op R) → Side R → Code R (x.Val × Side R)
  | .kept z, S => pure (ω z, S)
  | .rows a g, S => (·, S) <$> cell (.rows a g)
  | .tables a g, S => (·, S) <$> cell (.tables a g)
  | .name a m, S => pure ((), S.name a m)
  | .open U, S => pure ((), S.open U)
  | .own y, S => (·, S) <$> ownC S y
  | .hash z, S => hashC C C' ω z S
  | .test a j k, S => pure (testC C C' ω a j k S)
theorem fix_host (x : Op R) (S : Side R) : fix ω (host C C' true x S) = hostC C C' ω x S := by
  cases x with
  | kept z => simp only [host, hostC, fix_map, fix_look, map_pure]
  | rows a g | tables a g => rfl
  | name a m | «open» U => rfl
  | own y => simp only [host, hostC, ownC, fix_map, if_true]; split_ifs <;> simp only [fix_spot, fix_pure]
  | hash z =>
    simp only [host, hostC, hashC, true_and]
    by_cases c : (spotOf z).Mine R C' ∧ Shaped z
    · rw [if_pos c, if_pos c]
      generalize (guesses C' z).find? (fun g => decide (g.1 ∉ S.opened)) = o
      rcases o with _ | g
      · obtain ⟨f, hf⟩ := fix_point C C' ω S (spotOf z)
        simp only [fix_bind, hf, pure_bind, fix_map]
        split_ifs
        · rw [fix_map, fix_spot]
        · rfl
      · rfl
    · rw [if_neg c, if_neg c]; rfl
  | test a j k =>
    simp only [host, hostC, testC, true_and]
    split_ifs <;> simp only [fix_pure, fix_map, fix_bunch, map_pure]

/-! ## Hosts of the board's calls on cells -/
variable (R) in
/-- A host on cells with its first state, its flag and its log. -/
structure Rig where
  σ : Type
  run : (x : Post R) → σ → Code R (x.Reply × σ)
  start : σ
  broken : σ → Prop
  log : σ → List (Guess R)
namespace Rig
variable {C C' ω}
def law (a : Rig R) (D : Env R) : PMF (Prop × a.σ × Cells R) := lawWith (under (ro Slot.law) a.run) D (a.start, fun _ => none)
def win (a : Rig R) (D : Env R) : ℝ≥0∞ := mean (a.law D) fun r => ind (r.1 ∨ a.broken r.2.1)
variable (C' ω) in
def lose (a : Rig R) (D : Env R) : ℝ≥0∞ := mean (a.law D) fun r => ind (Bad C' ω (a.log r.2.1))
variable (C' ω) in
def Le (a b : Rig R) : Prop := ∀ D, a.win D ≤ b.win D ∧ a.lose C' ω D ≤ b.lose C' ω D
theorem Le.trans {a b c : Rig R} (h : a.Le C' ω b) (h' : b.Le C' ω c) : a.Le C' ω c := fun D => ⟨(h D).1.trans (h' D).1, (h D).2.trans (h' D).2⟩
/-- A simulation with equal replies, flags and logs. -/
theorem le_of_sim {a b : Rig R} {Rel : a.σ × Cells R → b.σ × Cells R → Prop}
    (sim : MoulinCores.Sim Rel (under (ro Slot.law) a.run) (under (ro Slot.law) b.run)) (start : Rel (a.start, fun _ => none) (b.start, fun _ => none))
    (same : ∀ s t, Rel s t → (a.broken s.1 → b.broken t.1) ∧ a.log s.1 = b.log t.1) : a.Le C' ω b := fun D => by
  have c := sim.run D start
  constructor
  · simpa [win, law] using c (fun r => ind (r.1 ∨ a.broken r.2.1)) (fun r => ind (r.1 ∨ b.broken r.2.1)) (fun _ => ind_le_one _) fun r r' e => by
      rw [← e.1]; exact ind_mono (Or.imp_right (same _ _ e.2).1)
  · simpa [lose, law] using c (fun r => ind (Bad C' ω (a.log r.2.1))) (fun r => ind (Bad C' ω (b.log r.2.1))) (fun _ => ind_le_one _) fun r r' e => by
      rw [(same _ _ e.2).2]
/-- Steps that differ in ignored reads. -/
theorem le_of_blur (a : Rig R) (k : (x : Post R) → a.σ → Code R (x.Reply × a.σ)) (e : ∀ x s, Blur Slot.law (a.run x s) (k x s)) :
    a.Le C' ω { a with run := k } ∧ Le C' ω { a with run := k } a := by
  have key (D : Env R) (φ : Prop × a.σ → Prop) : mean (a.law D) (fun r => ind (φ (r.1, r.2.1))) =
      mean (law { a with run := k } D) fun r => ind (φ (r.1, r.2.1)) := by
    have := blur_test (ν := Slot.law) e D a.start (fun _ => none) fun r => pure (φ r)
    have z (b : Prop) (T : Cells R) : lazy Slot.law (pure b : Code R Prop) T True = ind b := by rw [← mean_ind_true]; exact mean_pure _ _
    simp only [z] at this; exact this
  exact ⟨fun D => ⟨(key D fun r => r.1 ∨ a.broken r.2).le, (key D fun r => Bad C' ω (a.log r.2)).le⟩,
    fun D => ⟨(key D fun r => r.1 ∨ a.broken r.2).ge, (key D fun r => Bad C' ω (a.log r.2)).ge⟩⟩
end Rig
/-- A board with the second host. -/
def full (g : Stage) (x : Post R) (s : Board R × Side R) : Code R (x.Reply × Board R × Side R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (mix C C' g x s.1).serve (hostC C C' ω) s.2
abbrev rig (g : Stage) : Rig R := ⟨Board R × Side R, full C C' ω g, ({}, {}), (·.1.broken), (·.2.log)⟩
theorem fix_around (g : Stage) (D : Env R) : fix ω ((around C C' g D).serve (host C C' true) {}) =
    (fun r => (r.1 ∨ r.2.1.broken, r.2.2)) <$> D.serve (full C C' ω g) ({}, {}) := by
  have : fix ω ((around C C' g D).serve (host C C' true) {}) = (around C C' g D).serve (fun x s => fix ω (host C C' true x s)) {} := via_serve ..
  rw [this, show (fun x s => fix ω (host C C' true x s)) = hostC C C' ω from funext₂ (fix_host C C' ω), around, serve_map, serve_serve_pair,
    Functor.map_map]
  rfl
theorem odds_winning (g : Stage) (D : Env R) : odds ω (winning C C' true (around C C' g D)) = (rig C C' ω g).win D := by
  rw [odds, winning, fix_map, fix_around, Functor.map_map, Blur.lazy_ro, lawWith_map, ← mean_ind_true, mean_map, mean_map, mean_lawWith_serve]
  rfl
theorem odds_losing (g : Stage) (D : Env R) : odds ω (losing C C' (around C C' g D)) = (rig C C' ω g).lose C' ω D := by
  simp only [odds, losing, fix_bind, fix_anyTrue, fix_around]
  rw [← map_eq_pure_bind, Functor.map_map, Blur.lazy_ro, lawWith_map, ← mean_ind_true, mean_map, mean_map, mean_lawWith_serve]
  rfl
theorem moves_of {g g' : Stage} (h : ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (ω : Kept R), Fine (R := R) C C' ε →
    (rig C C' ω g).Le C' ω (rig C C' ω g')) : Moves g g' := fun p R C C' ε ω D F => by
  rw [odds_winning, odds_winning, odds_losing, odds_losing]; exact h p R C C' ε ω F D

end MoulinTables.Two.Wire.Locks
