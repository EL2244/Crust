import Common.Hops.Main
/-! # The boxes separate their games

For each box below a caller with a few calls tells the two games apart, or meets the bad event. So none of them bounds
two equal games, and its bound cannot be replaced by 0. The box `once` and the rare values of `Collides` have no control. Each caller is a classical program, so it meets `Gains.counted`. -/
noncomputable section
namespace Common.Hop.Witness
open Classical Function
open scoped ENNReal
set_option linter.unusedSimpArgs false

/-- Evaluates at the hidden name, calls the oracle at the name `false`, and says whether the answers agree. -/
def guessName : Caller (Keyed.Call.Reply (N := Bool) (fun _ : Unit => Bool) fun (_ : Unit) (_ : Unit) => True) := fun _ =>
  .ask (.eval () () trivial) fun y => .ask (.ask false ()) fun y' => .ret (y == y')
/-- With a name of one bit the answers agree with probability 3/4 if the name is drawn early and 1/2 if late. -/
def KeysDiffer : Prop := (Gains.counted 1).Bounds (· matches .ask ..) guessName ∧
  (Keyed.early _ fun _ => unif Bool).chance guessName = 3 / 4 ∧ (Keyed.late _ fun _ => unif Bool).chance guessName = 1 / 2

/-- Calls the oracle, has the point set anew, calls again, and says whether the answers agree. -/
def askTwice : Caller (Redraw.Call.Reply (X := Unit) (S := Unit) Bool) := fun _ =>
  .ask (.ask ()) fun y => .ask (.set (PMF.pure ([()], ()))) fun _ => .ask (.ask ()) fun y' => .ret (y == y')
/-- The answers always agree without reprogramming, and with probability 1/2 with it. -/
def RedrawsDiffer : Prop := (Gains.counted 2).Bounds (· matches .ask _) askTwice ∧
  (Redraw.game Bool false 1 1).chance askTwice = 1 ∧ (Redraw.game Bool true 1 1).chance askTwice = 1 / 2

/-- Calls at two points with one stem, and says whether the second parts agree. -/
def twoPoints : Caller fun _ : Bool => Unit × Bool := fun _ =>
  .ask false fun a => .ask true fun b => .ret (a.2 == b.2)
/-- With one value for the first part, the second parts always agree in world true, and with probability 1/2 else. -/
def FactorsDiffer : Prop := (Gains.counted 2).Bounds (fun _ => true) twoPoints ∧
  (factoring Unit (fun _ : Unit => Bool) (fun _ : Bool => ()) true).chance twoPoints = 1 ∧
  (factoring Unit (fun _ : Unit => Bool) (fun _ : Bool => ()) false).chance twoPoints = 1 / 2

/-- A game that answers each message by its oracle at that point. -/
def reader : Game Unit (fun _ : Bool => Bool) Bool :=
  box (V := fun _ : Bool => Bool) (fun _ => unif Bool) () (fun x u => (·, u) <$> call x) fun _ => True
def sendBoth : Caller fun _ : Bool => Bool := fun _ => .ask false fun _ => .ask true fun _ => .ret true
/-- The premises of `Collides` hold at `γ = 1/2` and two calls of the game's own, and the two values collide with
probability 1/2, which is the bound. -/
def CollisionOccurs : Prop := reader.Profile (fun _ => false) (fun _ => false) (fun _ => 0) ∧
  (Gains.counted 0).Bounds (fun _ => false) sendBoth ∧ Spread reader (fun _ => true) (fun _ y => y) (1 / 2) ∧
  reader.Own (fun _ => false) (onSide fun _ => true) sendBoth 2 ∧ (Gains.counted 0).collide 0 2 (1 / 2) = 1 / 2 ∧
  (reader.logged (fun _ => false) (fun _ => true) fun _ _ l => ¬ Apart (fun _ y => y) l).chance sendBoth = 1 / 2

/-- The probability that a caller who draws two bits wins the birthday game with room for `m` entries. -/
def drawTwice (m : ℕ) : ℝ := (birthday Bool m (1 / 2)).chance fun _ =>
  .ask (.inl (unif Bool)) fun _ => .ask (.inl (unif Bool)) fun _ => .ret true
/-- Two uniform bits are equal with probability 1/2, under the bound of 1. With room for one entry the game is never won. -/
def BirthdayOccurs : Prop := drawTwice 2 = 1 / 2 ∧ drawTwice 1 = 0

/-- Reads one place under the names `false` and `n`, and says whether the values agree. -/
def readAs (n : Bool) : Caller fun _ : Unit × Bool × Unit => Bool := fun _ =>
  .ask ((), false, ()) fun y => .ask ((), n, ()) fun y' => .ret (y == y')
/-- The game of `Rename` without its test. -/
def untested (byName : Bool) : Game Unit (fun _ : Unit × Bool × Unit => Bool) Bool :=
  box (Z := Unit × (Bool ⊕ Unit)) (V := fun _ => Bool) (fun _ => unif Bool) ([] : List (Unit × Bool × Unit))
    (fun c l => .ask (c.1, if byName then .inl c.2.1 else .inr c.2.2) fun y => .ret (y, c :: l)) fun _ => True
/-- A caller that keeps names and places matched wins both games, so the claim is not empty. One that gives a place two
names loses both by the test, and without the test it would tell them apart. -/
def RenamesNeedTest : Prop :=
  (∀ b, (Rename.game (Y := fun _ : Unit => Bool) (fun _ => unif Bool) b).chance (readAs false) = 1) ∧
  (∀ b, (Rename.game (Y := fun _ : Unit => Bool) (fun _ => unif Bool) b).chance (readAs true) = 0) ∧
  (untested false).chance (readAs true) = 1 ∧ (untested true).chance (readAs true) = 1 / 2

theorem counted {Q : Type} {R : Q → Type} (o : Q → Bool) (B : Caller R) (q : ℕ) (h : Law.Calls o (B ()) q) :
    (Gains.counted q).Bounds o B := (meets _ _ _ _ o).1 B q fun _ => h

theorem keysDiffer : KeysDiffer := by
  refine ⟨counted _ _ _ (by simp [guessName, Law.Calls]), ?_, ?_⟩
  · rw [Keyed.early, Moment.chance_box]
    simp [Moment.rest, guessName, Prog.serve, bind, Prog.bind, pure, lazy, Keyed.Cell.law, unif, PMF.bind_apply,
      tsum_fintype, update]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · rw [Keyed.late, Moment.chance_box]
    simp [Moment.rest, guessName, Prog.serve, bind, Prog.bind, pure, lazy, Keyed.Cell.law, unif, PMF.bind_apply,
      tsum_fintype, update]
theorem redrawsDiffer : RedrawsDiffer := by
  have c : ∀ x : Unit, ((PMF.pure ([()], ())).map fun z : List Unit × Unit => x ∈ z.1) True ≤ ENNReal.ofReal 1 :=
    fun x => (PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm
  have s (f : (Fin 1 → Bool) → ℝ≥0∞) : ∑ x, f x = f (fun _ => true) + f fun _ => false := by
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]; rfl
  refine ⟨counted _ _ _ (by simp [askTwice, Law.Calls]), ?_, ?_⟩ <;> rw [Redraw.game, Moment.chance_box] <;>
    simp only [Moment.rest, askTwice, Prog.serve, c]
  · simp [bind, Prog.bind, pure, call, Functor.map, lazy, unif, update]
  · simp [Redraw.write, bind, Prog.bind, pure, call, Functor.map, lazy, unif, PMF.bind_apply, tsum_fintype]
    erw [s, s]
    simp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
theorem factorsDiffer : FactorsDiffer := by
  refine ⟨counted _ _ _ (by simp [twoPoints, Law.Calls]), ?_, ?_⟩ <;> rw [factoring, Moment.chance_box] <;>
    simp [Moment.rest, twoPoints, SmallRange.factored, Prog.serve, bind, Prog.bind, pure, call, Functor.map, lazy, unif,
      PMF.bind_apply, tsum_fintype, update, Fintype.sum_prod_type]
theorem birthdayOccurs : BirthdayOccurs := by
  refine ⟨?_, ?_⟩ <;> rw [drawTwice, birthday, chance_on] <;>
    simp [play, Prog.serve, bind, Prog.bind, pure, lazy, unif, PMF.bind_apply, tsum_fintype,
      ENNReal.inv_mul_cancel]
theorem renamesNeedTest : RenamesNeedTest := by
  refine ⟨fun b => ?_, fun b => ?_, ?_, ?_⟩
  iterate 2
    cases b <;> rw [Rename.game, Moment.chance_box] <;>
      simp [Moment.rest, readAs, Rename.Matched, Prog.serve, bind, Prog.bind, pure, lazy, unif, update]
  all_goals
    rw [untested, Moment.chance_box]
    simp [Moment.rest, readAs, Prog.serve, bind, Prog.bind, pure, lazy, unif, PMF.bind_apply, tsum_fintype, update]
theorem collisionOccurs : CollisionOccurs := by
  refine ⟨fun _ _ h => by simp at h, counted _ _ _ (by simp [sendBoth, Law.Calls]), fun z z' (y' : Bool) _ _ _ => ?_,
    fun _ => ?_, by norm_num [Gains.counted], ?_⟩
  · show (unif Bool).toOuterMeasure {y'} ≤ _
    rw [PMF.toOuterMeasure_apply_singleton]
    simp [unif, ENNReal.ofReal_inv_of_pos]
  · simp [reader, box, Game.on, lower, Prog.via, sendBoth, Layer.Mine, Law.Spends, Law.Calls, pure, call, Functor.map,
      Prog.bind]
  · have e (a b : Bool) : ¬ Apart (V := fun _ : Bool => Bool) (fun _ y => y) [⟨true, b⟩, ⟨false, a⟩] ↔ a = b := by
      cases a <;> cases b <;> simp [Apart]
    rw [Game.logged, chance_on]
    change (lazy (V := fun _ : Bool => Bool) (fun _ => unif Bool) (.ask false fun a => .ask true fun b =>
      .ret (@decide (¬ Apart (V := fun _ : Bool => Bool) (fun _ y => y) [⟨true, b⟩, ⟨false, a⟩]) (propDecidable _)))
      (fun _ => none) true).toReal = _
    simp only [e]
    simp [lazy, unif, PMF.bind_apply, tsum_fintype, update]
end Common.Hop.Witness
