/-!
# Plans for sums of public multiples (executable definitions)

A sum `Σ k_j P_j` is computed from a list of steps: some doublings, then the addition of an odd
multiple of one of the points. The list may come from any planner; a check that its digits add up to
the scalars is all that the result rests on. There are two forms. `Plan` lists the steps from the
highest position down, with the doublings between them; no model of this note uses it. `PosStep` and
`checkSteps`, with positions and lowest first, are the form of the models. This file imports Lean core
only; the theorems are in `Steps.lean`.
-/
namespace NistP.Vartime

/-- `dbl` doublings, then the addition of `±(2 index + 1)` times the point number `point`. -/
structure Step where
  dbl : Nat
  point : Nat
  neg : Bool
  index : Nat
  deriving Repr, DecidableEq, Inhabited

def Step.digit (s : Step) : Int := if s.neg then -(2 * s.index + 1 : Nat) else (2 * s.index + 1 : Nat)

/-- The operand of `first` is the first value of the accumulator (its `dbl` is not used); `last`
doublings follow the last addition. -/
structure Plan where
  first : Step
  rest : List Step
  last : Nat
  deriving Repr, DecidableEq, Inhabited

/-- What a step adds to the coefficient of point `j`. -/
def Step.digitFor (s : Step) (j : Nat) : Int := if s.point = j then s.digit else 0

/-- The coefficient of point `j`, by running the plan on integers. -/
def Plan.coeff (pl : Plan) (j : Nat) : Int :=
  2 ^ pl.last * pl.rest.foldl (fun a s => 2 ^ s.dbl * a + s.digitFor j) (pl.first.digitFor j)

/-- All doublings of the plan: the position of the first step. -/
def Plan.top (pl : Plan) : Nat := (pl.rest.map (·.dbl)).sum + pl.last

/-- The digits of point `j` times two to the power of their positions, counted down from `pos`. -/
def positionSum (j : Nat) : (pos : Nat) → List Step → Int
  | _, [] => 0
  | pos, s :: r => s.digitFor j * 2 ^ (pos - s.dbl) + positionSum j (pos - s.dbl) r

/-- The coefficient of point `j`, by positions from the top position `T`. -/
def Plan.coeffAt (pl : Plan) (T j : Nat) : Int :=
  pl.first.digitFor j * 2 ^ T + positionSum j T pl.rest

/-- The step names one of the points and an entry of its table; `sizes` has the tables' sizes. -/
def Step.inTable (s : Step) (sizes : List Nat) : Bool := s.index < sizes.getD s.point 0

/-- The check: every operand is in its table, the doublings add up to `T`, and the digits of each
point add up to its scalar. -/
def Plan.check (pl : Plan) (T : Nat) (sizes : List Nat) (ks : List Int) : Bool :=
  sizes.length == ks.length && pl.first.inTable sizes && pl.rest.all (·.inTable sizes) &&
  pl.top == T && (List.range ks.length).all fun j => pl.coeffAt T j == ks.getD j 0

/-- `13 P₀ - 6 P₁ = 2^2 (3 P₀) - 2^1 (3 P₁) + P₀`. -/
example : Plan.check ⟨⟨0, 0, false, 1⟩, [⟨1, 1, true, 1⟩, ⟨1, 0, false, 0⟩], 0⟩ 2 [2, 2] [13, -6] := by
  decide
example : ¬ Plan.check ⟨⟨0, 0, false, 1⟩, [⟨1, 1, true, 1⟩, ⟨1, 0, false, 0⟩], 0⟩ 2 [2, 2] [13, 6] := by
  decide
example : ¬ Plan.check ⟨⟨0, 0, false, 1⟩, [⟨1, 1, true, 1⟩, ⟨1, 0, false, 0⟩], 0⟩ 2 [2, 1] [13, -6] := by
  decide

/-! ## Steps with positions, lowest first -/

/-- The addition of `±(2 index + 1) 2^pos` times the point of table number `table`. -/
structure PosStep where
  pos : Nat
  table : Nat
  index : Nat
  neg : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A step as a word: bits 0 to 15 the position, 16 to 23 the index, 24 the sign, 32 and 33 the
table. -/
def PosStep.ofWord (w : Nat) : PosStep :=
  ⟨w % 2 ^ 16, w >>> 32 % 4, w >>> 16 % 2 ^ 8, w.testBit 24⟩

def PosStep.digit (s : PosStep) : Int :=
  if s.neg then -(2 * s.index + 1 : Nat) else (2 * s.index + 1 : Nat)

/-- The integer by which the steps multiply the point of table `t`. -/
def tableValue (steps : List PosStep) (t : Nat) : Int :=
  (steps.map fun s => if s.table = t then s.digit * 2 ^ s.pos else 0).sum

/-- Positions do not fall. -/
def rising : List PosStep → Bool
  | a :: b :: r => a.pos ≤ b.pos && rising (b :: r)
  | _ => true

/-- The check on integers: positions do not fall, every index is within its table, and the digits of
each table add up to its scalar. `SlotCheck.lean` has the form on 64-bit words, which implies it. -/
def checkSteps (sizes : List Nat) (ks : List Int) (steps : List PosStep) : Bool :=
  sizes.length == ks.length && rising steps &&
  steps.all (fun s => s.index < sizes.getD s.table 0) &&
  (List.range ks.length).all fun t => tableValue steps t == ks.getD t 0

/-- The doublings between step `i + 1` and step `i`. -/
def stepGap (steps : List PosStep) (i : Nat) : Nat :=
  (steps.getD (i + 1) default).pos - (steps.getD i default).pos

example : checkSteps [2, 0, 2, 0] [13, 0, -6, 0] ([0x0, 0x201010001, 0x10002].map .ofWord) := by
  decide
example : ¬ checkSteps [2, 0, 2, 0] [13, 0, -6, 0] ([0x201010001, 0x0, 0x10002].map .ofWord) := by
  decide

end NistP.Vartime
