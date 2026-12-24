/-!
# Plans for tables of multiples (definitions)

A table of odd multiples `P, 3 P, 5 P, ..` is made by doublings, sums and differences with incomplete
formulas.  A plan names each step by the multiples that it takes; `TablePlan.check` decides that
every operand has been made before, that no step is exceptional for a point whose order is at least
a given bound, and that the wanted multiples come out.  The theorems are in `TableThm`.
-/
namespace NistP

/-- From `a P` (and `b P`) to `2 a P`, `(a + b) P`, `(a - b) P`. -/
inductive TStep where
  | dbl (a : Int)
  | add (a b : Int)
  | sub (a b : Int)
  deriving Repr, DecidableEq

def TStep.val : TStep → Int
  | .dbl a => 2 * a
  | .add a b => a + b
  | .sub a b => a - b

/-- The operands are among the multiples `known`. -/
def TStep.ready (known : List Int) : TStep → Bool
  | .dbl a => known.contains a
  | .add a b => known.contains a && known.contains b
  | .sub a b => known.contains a && known.contains b

/-- As integers the operands are not zero, equal or opposite, and everything is below `B`. -/
def TStep.small (B : Nat) : TStep → Bool
  | .dbl a => a != 0 && 2 * a.natAbs < B
  | .add a b => a != 0 && b != 0 && a != b && a != -b && a.natAbs + b.natAbs < B
  | .sub a b => a != 0 && b != 0 && a != b && a != -b && a.natAbs + b.natAbs < B

structure TablePlan where
  /-- the multiples that are given -/
  ins : List Int
  steps : List TStep
  /-- the multiples that are wanted -/
  outs : List Int
  deriving Repr

def checkSteps (B : Nat) (outs : List Int) (known : List Int) : List TStep → Bool
  | [] => outs.all known.contains
  | s :: ss => s.ready known && s.small B && checkSteps B outs (known ++ [s.val]) ss

/-- The plan is right for every point of order at least `B`. -/
def TablePlan.check (t : TablePlan) (B : Nat) : Bool := checkSteps B t.outs t.ins t.steps

/-- `c, 3 c, .., (2 m - 1) c`. -/
def oddMultiples (c : Int) (m : Nat) : List Int := (List.range m).map fun (i : Nat) => c * (2 * i + 1)

def TStep.scale (c : Int) : TStep → TStep
  | .dbl a => .dbl (c * a)
  | .add a b => .add (c * a) (c * b)
  | .sub a b => .sub (c * a) (c * b)

/-- The same plan for `c P`. -/
def TablePlan.scale (c : Int) (t : TablePlan) : TablePlan :=
  ⟨t.ins.map (c * ·), t.steps.map (TStep.scale c), t.outs.map (c * ·)⟩

/-- `a + b` and `a - b`, which share their denominator. -/
def conj (a b : Int) : List TStep := [.add a b, .sub a b]

/-- `a + b` and `a - b` for each `b` of a list. -/
def conjs (a : Int) (bs : List Int) : List TStep := bs.flatMap (conj a)

/-- `j` doublings from `a` on. -/
def dbls (a : Int) : Nat → List TStep
  | 0 => []
  | j + 1 => .dbl a :: dbls (2 * a) j

universe u

/-- The register that holds the multiple `a`. -/
def regOf {S : Type u} [Inhabited S] (known : List Int) (regs : List S) (a : Int) : S :=
  regs.getD (known.idxOf a) default

/-- Running the steps with given routines on representations of points; the result is the list of
multiples and the list of registers. -/
def runSteps {S : Type u} [Inhabited S] (dbl : S → S) (add sub : S → S → S) :
    List Int → List S → List TStep → List Int × List S
  | known, regs, [] => (known, regs)
  | known, regs, s :: ss =>
    let r := match s with
      | .dbl a => dbl (regOf known regs a)
      | .add a b => add (regOf known regs a) (regOf known regs b)
      | .sub a b => sub (regOf known regs a) (regOf known regs b)
    runSteps dbl add sub (known ++ [s.val]) (regs ++ [r]) ss

/-- The table that the plan makes from the registers `regs` of the given multiples. -/
def TablePlan.run {S : Type u} [Inhabited S] (t : TablePlan) (dbl : S → S) (add sub : S → S → S)
    (regs : List S) : List S :=
  let r := runSteps dbl add sub t.ins regs t.steps
  t.outs.map (regOf r.1 r.2)

end NistP
