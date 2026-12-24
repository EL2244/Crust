import NistP.Formulas.Slp
import NistP.Scalar.Schedule
/-!
# Rules about field elements that represent points

The statements that `NistP.Models.Link.Defs` keeps track of, and rules that derive new ones.  Lean's core only.
-/
namespace NistP.Link
open NistP.Sched

universe u v

/-- An integer combination of points. -/
abbrev PLin := Sched.Lin

/-- A statement about bits of the scalar, a point and field elements.  The numbers 0, 1, 2 are reserved:
two elements are equal, an element is not zero, the point is not zero. -/
structure Pat where
  rep : Nat
  bits : List Sel := []
  pt : PLin := []
  args : List Expr := []
  deriving Repr, DecidableEq, Inhabited

/-- The entry of a table of multiples of `base` that the teeth select, negated if the top tooth is `-`. -/
structure Look where
  tbl : Table
  base : PLin
  top : Sel
  low : List Sel
  deriving Repr, DecidableEq, Inhabited

/-- A rule: if the statements `pre` hold and no combination of points in `forbid` is zero, the statements `post` hold.
Field variables are numbered in this order: `nArg` arguments of the step, `nG` further elements of which `pre` speaks,
`nOut` results of the step, `nH` elements whose existence `post` asserts.  Point variables: `nPt` free ones, then one
for each look-up in `looks`.  Bits are `nBit` variables, or the bits of the recoded scalar if `abs`. -/
structure Spec where
  nArg : Nat
  nOut : Nat := 0
  nG : Nat := 0
  nH : Nat := 0
  nPt : Nat := 0
  nBit : Nat := 0
  abs : Bool := false
  looks : List Look := []
  pre : List Pat := []
  forbid : List PLin := []
  post : List Pat
  deriving Repr, DecidableEq, Inhabited

section Meaning
variable {A : Type u} [Add A] [Neg A] [Zero A] [SMul Int A]
variable {F : Type v} [Add F] [Sub F] [Neg F] [Mul F] [IntCast F]

/-- The meaning of the numbers of statements. -/
abbrev Interp (A : Type u) (F : Type v) := Nat → List Bool → A → List F → Prop

def Look.val (y : Nat) (P : List A) (l : Look) : A :=
  let s := l.top.eval y
  let e := l.tbl.entry (index y s l.low) • Lin.eval P l.base
  if s then e else -e

def Pat.Holds (I : Interp A F) (y : Nat) (P : List A) (env : List F) (f : Pat) : Prop :=
  I f.rep (f.bits.map (Sel.eval y)) (Lin.eval P f.pt) (f.args.map (Expr.eval env))

/-- The rule is right for steps whose arguments and results are related by `R`; `x` is the recoded scalar. -/
def Spec.Sound (I : Interp A F) (x : Nat) (sp : Spec) (R : List F → List F → Prop) : Prop :=
  ∀ (a g b : List F) (P : List A) (y : Nat), a.length = sp.nArg → g.length = sp.nG → b.length = sp.nOut →
    P.length = sp.nPt → (sp.abs = true → y = x) → R a b →
    (∀ f ∈ sp.pre, f.Holds I y (P ++ sp.looks.map (Look.val y P)) (a ++ g)) →
    (∀ l ∈ sp.forbid, Lin.eval (P ++ sp.looks.map (Look.val y P)) l ≠ 0) →
    ∃ h : List F, h.length = sp.nH ∧
      ∀ f ∈ sp.post, f.Holds I y (P ++ sp.looks.map (Look.val y P)) (a ++ g ++ b ++ h)

end Meaning

/-- A rule about the steps of stage `id`, or about a program. -/
inductive Rule where
  | real (id : Nat) (sp : Spec)
  | virt (prog : Slp) (sp : Spec)
  deriving Repr, Inhabited

/-- The program with no lines: a rule about it is a lemma. -/
def noProg : Slp := ⟨0, [], []⟩

end NistP.Link
