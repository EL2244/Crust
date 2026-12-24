import NistP.Formulas.Slp

/-!
# The number of multiplications of a program

`Slp.cost` counts multiplications of two values, squarings of values and multiplications of a value by a named constant.
Additions, multiplications by literal numbers, by masks, by 1/2 and by 1/3, and products of constants are free.
This file needs no library beyond Lean's core.
-/
namespace NistP

/-- What an input is: a value, a named constant such as `a` or `b`, or a mask, 1/2 or 1/3. -/
inductive Kind where
  | value | const | small
  deriving DecidableEq, Repr

/-- An expression is a value if it reads one, and otherwise a named constant if it reads one. -/
def Kind.join : Kind → Kind → Kind
  | .value, _ | _, .value => .value
  | .const, _ | _, .const => .const
  | .small, .small => .small

/-- The kind of an expression and its multiplications, squarings and multiplications by a constant;
`none` if it reads a variable that does not exist yet. `ks` holds the kinds of the variables. -/
def Expr.cost (ks : List Kind) : Expr → Option (Kind × Nat × Nat × Nat)
  | .var i => ks[i]?.map (·, 0, 0, 0)
  | .const _ => some (.small, 0, 0, 0)
  | .neg a | .smul _ a => a.cost ks
  | .sq a => (a.cost ks).map fun (k, m, s, c) => (k, m, if k = .value then s + 1 else s, c)
  | .add a b | .sub a b =>
    match a.cost ks, b.cost ks with
    | some (k, m, s, c), some (k', m', s', c') => some (k.join k', m + m', s + s', c + c')
    | _, _ => none
  | .mul a b =>
    match a.cost ks, b.cost ks with
    | some (.value, m, s, c), some (.value, m', s', c') => some (.value, m + m' + 1, s + s', c + c')
    | some (.value, m, s, c), some (.const, m', s', c') | some (.const, m, s, c), some (.value, m', s', c') =>
      some (.value, m + m', s + s', c + c' + 1)
    | some (k, m, s, c), some (k', m', s', c') => some (k.join k', m + m', s + s', c + c')
    | _, _ => none

/-- The sums over the lines. -/
def Slp.costLines (ks : List Kind) (m s c : Nat) : List Expr → Option (Nat × Nat × Nat)
  | [] => some (m, s, c)
  | e :: es =>
    match e.cost ks with
    | some (k, m', s', c') => costLines (ks ++ [k]) (m + m') (s + s') (c + c') es
    | none => none

/-- Multiplications, squarings and multiplications by a constant, for inputs of the given kinds (each with the number
of inputs in a row that have it); `none` if the program reads or returns a variable that does not exist. -/
def Slp.cost (p : Slp) (kinds : List (Kind × Nat)) : Option (Nat × Nat × Nat) :=
  let ks := kinds.flatMap fun (k, n) => List.replicate n k
  if ks.length = p.nIn ∧ p.outs.all (· < p.nIn + p.lines.length) then Slp.costLines ks 0 0 0 p.lines else none

/-- `a x^2 y / 2` with the inputs `x, y, a, 1/2`. -/
private def demo : Slp := ⟨4, [.sq (.var 0), .mul (.var 4) (.var 1), .mul (.var 2) (.var 5), .mul (.var 6) (.var 3)], [7]⟩
example : demo.cost [(.value, 2), (.const, 1), (.small, 1)] = some (1, 1, 1) := by decide
example : demo.cost [(.value, 4)] = some (3, 1, 0) := by decide
example : demo.cost [(.value, 3)] = none := by decide
example : ({ demo with lines := [.var 4] } : Slp).cost [(.value, 4)] = none := by decide

end NistP
