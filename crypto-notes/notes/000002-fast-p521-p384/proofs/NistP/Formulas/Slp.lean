/-!
# Straight-line programs over a commutative ring

A program has `nIn` inputs, which are variables `0 .. nIn - 1`; line `i` defines variable
`nIn + i` from earlier ones; `outs` lists the variables that are results.
This file imports nothing.
-/
namespace NistP

universe u

inductive Expr where
  | var (i : Nat)
  | const (c : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | neg (a : Expr)
  | smul (c : Int) (a : Expr)
  | mul (a b : Expr)
  | sq (a : Expr)
  deriving Repr, DecidableEq, Inhabited

structure Slp where
  nIn : Nat
  lines : List Expr
  outs : List Nat
  deriving Repr, DecidableEq, Inhabited

variable {R : Type u} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

def Expr.eval (env : List R) : Expr → R
  | .var i => env.getD i ((0 : Int) : R)
  | .const c => (c : R)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => - a.eval env
  | .smul c a => (c : R) * a.eval env
  | .mul a b => a.eval env * b.eval env
  | .sq a => a.eval env * a.eval env

/-- All variables after the lines have run. -/
def Slp.runLines (env : List R) : List Expr → List R
  | [] => env
  | e :: es => Slp.runLines (env ++ [e.eval env]) es

/-- The results of the program on the given inputs. -/
def Slp.eval (s : Slp) (inp : List R) : List R :=
  let env := Slp.runLines inp s.lines
  s.outs.map fun i => env.getD i ((0 : Int) : R)

end NistP
