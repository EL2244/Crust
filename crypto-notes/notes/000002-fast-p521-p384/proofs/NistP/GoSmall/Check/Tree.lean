/-! # The calls that a Go function makes (part of the statements) -/
namespace NistP.GoSmall.Trace

inductive Arg where
  | int (i : Int) | const (n : Nat) | dat (h : Nat)
  | cell (a : Nat) | cells (a n : Nat) | tab (h off len : Nat) | items (n : Nat)      -- items: the next values are those of a list
  deriving DecidableEq, Repr, Inhabited

/-- A call of a primitive; its `count` results (what it writes through pointers, then what it returns) are the values from `first` on. -/
structure Call where
  name : String
  args : List Arg
  first : Nat
  count : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Tree where
  | ret (calls : List Call) (values : List Arg)
  | fork (calls : List Call) (h : Nat) (yes no : Tree)
  | more                                  -- not followed further
  deriving DecidableEq, Repr, Inhabited

/-- A primitive: the arguments through which it writes (it takes no input from there), and what it returns. -/
structure Prim where
  written : List Nat := []
  inPlace : Bool := false      -- these are inputs as well
  over : Option Nat := none    -- the argument that may be the one that is written; it overlaps no other
  result : String := ""        -- "", "dat", "table", or the argument "self" or "second"

end NistP.GoSmall.Trace
