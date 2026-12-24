import Lang.Base
/-! Syntax of the language. Variables and arrays of a procedure are numbered; names, widths of variables and labels serve the
printers and the type check, not the semantics. -/
namespace Threshold.Lang

/-- Unsigned words. -/
inductive W | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr, Inhabited
def W.bits : W → Nat | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64
def W.lim : W → Nat | .u8 => 2 ^ 8 | .u16 => 2 ^ 16 | .u32 => 2 ^ 32 | .u64 => 2 ^ 64

/-- add, sub, mul, shl are exact (a result out of range is a fault); wadd, wsub, wmul, wshl work modulo 2^w; mulhi is the
upper half of the product; comparisons give 0 or 1. -/
inductive Op
  | add | sub | mul | shl | wadd | wsub | wmul | wshl | mulhi | and | or | xor | shr | rotl | div | mod | lt | le | eq | ne
  deriving DecidableEq, Repr, Inhabited

/-- A constant array. -/
structure Table where
  name : String
  w : W
  data : Array Nat

inductive Expr
  | lit (n : Nat)
  | var (x : Nat)
  /-- the length of array a -/
  | len (a : Nat)
  | get (a : Nat) (i : Expr)
  | tab (T : Table) (i : Expr)
  | bin (op : Op) (w : W) (a b : Expr)
  /-- a if c = 1, b if c = 0, without a branch -/
  | sel (c a b : Expr)
  /-- the value modulo 2^w -/
  | low (w : W) (e : Expr)
  /-- the same value as a shorter word (a fault if it does not fit) -/
  | fit (w : W) (e : Expr)
  deriving Inhabited

/-- The len entries of array a from off on. -/
structure Slice where
  a : Nat
  off : Expr
  len : Expr

/-- Public, secret, or as the data of the call. -/
inductive Lab | pub | any | sec
  deriving DecidableEq, Repr, Inhabited

structure Var where
  name : String
  w : W
  lab : Lab

/-- An array parameter (size none: any length; out: written back) or a local array. -/
structure Arr where
  name : String
  w : W
  lab : Lab
  size : Option Nat
  out : Bool

/-- The first nargs variables are parameters. Local arrays are numbered after the array parameters and start as zeros. -/
structure Head where
  name : String
  nargs : Nat
  vars : List Var
  params : List Arr
  locals : List Arr

inductive Stmt
  | skip
  | seq (a b : Stmt)
  | set (x : Nat) (e : Expr)
  | put (a : Nat) (i e : Expr)
  | ite (c : Expr) (a b : Stmt)
  | for (i : Nat) (lo hi : Expr) (body : Stmt)
  /-- the callee stands in the call, so there is no recursion; its result res goes to x -/
  | call (h : Head) (body : Stmt) (res : Expr) (x : Option Nat) (args : List Expr) (arrs : List Slice)
  | xof (d : Dom) (dst : Slice) (parts : List Slice)
  | reveal (x : Nat) (e : Expr)
  | reveals (dst src : Slice)
  /-- src turns public and is written over dst, a slice of the public store; then both stores are written durably -/
  | commit (dst src : Slice) (sec : Nat)
  | reply (pub sec : Slice)
  /-- ends the call of the entry -/
  | stop
  deriving Inhabited

structure Proc where
  head : Head
  body : Stmt
  res : Expr

end Threshold.Lang
