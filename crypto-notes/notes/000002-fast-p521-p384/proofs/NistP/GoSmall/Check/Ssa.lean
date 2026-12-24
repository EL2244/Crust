import NistP.GoSmall.Check.Tree
import Isa.Sym.Trie
/-!
# Go in the form of golang.org/x/tools/go/ssa (part of the statements)

`Trace/ssa/dump.go` prints the functions of the package in this form, one instruction for each of go/ssa.  Types are checked, names
resolved and methods selected there.  A φ-function becomes a move on each edge that leads to it.
-/
namespace NistP.GoSmall.Trace.Ssa
open Isa.Sym

/-- Values.  Numbers of type `int`, structures, pointers and slices are computed.  Words, bytes, digits, tables and the cells of the
workspaces are opaque: they are only handed to primitives.  A cell is a word of a workspace. -/
inductive V where
  | int (i : Int) | bool (b : Bool) | nil
  | const (n : Nat)                            -- an unsigned number, or a value of type words
  | dat (h : Nat)                              -- opaque
  | unknown                                    -- nothing can be done with it
  | done | cons (a r : V)                      -- the parts of a structure, an array or a tuple
  | struct (tag : Nat) (parts : V) | array (parts : V)
  | ref (l : Nat) (path : List Nat)            -- into an object
  | own (r : Nat) (path : List Nat)            -- into a variable whose address does not leave the function
  | word (p : V) (i : Nat)                     -- to a word of a value of type words
  | slice (l : Nat) (path : List Nat) (off len cap : Nat)      -- also a pointer to an array, made from a slice
  | room (unit n : Nat)                        -- in a zero value: an array of n elements of unit cells
  | block (unit a n : Nat)                     -- that array, from cell a on
  | cells (unit a len cap : Nat)               -- a slice of such an array
  | cell (unit a stop : Nat)                   -- a pointer to an element; its slice ends at stop
  | held (unit a time : Nat)                   -- what the element held after this number of calls
  | table (h off len : Nat)                    -- a slice of a table, or a pointer into it
  | func (f : Nat) (bound : V)
  | iface (ty : Nat) (v : V)                   -- type 0: of another package
  deriving DecidableEq, Repr, Inhabited

def V.rep (v : V) : Nat → V
  | 0 => .done
  | n + 1 => .cons v (v.rep n)
def V.list : List V → V
  | [] => .done
  | a :: r => .cons a (V.list r)
def V.toList : V → List V
  | .cons a r => a :: r.toList
  | _ => []

inductive O where
  | r (n : Nat) | c (v : V)      -- a register, a constant
  deriving Repr, Inhabited

inductive Op where
  | add | sub | mul | div | mod | and | or | xor | andNot | shl | shr | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr, Inhabited

/-- What the elements of an array are. -/
inductive Elems where
  | plain | cells | words
  deriving DecidableEq, Repr, Inhabited

/-- The first number is the register that takes the result.  A width is that of an unsigned type, or 0 for all other types. -/
inductive I where
  | new (r : Nat) (zero : V) (rooms : Bool) (object : Bool)      -- object: not a variable
  | var (r : Nat) (zero : V) (rooms : Bool)
  | load (r : Nat) (p : O) | store (p v : O)
  | field (r : Nat) (p : O) (k : Nat) | part (r : Nat) (x : O) (k : Nat)
  | index (r : Nat) (p i : O) (e : Elems) (n : Nat) | elem (r : Nat) (x i : O)      -- n: the length of the array, if p points to one
  | slice (r : Nat) (x : O) (lo hi max : Option O) (e : Elems) (n : Nat)
  | toArray (r : Nat) (x : O) (n : Nat)
  | make (r : Nat) (zero : V) (len : O) | makeCells (r unit : Nat) (len : O)
  | bin (r : Nat) (o : Op) (w : Nat) (x y : O)
  | neg (r : Nat) (x : O) | negWide (r : Nat) (x : O) | not (r : Nat) (x : O)      -- negWide: -uint64(x)
  | convert (r src dst : Nat) (x : O) | move (r : Nat) (x : O)
  | iface (r ty : Nat) (x : O)
  | assert (r : Nat) (x : O) (tys unsure : List Nat) (concrete : Bool) (otherwise : Option V)      -- unsure: types that stand for others; otherwise: the zero value, in the form with ok
  | closure (r f : Nat) (bound : List O)
  | call (r : Nat) (f : O) (args : List O) | invoke (r : Nat) (x : O) (m : Nat) (args : List O)
  | defer (f : O) (args : List O) | runDefers
  | jump (b : Nat) (moves : List (Nat × O)) | branch (c : O) (b : Nat) (moves : List (Nat × O)) (b' : Nat) (moves' : List (Nat × O))
  | ret (vs : List O)
  | refuse (what : String)
  | freeze | sweep | scan (l : Nat) | finish      -- of the interpreter itself
  deriving Repr, Inhabited

/-- The parameters, then the captured variables, are the first registers.  A function without blocks is not read. -/
structure Func where
  name : String
  arity : Nat
  blocks : List (List I)
  deriving Repr, Inhabited

structure Package where
  funcs : List Func
  structs : List (String × List String)      -- by their tags
  methods : List (Nat × Nat × Nat)           -- type, method, function
  deriving Repr, Inhabited

end NistP.GoSmall.Trace.Ssa
