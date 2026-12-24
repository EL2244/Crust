import NistP.GoSmall.Check.Tree
import NistP.GoSmall.Check.Model
/-! # What the calls of primitives stand for (part of the statements) -/
namespace NistP.GoSmall.Trace

/-- The cells that hold an element, whose bounds are of this class or a lower one. -/
structure Src where
  cells : List Nat
  cls : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The loops of the units: n doublings of (σ, η, t, H); n steps on (z, e, X, w, b), x[−1] … x[n − 1], y[0] … y[n];
n steps on (z, e, X, Y, b, hh), x[−1] … x[n − 1], y[0] … y[n − 1]; n steps on (X, Y, z, e), x[0] … x[n − 1], y[0] … y[n − 1]. -/
inductive Chain where
  | doubles (n : Nat) | turns (n : Nat) | ahead (n : Nat) | plain (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Chain.steps {α : Type} (A : Ops α) (x y : Nat → α) : Nat → SmallBase.Turn α → SmallBase.Turn α
  | 0, s => s
  | j + 1, s => steps A x y j (A.turn s (y (j + 1)) (x (j + 1), y j) (x j))
/-- The results, and what has to be equal before. -/
def Chain.run {α : Type} (A : Ops α) (c : Chain) (l : List α) : List α × List (α × α) :=
  let g (i : Nat) := l.getD i A.zero
  match c with
  | .doubles n => let q := A.doubles n (A.plane (g 0) (g 1) (g 2) (g 3)); ([q.σ, q.η, q.t, A.add q.w q.σ], [])
  | .turns n =>
    let s := steps A (fun j => g (5 + j)) (fun j => g (6 + n + j)) n ⟨g 0, g 1, g 2, g 3, g 4⟩
    ([s.z, s.e, s.X, s.w, s.b], [])
  | .ahead n =>
    let s := steps A (fun j => g (6 + j)) (fun j => g (7 + n + j)) n ⟨g 0, g 1, g 2, g 3, g 4⟩
    let sq (b X : α) := A.mul (A.sub b X) (A.sub b X)
    ([s.z, s.e, s.X, A.sub s.w (A.mul (g (7 + n)) s.e), s.b, sq s.b s.X], [(g 4, A.mul (g (6 + n)) (g 0)), (g 5, sq (g 4) (g 2))])
  | .plain n =>
    let s := steps A (fun j => if j = 0 then A.zero else g (3 + j)) (fun j => g (4 + n + j)) n ⟨g 2, g 3, g 0, g 1, A.mul (g (3 + n)) (g 2)⟩
    ([s.X, A.sub s.w (A.mul (g (4 + n)) s.e), s.z, s.e], [])

inductive Elem where
  | mul (a b : Src) | add (a b : Src) | sub (a b : Src)
  | lin (plus minus : List Src)
  | cast (f : String) (args : List Arg)       -- the residue of a number
  | join (parts : List Src) (f : String) (args : List Arg)      -- such a residue, of which the parts are there already
  | scale (a : Src) (f : String) (args : List Arg)      -- times such a residue
  | chain (c : Chain) (ins : List Src) (j : Nat)      -- result j
  deriving Repr, Inhabited

inductive Out where
  | fn (f : String) (j : Nat) (args : List Arg)
  | get (a : Src)                             -- the residue, as a number below p
  | table (secret length : Nat) (l : List Src)       -- the flag, the length in words, then the residues
  deriving Repr, Inhabited

/-- All sources are read before anything is written. -/
structure Act where
  lanes : List (Src × Elem) := []
  outs : List Out := []
  junk : List Nat := []       -- cells whose contents are lost
  needs : List (String × List Arg) := []      -- further conditions

/-- The calls that stand for Go's own statements on cells. -/
inductive Kind where
  | copy (d a n : Nat) | zero (d n : Nat) | skip | prim

def Call.kind (c : Call) : Kind :=
  match c.name, c.args with
  | "copy", [.cells d n, .cells a _] => .copy d a n
  | "clear", [.cells d n] | "make", [.cells d n] => .zero d n
  | "pooled", _ => .skip
  | _, _ => .prim

/-- What the primitives do, given the classes that the elements in some cells are known to have. -/
structure Layout where
  p : Nat
  limbs : Nat → Nat             -- cells of an element of the class
  le : Nat → Nat → Bool
  act : (List Nat → Nat) → Call → Option Act

/-- The name of a method, as type and method. -/
@[irreducible] def parts (name : String) : List String :=
  let methods := (["element384", "element521"].flatMap fun t => ["mul", "add", "sub", "sqr", "setWords", "words", "put", "scan", "pick", "negate"].map (t, ·)) ++
    [("field384", "table done"), ("field521", "table done")]
  match methods.find? fun x => x.1 ++ "." ++ x.2 == name with
  | some x => [x.1, x.2]
  | none => [name]

def finishes : List String := ["planes", "pairs", "trios", "field384", "field521"].map (· ++ ".table done")
def scans : List String := ["element384.scan", "element521.scan", "scanThree", "scan384", "scan521", "scanPairs384", "scanPairs521"]
def quietNames : List String :=
  (["format", "pairing", "trioFormat"].flatMap fun t => [".split", ".merge"].map (t ++ ·)) ++
  (["384", "521"].flatMap fun c => ["mul", "wide", "sum", "move", "scan", "twice", "step", "products", "double", "steps"].map (· ++ c) ++ ["mul", "sum", "move", "scan", "double", "step"].map (· ++ "Pairs" ++ c)) ++
  (["element384.", "element521."].flatMap fun t => ["mul", "add", "sub", "sqr", "setWords", "words", "put", "scan", "negate"].map (t ++ ·)) ++
  ["words.setBytes", "words.fillBytes", "words.add", "words.sub", "words.isZero", "words.halve", "words.setLimbs", "limbs.setWords", "hashReset", "hashWrite", "hashSave", "hashLoad",
   "modulus.inRange", "modulus.mul", "modulus.reduce", "curve.leftmost", "scanThree", "mulWords", "sqrWords", "addWords", "subWords", "doubleWords", "stepsWords", "pairs.woven", "copy", "clear", "make", "pooled", "lent", "length", "len", "|", "uint64", "-uint64", "uint8"]

/-- The primitives whose time does not depend on data; operators have a number as their second operand, digits carry the tag bit, and `pick` and `entry` have a number as their digit. -/
def Call.quiet : Call → Bool
  | ⟨name, args, _, _⟩ =>
    quietNames.contains name || ["element384.pick", "element521.pick", "format.entry", "pairing.entry", "trioFormat.entry"].contains name && (args.filter (· matches .dat _)).isEmpty ||
    name == "shape.digits" && args.getLast? == some (.int 1) || ["modulus.inverseGeneric", "modulus.inverseByUnits"].contains name && args.getLast? == some (.int 0) || ["&", ">>", "<<", "^", "word"].contains name && args.getLast? matches some (.int _) | some (.const _)

/-- The last call compares with a number what a call of f since the last fork has returned. -/
def asked (f : String) (a : List Call) (h : Nat) : Bool :=
  match a.reverse with
  | ⟨o, [.dat k, .int _], h', 1⟩ :: r => (o == "==" || o == "!=") && h == h' && r.any fun | ⟨g, _, k', n⟩ => k == k' && n == 1 && g == f
  | _ => false

/-- All calls are quiet, and the forks, one below the other, compare with a number what the named calls have returned; a yes leads to
a refusal (nil, then an error). -/
def Tree.steady : List String → Tree → Bool
  | [], .ret a _ => a.all (·.quiet)
  | f :: r, .fork a h (.ret b (.items 0 :: .int 1 :: _)) t =>
    a.dropLast.all (·.quiet) && b.all (·.quiet) && Tree.steady r t && asked f a h
  | _, _ => false

/-- The tree without the last calls below its forks, which have these names. -/
def Tree.upTo (names : List String) : Tree → Tree
  | .ret a v => if (a.drop (a.length - names.length)).map (·.name) == names then .ret (a.take (a.length - names.length)) v else .more
  | .fork a h y n => .fork a h y (n.upTo names)
  | .more => .more

/-- All calls are quiet but the last, which compares what f has returned and gives the last result. -/
def Tree.tells (f : String) : Tree → Bool
  | .ret a v => a.dropLast.all (·.quiet) && match v.getLast? with | some (.dat h) => asked f a h | _ => false
  | _ => false

/-- A set of numbers: the bits that are set. -/
abbrev Bits := Nat
def Bits.put (s : Bits) (i : Nat) (b : Bool) : Bits := if s.testBit i = b then s else s ^^^ 1 <<< i
/-- With the `n` numbers from `a` on. -/
def Bits.more (s : Bits) (a n : Nat) : Bits := s ||| (2 ^ n - 1) <<< a
def Bits.of (l : List Nat) : Bits := l.foldl (·.put · true) 0

def Call.takes (c : Call) (s : Bits) : Bool := c.args.any fun | .dat h | .tab h .. => s.testBit h | _ => false

/-- The data that are secret, and whether a cell is, after a call that does not bring a secret to the first `n` cells. -/
def spare (n : Nat) (x : Bits × Bool) (c : Call) : Option (Bits × Bool) :=
  let cells := c.args.filterMap fun | .cell a | .cells a _ => some a | _ => none
  if c.takes x.1 || x.2 && cells.any (n ≤ ·) then
    if cells.any (· < n) then none else some (x.1.more c.first c.count, x.2 || !cells.isEmpty)
  else some x

/-- No call on one of the first `n` cells takes anything that follows from the data `secret`: the results of calls that take such data, and
all other cells once such a call has had one of them (`spread`). -/
def Tree.spares (n : Nat) (t : Tree) (secret : Bits) (spread := false) : Bool :=
  match t with
  | .more => true
  | .ret a _ => (a.foldlM (spare n) (secret, spread)).isSome
  | .fork a _ y z => (a.foldlM (spare n) (secret, spread)).any fun s => y.spares n s.1 s.2 && z.spares n s.1 s.2

end NistP.GoSmall.Trace
