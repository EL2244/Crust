import Isa.IR
/-!
# C functions that loop over arrays

A meaning for such functions.  Objects are arrays of words by number; a variable is an array of one
word, a byte a word below 256.  Counters of loops and other variables of type `size_t` are numbers.  A step is one statement without
branches: a word function of the elements that it may read.  The meaning is `none` wherever an element outside its object is named,
or arguments overlap that have to lie apart.  Indices are computed without wrapping; one that is in range has the value that C gives it.
A function is given copies of the arrays, as far as they reach and at most as long as it declares them.  Nothing is said of the stack.
-/
set_option autoImplicit false
namespace NistP.Word.ProcC
open Isa

/-- A constant plus multiples of numbers. -/
structure At where
  c : Int
  t : List (Int × Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `n` elements of object `a` from `o` on. -/
structure Span where
  a : Nat
  o : At
  n : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Src where
  | span (s : Span)
  | number (d : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Cmd where
  | skip
  | seq (a b : Cmd)
  | step (f : Fn) (ins : List Src) (outs : List Span) (apart : List (Span × Span))
  | index (d x : Nat)                                        -- size_t d = (size_t)x
  | ite (x : Nat) (a b : Cmd)                                -- if (x != 0)
  | loop (d n : Nat) (limit : Option Nat) (body : Cmd)       -- for (d = 0; d < n && d < limit; d++)
  | call (g : Nat) (args : List (Span × Bool)) (ret : Nat)   -- the arguments, and whether they may be written
  deriving Inhabited

structure State where
  m : Nat → Nat → W
  v : Nat → Nat

def At.eval (v : Nat → Nat) (e : At) : Int := e.c + (e.t.map fun x => x.1 * (v x.2 : Int)).sum

def Span.inside (size v : Nat → Nat) (s : Span) : Bool := 0 ≤ s.o.eval v && s.o.eval v + s.n ≤ size s.a

def Span.apart (v : Nat → Nat) (s t : Span) : Bool := s.a != t.a || s.o.eval v + s.n ≤ t.o.eval v || t.o.eval v + t.n ≤ s.o.eval v

def Span.words (s : Span) (σ : State) : List W := (List.range s.n).map fun j => σ.m s.a ((s.o.eval σ.v).toNat + j)

def Src.words (σ : State) : Src → List W
  | .span s => s.words σ
  | .number d => [BitVec.ofNat 64 (σ.v d)]

def Src.inside (size v : Nat → Nat) : Src → Bool
  | .span s => s.inside size v
  | .number _ => true

def State.put (σ : State) (s : Span) (y : List W) : State :=
  let o := (s.o.eval σ.v).toNat
  { σ with m := fun a i => if a = s.a ∧ o ≤ i ∧ i < o + s.n then y.getD (i - o) 0 else σ.m a i }

def State.puts (σ : State) : List Span → List W → State
  | [], _ => σ
  | s :: r, y => (σ.put s y).puts r (y.drop s.n)

def State.number (σ : State) (d k : Nat) : State := { σ with v := fun j => if j = d then k else σ.v j }

/-- The part of an argument that lies in its object. -/
def Span.cut (size v : Nat → Nat) (s : Span) : Span := { s with n := min s.n (size s.a - (s.o.eval v).toNat) }

/-- From the arguments to their contents at the return and the value returned. -/
abbrev Meaning := List (List W) → Option (List (List W) × W)

def turns (f : Nat → State → Option State) : (k i : Nat) → State → Option State
  | 0, _, σ => some σ
  | k + 1, i, σ => (f i σ).bind (turns f k (i + 1))

def variable' (x : Nat) : Span := ⟨x, ⟨0, []⟩, 1⟩

def exec (F : Calls) (D : Nat → Meaning) (size : Nat → Nat) : Cmd → State → Option State
  | .skip, σ => some σ
  | .seq a b, σ => (exec F D size a σ).bind (exec F D size b)
  | .step f ins outs apart, σ =>
    if ins.all (·.inside size σ.v) && outs.all (·.inside size σ.v) && apart.all (fun x => x.1.apart σ.v x.2) then
      some (σ.puts outs (f.eval F (ins.flatMap (·.words σ)))) else none
  | .index d x, σ => some (σ.number d (σ.m x 0).toNat)
  | .ite x a b, σ => if σ.m x 0 ≠ 0 then exec F D size a σ else exec F D size b σ
  | .loop d n limit body, σ =>
    turns (fun i τ => exec F D size body (τ.number d i)) (match limit with | none => n | some x => min n (σ.m x 0).toNat) 0 σ
  | .call g args ret, σ =>
    let l := args.map fun x => (x.1.cut size σ.v, x.2)
    if l.all (·.1.inside size σ.v) && l.Pairwise (fun x y => (x.2 || y.2) → x.1.apart σ.v y.1) then
      (D g (l.map (·.1.words σ))).map fun r =>
        ((l.zip r.1).foldl (fun τ x => if x.1.2 then τ.put x.1.1 x.2 else τ) σ).put (variable' ret) [r.2]
    else none

/-- The parameters are the first objects; of each further one the size and the first contents (zeros after the list). -/
structure Proc where
  params : Nat
  locals : List (Nat × List W)
  body : Cmd
  ret : Nat
  deriving Inhabited

def Proc.size (p : Proc) (args : List (List W)) (a : Nat) : Nat :=
  if a < p.params then (args.getD a []).length else (p.locals.getD (a - p.params) (0, [])).1

def Proc.start (p : Proc) (args : List (List W)) : State :=
  ⟨fun a i => (if a < p.params then args.getD a [] else (p.locals.getD (a - p.params) (0, [])).2).getD i 0, fun _ => 0⟩

def Proc.run (F : Calls) (D : Nat → Meaning) (p : Proc) : Meaning := fun args =>
  if args.length = p.params then (exec F D (p.size args) p.body (p.start args)).map fun σ =>
    (args.zipIdx.map fun x => (List.range x.1.length).map (σ.m x.2), σ.m p.ret 0) else none

/-- The meaning of function number `g`, which may call those before it. -/
def meaning (F : Calls) (ps : List Proc) (g : Nat) : Meaning :=
  (ps[g]?.map (·.run F fun j => if j < g then meaning F ps j else fun _ => none)).getD fun _ => none

end NistP.Word.ProcC
