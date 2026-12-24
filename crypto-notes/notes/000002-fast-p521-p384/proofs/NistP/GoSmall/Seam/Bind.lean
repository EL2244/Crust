import NistP.GoSmall.Check.ReadWords
import NistP.GoSmall.Check.TraceFields
import Batteries.Data.List.Basic
/-!
# What the parameters of a function are given (part of the statements)

A call in a tree has the name of a Go function and its arguments, flattened in the order of the parameters (`emit` in Check/SsaMemory.lean).
Here they are handed to the declaration as Go's type checker prints it: that of the function itself, or of a function whose body is one call of it.
-/
namespace NistP.GoSmall.Seam
open Words Trace

/-- Bytes, as Go lays them out; a field that is not read is one word. -/
def size : T → Nat
  | .int n _ => n / 8 | .array n e => n * size e | .struct _ l => size l | .cons t r => size t + size r | .nil => 0 | _ => 8

/-- An argument of the call, in terms of the function that is run: its parameter, which may be cut to a slice or narrowed; a variable of the package; a number. -/
inductive Form where
  | param (i : Nat) (t : T) | glob (name : String) (cut : Bool) | num (n : Int)

/-- The parameters of the function that is run, hidden results first; the call; where its result goes. -/
structure Site where
  params : List T
  forms : List Form
  into : Option Nat
  value : Bool
  code : Bool := false      -- it has no body

def form (vars : List (Nat × Nat × T)) : X → Option Form
  | .var x => (vars.lookup x).map fun e => .param e.1 e.2
  | .cut (.var x) .none .none .none => (vars.lookup x).bind fun | (i, .ptr (.array _ e)) => some (.param i (.slice e)) | _ => none
  | .conv t@(.int ..) (.var x) => (vars.lookup x).bind fun | (i, .int 64 false) => some (.param i t) | _ => none
  | .addr (.glob g) => some (.glob g false)
  | .cut (.glob g) .none .none .none => some (.glob g true)
  | .num _ n => some (.num n)
  | .truth b => some (.num b.toNat)
  | _ => none

def site (P : Package) (d : Decl) (static : Option String) (name : String) : Option Site := do
  let whole := static.filter fun g => (P.vars.lookup g).any fun | .lit t _ => d.receiver.map (·.2) == [.ptr t] | _ => false
  let ps := (if whole.isSome then [] else d.receiver) ++ d.params
  let results := d.results.map (·.2)
  let first := if hidden results then results.map .ptr else []
  let vars := ps.zipIdx.map fun ((x, t), i) => (x, first.length + i, t)
  let params := first ++ ps.map (·.2)
  let call (f r a) (into value) : Option Site := do
    guard (f == name && whole.isNone)
    pure ⟨params, ← ((if r = .none then [] else [r]) ++ X.list a).mapM (form vars), into, value, false⟩
  guard (first.length ≤ 1 && !results.any T.refers)
  if d.name = name then
    pure ⟨params, (whole.map (.glob · false)).toList ++ vars.map fun e => .param e.2.1 e.2.2, if first = [] then none else some 0, first = [] && results ≠ [], d.body = .none⟩
  else match d.body, results with
    | .cons (.run (.call f r a)) .nil, [] => call f r a none false
    | .cons (.ret (.cons (.call f r a) .nil)) .nil, [.int 64 false] => call f r a none true
    | .cons (.assign false (.cons (.deref (.var z)) .nil) (.cons (.call f r a) .nil)) .nil, [] => do call f r a (some (← vars.lookup z).1) false
    | _, _ => none

inductive Content where
  | word (bits : Nat) (x : Arg)
  | cells (runs : List (Nat × Nat × Nat))      -- the first byte, the first cell, the number of cells
  | table (h : Nat) | number (x : Arg) | items (l : List Arg) | bytes (x : Arg) | nothing
  deriving DecidableEq

/-- A result is one number, a number for each element, or a table. -/
inductive Result where
  | number | each | table
  deriving DecidableEq

/-- A word, or a pointer to byte `off` of an object of `size` bytes (tables and byte strings: as long as they are), with the length of a slice.
`back`: the results from this number on are read from it.  `on`: it may be the object of that parameter. -/
structure Given where
  content : Content
  unit : Nat := 8
  size : Option Nat := none
  off : Nat := 0
  slice : Option (Option Nat) := none
  back : Option (Nat × Result) := none
  on : Option Nat := none
  deriving DecidableEq

def fixed : Arg → Option Int
  | .int i => some i | .const n => some n | _ => none
def literal : X → Option (List Int)
  | .lit _ l => l.list.zipIdx.mapM fun | (.item k (.num _ v), i) => if k = i then some v else none | _ => none
  | _ => none

/-- The fields by which a call names a structure (`Ssa.shown`), by their places. -/
def shown : List (String × List Nat) := [("modulus", [0]), ("curve", []), ("shape", [0, 1, 2]), ("format", [1]), ("pairing", [1]), ("trioFormat", [0])]

/-- How a call shows a variable of the package. -/
def shows (P : Package) (g : String) (cut : Bool) : Option (List Int) := do
  let list (l : List Int) := (l.length : Int) :: l
  match ← P.vars.lookup g, cut with
  | x, true => list <$> literal x
  | .lit (.struct t _) l, false => (·.flatten) <$> (← shown.lookup t).mapM fun k => l.list.findSome? fun
    | .item j (.num _ v) => if j = k then some [v] else none
    | .item j x@(.lit (.slice _) _) => if j = k then list <$> literal x else none
    | .item j x => if j = k then (literal x).map fun w => [w.foldr (fun a r => a + 2 ^ 64 * r) 0] else none
    | _ => none
  | _, _ => none

/-- The cells in an object of type t that starts at byte o.  Fields without cells take no argument. -/
def pieces : T → Nat → List Arg → List (Nat × Nat × Nat) × List Arg
  | .struct _ l, o, r => pieces l o r
  | .cons t l, o, r => let x := pieces t o r; let y := pieces l (o + size t) x.2; (x.1 ++ y.1, y.2)
  | t@(.array n e), o, r => match r with
    | .cells a k :: r' => if 8 * k = size t then ([(o, a, k)], r') else ([], r)
    | .items k :: r' => if k = n ∧ (r'.take n).all (fun | .cells _ j => 8 * j = size e | _ => false) ∧ n ≤ r'.length then
        ((r'.take n).zipIdx.filterMap fun | (.cells a j, i) => some (o + i * size e, a, j) | _ => none, r'.drop n) else ([], r)
    | _ => ([], r)
  | _, _, r => ([], r)

/-- The words behind the pointers of the units that take no lengths (`Ssa.rows`); these lie in one pool (`Mem.together`), which has one array of elements. -/
def reach : String → List Arg → Option (List Nat)
  | "scanThree", [_, _, .int (.ofNat limbs), _, _, _, _, _, _] => some [3 * limbs + 3]
  | "mulWords", [_, _, _, .int (.ofNat n), .int (.ofNat k)] => some [6 * n, 6 * n, 6 * k]
  | "sqrWords", [_, _, .int (.ofNat n)] => some [6 * n, 6 * n]
  | "addWords", [_, _, _, .int (.ofNat n)] | "subWords", [_, _, _, .int (.ofNat n)] => some [6 * n, 6 * n, 6 * n]
  | "doubleWords", [_, _] => some [48]
  | "stepsWords", [_, _, _, .int (.ofNat n)] => some [78, 6 * n, 6 * n]
  | _, _ => none
def span (k : Call) : Option (Nat × Nat) := (reach k.name k.args).map fun l =>
  let at' := k.args.filterMap fun | .cell a => some a | _ => none
  (at'.foldl min (at'.headD 0), ((at'.zip l).map fun x => x.1 + x.2).foldl max 0)

/-- A parameter that is declared as `d` and passed on as `t`. -/
def give (code : Bool) (k : Call) (d t : T) (r : List Arg) : Option (Given × List Arg) :=
  let e := match d with | .ptr e | .slice e => e | _ => .void
  let known := if d matches .ptr _ then some e.bytes else none
  let slice (n : Option Nat) := if d matches .slice _ then some n else none
  let fits (n : Nat) := known.all (· = n * e.unit)
  match t, r with
  | .int bits _, x :: r => if (x matches .int _ | .const _ | .dat _) ∧ (code → bits = 64) then some ({ content := .word bits x }, r) else none
  | .ptr _, .cell a :: r => match span k with
    | some (low, high) => some ({ content := .cells [(0, low, high - low)], size := some (8 * (high - low)), off := 8 * (a - low) }, r)
    | none => if e matches .array _ (.int 64 _) then some ({ content := .cells [(0, a, e.bytes / 8)], size := known }, r) else none
  | .slice (.int 64 _), .cells a n :: r =>      -- put does not look at the length (put_blind)
    if fits n ∨ k.name ∈ ["element384.put", "element521.put"] ∧ e.bytes ≤ 8 * n then known.map fun b => ({ content := .cells [(0, a, b / 8)], size := b }, r) else none
  | .slice (.int 64 _), .tab h o n :: r => if fits n then some ({ content := .table h, off := 8 * o, slice := slice n }, r) else none
  | .ptr (.int 64 _), .tab h o _ :: r => some ({ content := .table h, off := 8 * o }, r)
  | .slice (.int 8 _), .dat h :: r => some ({ content := .bytes (.dat h), unit := 1, size := known, slice := slice none }, r)
  | .ptr (.array 9 (.int 64 _)), x@(.dat _) :: r | .ptr (.array 9 (.int 64 _)), x@(.const _) :: r => some ({ content := .number x, size := some 72 }, r)
  | _, r => match pieces e 0 r, r with
    | (l@(_ :: _), r), _ => if t = d then some ({ content := .cells l, size := some (if code then size e else e.bytes) }, r) else none
    | _, .items n :: r => if fits n ∧ n ≤ r.length ∧ 0 < e.unit ∧ e.unit < 8 ∧ (r.take n).all (· matches .int _ | .const _ | .dat _) then
        some ({ content := .items (r.take n), unit := e.unit, size := some (n * e.unit), slice := slice n }, r.drop n) else none
    | _, _ => none

/-- The arguments are used up in order.  What is only written has none, or its length; results are numbered in order. -/
def hand (P : Package) (p : Prim) (k : Call) (s : Site) : List (Form × Nat) → List Arg → Nat → Option (List (Nat × Given) × Nat)
  | [], r, n => if r = [] then some ([], n) else none
  | (.num v, _) :: l, x :: r, n => if fixed x = some v then hand P p k s l r n else none
  | (.num _, _) :: _, [], _ => none
  | (.glob g cut, _) :: l, r, n => do
    let v ← shows P g cut
    guard ((r.take v.length).map (fun | .items n => some (n : Int) | x => fixed x) = v.map some)
    hand P p k s l (r.drop v.length) n
  | (.param i t, j) :: l, r, n => do
    let d ← s.params[i]?
    let on := p.over.bind fun o => s.forms[o]?.bind fun | .param i _ => some i | _ => none
    let (g, r, m) ← if j ∉ p.written then (give s.code k d t r).map fun x => (if p.result = "table" ∧ j = 1 then { x.1 with back := some (k.first, .table) } else x.1, x.2, 0)
      else if p.inPlace then (give s.code k d t r).bind fun
        | (g@{ content := .number _, .. }, r) => some ({ g with back := some (n, .number) }, r, 1)
        | (g@{ content := .items x, .. }, r) => some ({ g with back := some (n, .each) }, r, x.length)
        | _ => none
      else match d, t, r with
        | .ptr (.array 9 (.int 64 _)), .ptr _, r => some ({ content := .nothing, size := some 72, back := some (n, .number), on }, r, 1)
        | .ptr (.array m e), .slice _, .int c :: r => if c = m then some ({ content := .nothing, unit := e.unit, size := some (m * e.unit), back := some (n, .each) }, r, m) else none
        | _, _, _ => none
    let (gs, n) ← hand P p k s l r (n + m)
    pure ((i, g) :: gs, n)

/-- What each parameter is given, and the number of the result that is returned as a value.  Variables that stand for those of the running program have the curve in their names;
digits reads only the fields by which its shape is shown. -/
def bind (curve : String) (P : Package) (d : Decl) (static : Option String) (p : Prim) (k : Call) : Option (List Given × Option Nat) := do
  let s ← site P d static k.name
  guard (k.name == "shape.digits" || (static.toList ++ s.forms.filterMap fun | .glob g _ => some g | _ => none).all fun g => g.toList.tails.any (curve.toList.isPrefixOf ·))
  let (gs, n) ← hand P p k s s.forms.zipIdx k.args k.first
  let result := s.into.isSome || s.value
  guard ((p.result == "dat") == result && n + (result || p.result == "table").toNat == k.first + k.count)
  let gs := gs ++ (s.into.map (·, { content := .nothing, size := some 72, back := some (n, .number) })).toList
  guard (gs.length == s.params.length && s.into.all (s.params[·]? matches some (.ptr (.array 9 (.int 64 _)))))
  pure (← (List.range s.params.length).mapM (gs.lookup ·), if s.value then some n else none)

end NistP.GoSmall.Seam
