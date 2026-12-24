import NistP.GoSmall.Check.TraceActs
/-!
# Fields for vector code (part of the statements)

Word k of element i lies at `first + k·stride + i` in the field's space.  Classes 16 to 31 bound the limbs; those of class 21 are zero.
-/
namespace NistP.GoSmall.Trace

/-- A word is a limb, a limb with a sign, or two of these: number k in the low half of word k, and k + planes in the high half. -/
inductive Limbs where
  | plain | signed | halves
  deriving DecidableEq, Repr

/-- What a unit does for given arguments.  Cells are counted from the start of the space. -/
structure Task where
  lanes : List (Src × Elem)
  junk : List Nat := []                  -- their contents are lost
  beside : List (Nat × Nat) := []        -- runs of cells (first, count) that it may touch too, and leaves as they are

/-- An argument of a lookup: a number, a pointer to word `off` of the table or to the digits, or a word that is not read. -/
inductive Slot where
  | num (n : Nat) | table (off : Nat) | digits | unused
  deriving DecidableEq, Repr

/-- What a lookup in a secret table does: an element becomes coordinate 0 or 1 of the entry that digit number j names, the second with its sign. -/
structure Scan where
  slots : List Slot
  count : Nat                            -- of digits
  lanes : List (Src × Nat × Nat)         -- element, j, coordinate
  junk : List Nat := []
  beside : List (Nat × Nat) := []
  over : Nat := 0                        -- bytes behind the digits that a load under a public mask covers

structure Vector where
  name : String := ""          -- of the type in Go
  format : String := ""        -- of the type with split, merge and entry
  tag : List Arg := []         -- by which calls name it
  limbs : Limbs := .plain
  bits : List Nat := []        -- the lowest of each limb
  scale : Nat := 1             -- an element is this times the number in its limbs
  planes : Nat := 0
  stride : Nat := 1032
  aside : Nat := 0             -- words before the planes that the units use
  first : Nat := 0
  size : Nat := 0              -- of the space, in words
  gap : Nat := 0               -- cells before the planes, as the interpreter counts them
  spare : Nat := 1032          -- elements from here on are the units'
  always : List Src := []      -- zero between calls, beside the elements
  range : Nat → List (Int × Int) := fun _ => []
  cut : Nat := 16              -- the class that split gives
  stored : Nat := 16           -- the class of the entries of tables
  units : List String := []
  paced : List String := []    -- units whose last argument sets the pace alone; the interpreter passes input 999 for it
  suffix : String := ""        -- of the names of the units in Go, and of scan
  /-- For the name of a unit, the classes of elements that are known, and the arguments behind the space.  Only classes may depend on what is known. -/
  task : String → (Nat → Nat) → List Nat → Option Task := fun _ _ _ => none
  halved : Bool := false       -- scan is given half of the table
  /-- For the length of the table, the word from which the argument starts, the number of digits, and the numbers among the arguments. -/
  scan : (len off count : Nat) → List Nat → Option Scan := fun _ _ _ _ => none
  /-- The words of coordinate y of entry i in a table of len words.  If `woven`, a secret one has twice as many, for the low and the high halves, and shares them with its neighbour. -/
  place : (secret len i y : Nat) → List Nat := fun _ _ _ _ => []
  woven : Bool := false

namespace Vector
def read (V : Vector) (x : List (BitVec 64)) : List Int :=
  match V.limbs with
  | .plain => x.map (·.toNat)
  | .signed => x.map (·.toInt)
  | .halves => x.map (fun w => (w.setWidth 32).toInt) ++ x.map fun w => ((w >>> 32).setWidth 32).toInt
def entry (V : Vector) (t : List (BitVec 64)) (secret i y : Nat) : List (BitVec 64) :=
  let x := (V.place secret t.length i y).map (t.getD · 0)
  let half (w : BitVec 64) := (w >>> (32 * (i % 2))) &&& 0xffffffff
  if V.woven ∧ secret = 1 then List.zipWith (fun a b => half a ||| half b <<< 32) (x.take V.planes) (x.drop V.planes) else x
end Vector

/-- Element i, of class c. -/
def inPlanes (planes stride first i c : Nat) : Src := ⟨(List.range planes).map (first + stride * · + i), c⟩

def Src.moved (σ : Nat → Nat) (a : Src) : Src := ⟨a.cells.map σ, a.cls⟩
def Elem.moved (σ : Nat → Nat) : Elem → Elem
  | .mul a b => .mul (a.moved σ) (b.moved σ) | .add a b => .add (a.moved σ) (b.moved σ) | .sub a b => .sub (a.moved σ) (b.moved σ)
  | .lin a b => .lin (a.map (·.moved σ)) (b.map (·.moved σ)) | .chain c l j => .chain c (l.map (·.moved σ)) j
  | .join l f a => .join (l.map (·.moved σ)) f a | .scale a f l => .scale (a.moved σ) f l | e => e
/-- The task, with cell i of the space at σ i. -/
def Task.act (t : Task) (σ : Nat → Nat) : Act := { lanes := t.lanes.map fun x => (x.1.moved σ, x.2.moved σ), junk := t.junk.map σ }

def numbers (l : List Arg) : Option (List Nat) := l.mapM fun | .int (.ofNat n) | .const n => some n | _ => none

/-- One array for both coordinates. -/
def halves : List Arg → List Arg
  | [.cells l n, t, d] => [.cells l (n / 2), .cells (l + n / 2) (n / 2), t, d]
  | l => l

/-- The arguments of woven: the cells of the table, the first x and y, and the point for each entry. -/
def weaving : List Arg → Option (Nat × Nat × Nat × Nat × List Nat)
  | .cells a n :: .int (.ofNat x) :: .int (.ofNat y) :: .items _ :: l => (numbers l).map (a, n, x, y, ·)
  | _ => none

namespace Vector
variable (V : Vector)
def names : List String := (V.units ++ ["scan"]).map (· ++ V.suffix) ++ ["split", "merge", "entry"].map (V.format ++ "." ++ ·) ++ [V.name ++ ".table done", V.name ++ ".woven"]
def unit (name : String) : Option String := V.units.find? (· ++ V.suffix == name)

def given (u : String) (r : List Arg) : Option (List Nat) := if u ∈ V.paced then (if r.getLast? = some (.dat 999) then numbers (r.dropLast ++ [.const 0]) else none) else numbers r

/-- Where the cells of the space are, and the other arguments. -/
def space (l : List Arg) : Option ((Nat → Nat) × List Arg) :=
  let rows := (V.size - V.first) / V.stride
  let rest (u : Nat) : List Arg → Option ((Nat → Nat) × List Arg)
    | r@(.items _ :: .cells w _ :: _) => if r.take (rows + 1) = .items rows :: (List.range rows).map fun k => .cells (w + V.stride * k) V.stride then
        some (fun i => if i < V.first then u + i else w + (i - V.first), r.drop (rows + 1)) else none
    | _ => none
  match l with
  | .cells u n :: r => if n = V.aside then rest u r else none
  | r => if V.aside = 0 then rest 0 r else none

/-- The table, the length of all of it, the word from which the argument starts, the digits and the numbers among the arguments of scan. -/
def looked (r : List Arg) : Option (Nat × Nat × Nat × List Arg × List Nat) :=
  match r.dropWhile (!· matches .items _) with
  | .items k :: b => match (r.takeWhile (!· matches .items _) ++ b.drop k).partition (· matches .tab ..) with
    | ([.tab h off n], l) => (numbers l).map (h, if V.halved then 2 * n else n, off, b.take k, ·)
    | _ => none
  | _ => none

def act (known : List Nat → Nat) (c : Call) : Option Act :=
  let low (l cls : Nat) : Src := ⟨(List.range V.planes).map (l + ·), cls⟩
  let high (l n : Nat) := (List.range (n - V.planes)).map (l + V.planes + ·)
  let own := if c.args.take V.tag.length = V.tag then c.args.drop V.tag.length else []
  if c.name ∉ V.names then none
  else if c.name = V.format ++ ".split" then
    match own with
    | [.cells l n, v] => some { lanes := [(low l V.cut, .cast "set" [v])], junk := high l n }
    | _ => none
  else if c.name = V.format ++ ".merge" then
    match own with
    | [.cells l n] => some { outs := [.get (low l 16)], junk := (List.range n).map (l + ·) }
    | _ => none
  else if c.name = V.format ++ ".entry" then
    match halves own with
    | [.cells x n, .cells y k, t@(.tab h 0 len), d] =>
      if n = k ∧ (x + n ≤ y ∨ y + n ≤ x) then
        some { lanes := [(low x V.stored, .cast "pick.x" [t, d]), (low y 16, .cast "pick.n" [t, d])], junk := high x n ++ high y n, needs := [("length", [.tab h 0 0, .int len])] }
      else none
    | _ => none
  else if c.name = V.name ++ ".table done" then
    match c.args with
    | [.cells a n, _, .int (.ofNat k), _, _, .int (.ofNat secret)] =>
      if V.woven ∧ secret = 1 then none else
      some { outs := [.table secret n ((List.range k).flatMap fun i => [0, 1].map fun y => ⟨(V.place secret n i y).map (a + ·), V.stored⟩)] }
    | _ => none
  else if c.name = V.name ++ ".woven" then do
    let (σ, r) ← V.space c.args
    let (a, n, x, y, order) ← weaving r
    some { outs := [.table 1 n ((List.range order.length).flatMap fun i => [x, y].map fun o => (inPlanes V.planes V.stride V.first (o + order.getD i 0) V.stored).moved σ)]
           junk := (List.range n).map (a + ·) }
  else if c.name = "scan" ++ V.suffix then do
    let (σ, r) ← V.space c.args
    let (h, len, off, ds, nums) ← V.looked r
    let s ← V.scan len off ds.length nums
    some { lanes := s.lanes.map fun x => (x.1.moved σ, .cast (if x.2.2 = 1 then "scan.n" else "scan.x") [.tab h 0 0, ds.getD x.2.1 (.items 0)])
           junk := s.junk.map σ, needs := [("length", [.tab h 0 0, .int len])] }
  else do
    let (σ, r) ← V.space c.args
    let u ← V.unit c.name
    let t ← V.task u (fun i => let k := known [σ i]; if k / 16 = 1 then k else 21) (← V.given u r)
    some (t.act σ)

/-- Zero between calls in an object from cell a on: element 0, those from number k on that are not the units', and what is `always` zero. -/
def kept (a k : Nat) : List Src :=
  (0 :: List.range' k (V.spare - k)).map (inPlanes V.planes V.stride (a + V.gap) · 21) ++ V.always.map (·.moved (a + ·))
/-- All elements. -/
def all (a : Nat) : List Src := (List.range V.stride).map (inPlanes V.planes V.stride (a + V.gap) · 21)
def keeps (k i : Nat) : Bool :=
  let j := i - V.gap
  V.gap ≤ i && j / V.stride < V.planes && (j % V.stride == 0 || k ≤ j % V.stride && j % V.stride < V.spare) || V.always.any (·.cells.contains i)
end Vector

end NistP.GoSmall.Trace
