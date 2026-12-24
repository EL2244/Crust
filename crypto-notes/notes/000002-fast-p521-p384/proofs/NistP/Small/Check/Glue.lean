import NistP.Small.Check.Api
/-!
# The functions of curve.c over the machine of tapeFn: a model of the glue, one function on words for each path

Inputs: nine words each for d, k, the digest, x, y, r, s and the byte of the key; then G's secret tables (or the peer's), G's public tables, the key's tables.
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace Tape

structure Walk where
  t : Tape
  tests : List Node := []
  path : List Bool

namespace Dump
variable (D : Dump)

def words (c : Nat) : Nat := (D.comb c).at'.getLastD 0
def publicAt (key : Nat) : Nat := 72 + D.words 1 + key * D.words 0
def inputs : Nat := D.publicAt 2
def entries (c m : Nat) : Nat := ((D.comb c).at'.getD (m + 1) 0 - (D.comb c).at'.getD m 0) / D.form.entry
/-- Half h of public table m -/
def publicHalf (key m h : Nat) : List Nat := (List.range (D.entries 0 m)).flatMap fun e =>
  List.range' (D.publicAt key + (D.comb 0).at'.getD m 0 + D.form.entry * e + h * D.form.limbs) D.form.limbs

def apiGiven (n : Nat) : List Given :=
  ((List.range 8).flatMap fun h => bytesGiven (9 * h) h (if h = 2 then n else if h = 7 then 1 else D.form.size)) ++ D.tablesGiven 72 (D.comb 1) ++
    [0, 1].flatMap fun key => (List.range (2 * (D.comb 0).shape.count + 2)).map fun j => .data (1000 + D.entries 0 (j / 2)) (D.publicHalf key (j / 2) (j % 2)) (300 + 100 * key + j)

abbrev G := StateM Walk
def junk : Node := .n D.inputs
def on (f : Tape → Tape) : G Unit := modify fun w => { w with t := f w.t }
def step (i : Ins) : G Unit := on (·.step D.form default D.junk i)
def go (i : Nat) (in0 in1 : Nat := 0) (tabs : Option (Array Node) := none) : G Unit :=
  on fun t => { t with src := some (9 * in0, 9 * in1), tabs := tabs <|> t.tabs }.run D.form default D.junk (D.run i).prog
def branch (v : Node) : G Bool := modifyGet fun w => (w.path.headD false, { w with tests := w.tests ++ [v], path := w.path.tail })
def test (name : String) (ins : List Arg) (cells : List Nat) : G Bool := do
  let (t, v) := (← get).t.call [100, name.length, ins.length] (fun _ => [lane name ins [.data 0 [0] 0]]) ((← get).t.read cells) 1
  on fun _ => t
  branch (v.headD (.c 0))
def T (i : Nat) : List Nat := number9 (slot (t0 + i))
def zero (i : Nat) : G Bool := test "zero" [num 0] (T i)
def reset : G Unit := on (·.write (List.range D.constants.length) (D.constants.map fun x => .c (.ofNat 64 x)))
def secretTables : Array Node := ((List.range' 72 (D.words 1)).map .n).toArray
def finishWith (status : Nat) (zeros : Bool := false) : G Unit := on fun t => { t with status := .c (.ofNat 64 status), out := if zeros then t.out.map fun _ => .c 0 else t.out }

def digest (n : Nat) : G Unit := do
  on fun t => { t with src := some (18, 0) }
  D.step ⟨2, n, slot (t0 + 2), 0, 0, 0⟩
  D.step ⟨0, 0, 0, 0, 0, 0⟩
  if D.form.bits < 8 * n then
    on fun t => t.into (T 2) [101] (fun _ => [lane "shift" [num 0, .const (8 * n - D.form.bits)] [.data 0 (number9 0) 0]]) (t.read (T 2))

def factor (seed : Bool) : G Unit := do
  if seed then
    on fun t => { t with src := some (45, 0) }
    D.step ⟨2, 32, slot (t0 + 2), 0, 0, 0⟩
    on fun t => t.into (T 2) [105] (fun _ => [lane "mark" [num 0] [.data 0 (number9 0) 0]]) (t.read (T 2))
  else on (·.write (T 2) ((List.range 9).map fun k => .c (if k = 4 then 1 else 0)))

/-- comb_of_bytes for a point seen once: the tables, if the point is on the curve -/
def point (on' : Bool) : G (Option (Array Node)) := do
  on fun t => { t with src := some (27, 36) }
  D.step ⟨2, D.form.size, slot t0, 0, 0, 0⟩
  D.step ⟨2, D.form.size, slot (t0 + 1), 1, 0, 0⟩
  if !(← test "below" [num 0, num 1] (T 0 ++ number9 0)) then return none
  if !(← test "below" [num 0, num 1] (T 1 ++ number9 0)) then return none
  on (·.write (T 3) ((List.range 9).map fun k => .c (.ofNat 64 (D.b / 2 ^ (64 * k)))))
  D.factor on'
  D.go 9
  if !(← zero 3) then return none
  let L := D.form.limbs
  if on' && D.method != 0 then
    D.go 17
    let size := 32 / D.chain.tables
    let mut tabs := Array.replicate (D.words 4) D.junk
    for j in List.range (2 * D.chain.tables) do
      let (t, v) := (← get).t.call [106] (fun _ => [lane "table" ((List.range size).map fun e => .elem D.form.entryClass (List.range' (L * e) L)) [.data size (List.range (L * size)) 0]])
        ((← get).t.read ((List.range size).flatMap fun e => D.form.element (D.tabled + 32 * (j % 2) + D.windowPlaces.idxOf (j / 2, e)))) (L * size)
      on fun _ => t
      tabs := ((D.form.half ((D.comb 4).at'.getD (j / 2) 0) size (j % 2)).zip v).foldl (fun a x => a.setIfInBounds x.1 x.2) tabs
    on (·.write (D.copied.map (·.1)) (D.copied.map fun x => .c (.ofNat 64 x.2)))
    return some tabs
  D.go 10
  let mut tabs := Array.replicate (D.words 2) D.junk
  for h in [0, 1] do
    let (t, v) := (← get).t.call [102] (fun _ => [lane "table" ((List.range 32).map fun e => .elem D.form.entryClass (List.range' (L * e) L)) [.data 32 (List.range (L * 32)) 0]])
      ((← get).t.read ((List.range 32).flatMap fun e => D.form.element (D.made + 32 * h + sixPlaces.idxOf e))) (L * 32)
    on fun _ => t
    tabs := ((D.form.half 0 32 h).zip v).foldl (fun a x => a.setIfInBounds x.1 x.2) tabs
  return some tabs

def fetch (key m digit x n : Nat) : G Unit := do
  for h in [0, 1] do
    let l := D.publicHalf key m h
    let size := D.entries 0 m
    on fun t => t.into (D.form.element (if h = 0 then x else n)) [103, h, size] (fun _ => [lane (if h = 0 then "scan.x" else "scan.n")
      [.data (1000 + size) (List.range l.length), .bits l.length 0 15] [.elem h (List.range D.form.limbs) (.cast 0)]]) (l.map .n ++ [t.digit.getD digit D.junk])

def pick (sides : Nat) : G Unit := do
  let (s, n) := ((D.comb 0).shape, sides * D.points)
  for j in List.range n do D.fetch (j / s.columns / s.count) (j / s.columns % s.count) j (16 + j) (16 + n + j)
  unless sides = 2 && D.top do D.fetch 0 s.count n (if sides = 2 then 2 else 6) (if sides = 2 then 3 else 7)

def compare : Nat → G Unit
  | 0 => finishWith 1
  | k + 1 => do
    if !(← test "check" [.const 1, num 0, num 1] (T 0 ++ number9 0)) then return ← finishWith 1
    D.go 8
    if ← zero 3 then
      return ← on fun t => let r := t.call [100, 4, 1] (fun _ => []) (t.read (T 2)) 1; { r.1 with status := r.2.headD (.c 0) }
    D.step ⟨4, 0, slot t0, slot t0, slot 4, 0⟩
    compare k

def scalars (n : Nat) : G Bool := do
  D.digest n
  D.go 3 5 6
  branch (← get).t.status

/-- comb_of_bytes without a shape, and POINT_CHECK -/
def located (on' : Bool) : G Bool := do
  on fun t => { t with src := some (27, 36) }
  D.step ⟨2, D.form.size, slot t0, 0, 0, 0⟩
  D.step ⟨2, D.form.size, slot (t0 + 1), 1, 0, 0⟩
  if !(← test "below" [num 0, num 1] (T 0 ++ number9 0)) then return false
  if !(← test "below" [num 0, num 1] (T 1 ++ number9 0)) then return false
  on (·.write (T 3) ((List.range 9).map fun k => .c (.ofNat 64 (D.b / 2 ^ (64 * k)))))
  D.factor on'
  on fun t => t.write (number9 250 ++ number9 260 ++ number9 270) (t.read (T 0 ++ T 1 ++ number9 100))
  D.go 16
  return !(← branch (← get).t.status)

def verifyOnce (n : Nat) : G Unit := do
  D.reset
  let some tabs ← D.point false | finishWith 1
  if ← D.scalars n then return ← finishWith 1
  D.go 13
  D.pick 1
  D.go 14 (tabs := tabs)
  if !(← zero 3) then return ← D.compare 3
  D.go 6
  if ← zero 2 then return ← D.compare 3
  D.go 11
  D.pick 1
  D.go 7
  if ← branch (← get).t.status then return ← finishWith 1
  if !(← zero 3) then return ← D.compare 3
  if !(← zero 2) then return ← finishWith 1
  D.step ⟨4, 0, slot (t0 + 1), slot (t0 + 1), slot (t0 + 1), 0⟩
  D.step ⟨5, 0, slot (t0 + 1), slot (t0 + 1), slot 4, 0⟩
  D.go 6
  D.compare 3

def verify (n : Nat) : G Unit := do
  if !(D.has 3 || D.has 6) then return ← D.verifyOnce n
  D.reset
  if !(← D.located false) then return ← finishWith 1
  if ← D.scalars n then return ← finishWith 1
  if ← zero 2 then return ← D.verifyOnce n
  if D.has 6 then (do D.go 18; D.go 15) else if D.sums then D.go 15 else (do D.go 18; D.go 11; D.pick 1; D.go 7)
  if ← branch (← get).t.status then return ← D.verifyOnce n
  if ← zero 3 then D.verifyOnce n else D.compare 3

def bound : G Bool := do
  let (t, v) := (← get).t.call [104] (fun _ => [lane "id" [.bits 0 0 8] [.data 0 [0] 0]]) [.n 63] 1
  on fun _ => t
  branch (v.headD (.c 0))

def function (a n : Nat) : G Unit := do
  D.reset
  match a with
  | 0 => D.go 0 0 0 D.secretTables
  | 1 =>
    if D.has 3 then return ← if ← D.located true then D.go 1 else finishWith 1 true
    let some tabs ← D.point true | finishWith 1 true
    D.go 1 (tabs := tabs)
  | 2 => D.digest n; D.go 2 0 1 D.secretTables
  | 3 => D.verify n
  | 5 => if ← bound then (do D.factor true; D.go 12 0 0 D.secretTables) else finishWith 1 true
  | _ =>
    if !(← bound) then return ← finishWith 1
    if ← D.scalars n then return ← finishWith 1
    D.go 4
    D.pick 2
    D.go 5
    if !(← zero 3) then D.compare 3 else D.verify n

def glueFn (a n : Nat) (π : List Bool) : Isa.Fn × (Nat → List Lane) :=
  let r : Run := { prog := [], consts := [], tables := D.inputs, out := outBytes D.form.size a }
  let w := (D.function a n).run ⟨Tape.start r, [], π⟩ |>.2
  let f := w.t.finish r
  (⟨f.1.nIn, f.1.body, w.tests ++ f.1.outs⟩, (f.2.getD · []))

def glueOk (a n : Nat) : Bool := D.apiOk a n (D.apiGiven n) (· ≤ ·) (D.glueFn a n)
end Dump

end NistP.Small
