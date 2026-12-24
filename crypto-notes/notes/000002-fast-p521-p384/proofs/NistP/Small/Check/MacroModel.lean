import NistP.Small.Check.Macro
/-! # The model of Check/Glue.lean with each run as one call (a test of Check/Macro.lean) -/
namespace NistP.Small.Model
open NistP.SmallBase NistP.SmallBase.Trace Tape Dump
variable (D : Dump)

def part (t : Tape) (a : Node) (lo len : Nat) : Tape × Node := ({ t with body := t.body.push (.cat [⟨a, lo, len⟩]), next := t.next + 1 }, .n t.next)

def go (i : Nat) (in0 in1 : Nat := 0) (tabs : Option (Array Node) := none) : G Unit := on fun t => Id.run do
  let r := D.run i
  let t := { t with tabs := tabs <|> t.tabs }
  let (t, y) := t.call [200, i] (fun _ => []) (t.read r.memIn ++ (List.range r.tables).map (fun k => (t.tabs.getD #[]).getD k D.junk) ++
    (List.range' (9 * in0) (cellsOf r.in0) ++ List.range' (9 * in1) (cellsOf r.in1)).map .n) (1 + cellsOf r.out + r.memOut.length)
  let keep := r.keeps ++ r.consts.map (·.1)
  let mut t := { t.write ((List.range memoryWords).filter (!keep.contains ·)) (.replicate memoryWords D.junk) with status := y.headD D.junk }
  t := t.write r.memOut (y.drop (1 + cellsOf r.out))
  for j in List.range r.out do
    let (u, b) := part t (y.getD (1 + j / 8) D.junk) (8 * (j % 8)) 8
    t := { u with out := u.out.setIfInBounds j b }
  for k in r.memOut.filter fun k => digitsAt ≤ k ∧ k < scratchAt do
    for j in List.range 4 do
      let (u, b) := part t (t.mem.getD k D.junk) (16 * j) 15
      t := { u with digit := u.digit.setIfInBounds (4 * (k - digitsAt) + j) b }
  return t

def digest (n : Nat) : G Unit := do
  on fun t => let r := t.call [200, 100 + n] (fun _ => []) ((List.range' 18 (cellsOf n)).map .n) 10; r.1.write (T 2) (r.2.drop 1)
  if D.form.bits < 8 * n then
    on fun t => t.into (T 2) [101] (fun _ => [lane "shift" [num 0, .const (8 * n - D.form.bits)] [.data 0 (number9 0) 0]]) (t.read (T 2))

/-- comb_of_bytes for a point seen once: the tables, if the point is on the curve -/
def point (on' : Bool) : G (Option (Array Node)) := do
  on fun t => { t with src := some (27, 36) }
  D.step ⟨2, D.form.size, slot 17, 0, 0, 0⟩
  D.step ⟨2, D.form.size, slot 18, 1, 0, 0⟩
  if !(← test "below" [num 0, num 1] (T 0 ++ number9 0)) then return none
  if !(← test "below" [num 0, num 1] (T 1 ++ number9 0)) then return none
  on (·.write (T 3) ((List.range 9).map fun k => .c (.ofNat 64 (D.b / 2 ^ (64 * k)))))
  D.factor on'
  go D 9
  if !(← zero 3) then return none
  let L := D.form.limbs
  if on' && D.method != 0 then
    go D 17
    let size := 32 / D.chain.tables
    let mut tabs := Array.replicate (D.words 4) D.junk
    for j in List.range (2 * D.chain.tables) do
      let (t, v) := (← get).t.call [106] (fun _ => [lane "table" ((List.range size).map fun e => .elem D.form.entryClass (List.range' (L * e) L)) [.data size (List.range (L * size)) 0]])
        ((← get).t.read ((List.range size).flatMap fun e => D.form.element (D.tabled + 32 * (j % 2) + D.windowPlaces.idxOf (j / 2, e)))) (L * size)
      on fun _ => t
      tabs := ((D.form.half ((D.comb 4).at'.getD (j / 2) 0) size (j % 2)).zip v).foldl (fun a x => a.setIfInBounds x.1 x.2) tabs
    on (·.write (D.copied.map (·.1)) (D.copied.map fun x => .c (.ofNat 64 x.2)))
    return some tabs
  go D 10
  let mut tabs := Array.replicate (D.words 2) D.junk
  for h in [0, 1] do
    let (t, v) := (← get).t.call [102] (fun _ => [lane "table" ((List.range 32).map fun e => .elem D.form.entryClass (List.range' (L * e) L)) [.data 32 (List.range (L * 32)) 0]])
      ((← get).t.read ((List.range 32).flatMap fun e => D.form.element (D.made + 32 * h + sixPlaces.idxOf e))) (L * 32)
    on fun _ => t
    tabs := ((D.form.half 0 32 h).zip v).foldl (fun a x => a.setIfInBounds x.1 x.2) tabs
  return some tabs

def compare : Nat → G Unit
  | 0 => finishWith 1
  | k + 1 => do
    if !(← test "check" [.const 1, num 0, num 1] (T 0 ++ number9 0)) then return ← finishWith 1
    go D 8
    if ← zero 3 then
      return ← on fun t => let r := t.call [100, 4, 1] (fun _ => []) (t.read (T 2)) 1; { r.1 with status := r.2.headD (.c 0) }
    D.step ⟨4, 0, slot 17, slot 17, slot 4, 0⟩
    compare k

def scalars (n : Nat) : G Bool := do
  digest D n
  go D 3 5 6
  branch (← get).t.status

def verify (n : Nat) : G Unit := do
  D.reset
  let some tabs ← point D false | finishWith 1
  if ← scalars D n then return ← finishWith 1
  go D 13
  D.pick 1
  go D 14 (tabs := tabs)
  if !(← zero 3) then return ← compare D 3
  go D 6
  if ← zero 2 then return ← compare D 3
  go D 11
  D.pick 1
  go D 7
  if ← branch (← get).t.status then return ← finishWith 1
  if !(← zero 3) then return ← compare D 3
  if !(← zero 2) then return ← finishWith 1
  D.step ⟨4, 0, slot 18, slot 18, slot 18, 0⟩
  D.step ⟨5, 0, slot 18, slot 18, slot 4, 0⟩
  go D 6
  compare D 3

def function (a n : Nat) : G Unit := do
  D.reset
  match a with
  | 0 => go D 0 0 0 D.secretTables
  | 1 =>
    let some tabs ← point D true | finishWith 1 true
    go D 1 (tabs := tabs)
  | 2 => digest D n; go D 2 0 1 D.secretTables
  | 3 => verify D n
  | 5 => if ← bound then (do D.factor true; go D 12 0 0 D.secretTables) else finishWith 1 true
  | _ =>
    if !(← bound) then return ← finishWith 1
    if ← scalars D n then return ← finishWith 1
    go D 4
    D.pick 2
    go D 5
    if !(← zero 3) then compare D 3 else verify D n

def glueFn (a n : Nat) (π : List Bool) : Isa.Fn × (Nat → List Lane) × (Nat → Option Nat) :=
  let r : Run := { prog := [], consts := [], tables := D.inputs, out := outBytes D.form.size a }
  let w := (function D a n).run ⟨Tape.start r, [], π⟩ |>.2
  let f := w.t.finish r
  (⟨f.1.nIn, f.1.body, w.tests ++ f.1.outs⟩, (f.2.getD · []), fun g => w.t.index.toList.findSome? fun x => match x.1 with | [200, i] => if x.2 = g then some i else none | _ => none)

def ok (a n : Nat) : Bool :=
  (Expect.paths (Expect.api unit D.consts a n)).all fun π => let g := glueFn D a n π; D.pathOk a n (D.apiGiven n) (· ≤ ·) g.2.1 g.2.2 π g.1

end NistP.Small.Model
