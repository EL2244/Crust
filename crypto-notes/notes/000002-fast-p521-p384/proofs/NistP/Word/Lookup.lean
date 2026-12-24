import NistP.Word.Outline
/-!
# Finding the plain form of a table lookup

`tabulate` guesses, from values at random inputs, a function made of `sel` statements and masked negations that
equals a given constant-time table lookup, and the cases for `sameByCases`.  Nothing here is trusted.
-/
namespace NistP.Word
open Isa Isa.Sym

def runFlat (f : Fn) (x : Array W) : Array W := Id.run do
  let mut v := x
  for s in f.body do
    v := Stmt.exec (fun _ _ => []) v s
  return f.outs.toArray.map (·.eval (v.getD · 0))

def randomWords (seed n : Nat) : Array W := Id.run do
  let mut s : UInt64 := seed.toUInt64 * 0x9e3779b97f4a7c15 + 1
  let mut r := #[]
  for _ in [0:n] do
    s := s + 0x9e3779b97f4a7c15
    let a := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
    let b := (a ^^^ (a >>> 27)) * 0x94d049bb133111eb
    r := r.push (BitVec.ofNat 64 (b ^^^ (b >>> 31)).toNat)
  return r

/-- Single bits (input, position), sorted, as runs. -/
def runsOf (l : List (Nat × Nat)) : List Bits :=
  l.foldr (fun (i, p) acc => match acc with
    | s :: r => if s.i = i ∧ s.lo = p + 1 then ⟨i, p, s.len + 1⟩ :: r else ⟨i, p, 1⟩ :: acc
    | [] => [⟨i, p, 1⟩]) []

def setBits (x : Array W) (bits : List (Nat × Nat)) (v : Nat) : Array W := Id.run do
  let mut x := x
  let mut k := 0
  for (i, p) in bits do
    let m : W := 1#64 <<< p
    x := x.modify i fun w => if v.testBit k then w ||| m else w &&& ~~~m
    k := k + 1
  return x

/-- What a result is in one case: an input, a constant, or a constant less an input. -/
inductive Shape where
  | same (a : Atom)
  | neg (i : Nat) (c : W)
  deriving DecidableEq, Inhabited

/-- The bits of the inputs `digits` that statements of `f` read. -/
def bitsRead (f : Fn) (digits : List Nat) : List (Nat × Nat) := Id.run do
  let mut s : Std.HashSet (Nat × Nat) := {}
  let all (i : Nat) (lo len : Nat) (s : Std.HashSet (Nat × Nat)) :=
    if digits.contains i then (List.range (min len (64 - lo))).foldl (fun s j => s.insert (i, lo + j)) s else s
  for st in f.body do
    match st with
    | .cat l => for x in l do if let .n i := x.src then s := all i x.lo x.len s
    | _ => for a in st.atoms do if let .n i := a then s := all i 0 64 s
  return (s.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).toList

/-- `f` is flat; `digits` are the inputs that hold the digits; `rng` narrows the random inputs (a mask for each
input) where the method needs that; `form` chooses how negation is written (1: `(w xor m) + (m and (c + 1))`,
2: a choice between `c - w` and `w`, 3: `(w xor m) - m + (m and c)`). -/
def tabulate (f : Fn) (digits : List Nat) (form : Nat := 1) (maxBits : Nat := 10) :
    Except String (Fn × List (List Bits × List Nat)) := do
  let some fb := flattenBytes f | throw "cannot flatten"
  let n := f.nIn
  let cand := bitsRead fb digits
  -- on which bits does each result depend
  let mut deps : Array (List (Nat × Nat)) := Array.replicate f.outs.length []
  let samples := (List.range 6).map fun s => let x := randomWords (s + 1) n; (x, runFlat fb x)
  for (i, p) in cand.reverse do
    let mut hit : Array Bool := Array.replicate f.outs.length false
    for (x, y) in samples do
      let y' := runFlat fb (x.modify i (· ^^^ (1#64 <<< p)))
      for j in [0:y.size] do if y[j]! != y'[j]! then hit := hit.set! j true
    for j in [0:hit.size] do if hit[j]! then deps := deps.modify j ((i, p) :: ·)
  -- results whose sets of bits meet form a group
  let mut groups : Array (List (Nat × Nat) × Array Nat) := #[]
  for j in [0:deps.size] do
    let d := deps[j]!
    match groups.findIdx? fun g => if d.isEmpty then g.1.isEmpty else d.any g.1.contains with
    | some k => groups := groups.modify k fun (b, o) => (cand.filter fun x => b.contains x || d.contains x, o.push j)
    | none => groups := groups.push (d, #[j])
  let mut body := f.body.toArray
  let mut next := n + bodyWidth f.body
  let mut outs := f.outs.toArray
  let mut res : Array (List Bits × List Nat) := #[]
  for (bits, js) in groups do
    if bits.isEmpty then
      res := res.push ([], js.toList)
      continue
    if bits.length > maxBits then throw s!"results {js} depend on {bits.length} bits: {bits}"
    let some cone := flatten .nil 0 (fb.pick js.toList) | throw "cannot flatten a group"
    let mut shapes : Array (Array Shape) := Array.replicate js.size #[]
    for v in [0:2 ^ bits.length] do
      let x := setBits (randomWords (1000 + v) n) bits v
      let x' := setBits (randomWords (5000 + v) n) bits v
      let y := runFlat cone x
      let y' := runFlat cone x'
      let mut byVal : Std.HashMap W Nat := {}
      let mut byDiff : Std.HashMap W Nat := {}
      for i in [0:n] do
        byVal := byVal.insert x[i]! i
        byDiff := byDiff.insert (x'[i]! - x[i]!) i
      for j in [0:js.size] do
        let s ← if y[j]! == y'[j]! then pure (Shape.same (.c y[j]!)) else
          match byVal[y[j]!]?, byDiff[y[j]! - y'[j]!]? with
          | some i, _ => pure (.same (.n i))
          | none, some i => pure (.neg i (y[j]! + x[i]!))
          | none, none => throw s!"result {js[j]!} in case {v} of {bits} is no input, constant or negation"
        shapes := shapes.modify j (·.push s)
    let isNeg : Shape → Bool := fun | .neg .. => true | _ => false
    let src : Shape → Atom := fun | .neg i _ => .n i | .same a => a
    let idx := next
    body := body.push (.cat ((runsOf bits).map (·.slice)))
    next := next + 1
    let mut masks : Std.HashMap (List Bool) Nat := {}
    for j in [0:js.size] do
      let sh := shapes[j]!
      let w := next
      body := body.push (.sel (.n idx) (sh.toList.map src))
      next := next + 1
      let some (.neg _ c) := sh.find? isNeg | outs := outs.set! js[j]! (.n w)
      unless sh.all (fun | .neg _ c' => c' == c | _ => true) do throw s!"result {js[j]!}: several constants"
      -- constants among the alternatives don't show whether they were negated: they may follow any bit
      let fits (k : Nat) (pol : Bool) := (List.range sh.size).all fun v =>
        (match sh[v]! with | .same (.c _) => v.testBit k != pol | s => isNeg s == (v.testBit k == pol))
      let pattern := sh.toList.map isNeg
      let m ← match masks[pattern]? with
        | some m => pure m
        | none => do
          match (List.range bits.length).findSome? fun k => [true, false].findSome? fun p => if fits k p then some (k, p) else none with
          | some (k, pol) =>
            body := body.push (.cat [⟨.n bits[k]!.1, bits[k]!.2, 1⟩])
            body := body.push (if pol then .op .sub (.c 0) (.n next) (.c 0) else .op .sub (.n next) (.c 1) (.c 0))
            next := next + 2
          | none =>
            body := body.push (.sel (.n idx) (pattern.map fun b => .c (if b then -1 else 0)))
            next := next + 1
          masks := masks.insert pattern (next - 1)
          pure (next - 1)
      if form = 2 then
        body := body ++ #[.op .sub (.c c) (.n w) (.c 0), .op (.tern 202) (.n m) (.n next) (.n w)]
        next := next + 2
      else if form = 3 then
        body := body ++ #[.op .xor (.n w) (.n m) (.c 0), .op .sub (.n next) (.n m) (.c 0), .op .and (.n m) (.c c) (.c 0),
          .op .add (.n (next + 1)) (.n (next + 2)) (.c 0)]
        next := next + 4
      else
        body := body ++ #[.op .xor (.n w) (.n m) (.c 0), .op .and (.n m) (.c (c + 1)) (.c 0), .op .add (.n next) (.n (next + 1)) (.c 0)]
        next := next + 3
      outs := outs.set! js[j]! (.n (next - 1))
    -- further bits that the proof by cases needs
    let g : Fn := ⟨n, body.toList, outs.toList⟩
    let some gc := (flatten .nil 0 (g.pick js.toList)).bind flattenBytes | throw "cannot flatten the plain form"
    let others := (bitsRead cone digits).filter (!bits.contains ·)
    let works (extra : List (Nat × Nat)) :=
      let b := runsOf bits ++ runsOf extra
      let total := 2 ^ bitsLen b
      (List.range 8).all fun k => sameAt true .nil 0 cone gc [] [] n (fixBits b (k * 2654435761 % total) (idArgs n))
    let tries := [[]] ++ others.map ([·]) ++ [others]
    let some extra := tries.find? works | throw s!"no cases found for the results {js} (bits {bits}, others {others})"
    if bits.length + extra.length > maxBits + 4 then throw s!"too many cases for the results {js}"
    res := res.push (runsOf bits ++ runsOf extra, js.toList)
  -- keep the statements that are used, in their own form
  let g : Fn := ⟨n, body.toList, outs.toList⟩
  let mut ranges : Array (Nat × Nat) := #[]
  let mut k := 0
  for d in deadOf g do
    if !d then ranges := ranges.push (k, k + 1)
    k := k + 1
  let mut map : Std.HashMap Nat Nat := {}
  let mut kept : Array Stmt := #[]
  let mut i := n
  let mut j := n
  let ren (map : Std.HashMap Nat Nat) : Atom → Id Atom := fun
    | .n k => if k < n then .n k else .n map[k]!
    | a => a
  for (s, d) in g.body.zip (deadOf g) do
    if !d then
      kept := kept.push (mapAtomsM (ren map) s)
      for e in [0:s.width] do map := map.insert (i + e) (j + e)
      j := j + s.width
    i := i + s.width
  return (⟨n, kept.toList, g.outs.map (ren map)⟩, res.toList)

end NistP.Word
