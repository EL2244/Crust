import Test.Replay.Calls
/-!
The parties of `Rep3/Spec/Party.lean` against transcripts of the crate `tf-rep3`, which its example `replay_rep3` prints. A
program for the crate becomes a listing with the implemented plan, and one `Frame` per step, which says where the code puts
the bits of the step in its messages and finds them in its streams.
usage: replay-rep3 FILE…
-/
namespace Test.Replay.Rep3
open Faest Faest.Rep3 Faest.Rep3.Three
open List (range)

/-! ## Frames -/

/-- A message of the model holds the byte lengths of the code's messages and the places in their concatenation. -/
structure Message where
  parts : List Nat
  pieces : List Piece

def straight (bits : Nat) : List Piece := [⟨range bits, false⟩]
def Message.plain (bits : Nat) : Message := ⟨[bits / 8], straight bits⟩

structure Frame where
  /-- by sender; a message that is not listed has the same bits in the code -/
  (toPrev toNext : Party → Option Message := fun _ => none)
  /-- the places of the first use of `σ_j`, and how many blocks the code has read by then -/
  main : Party → List Piece × Nat := fun _ => ([], 0)
  /-- the code also sends an empty message to the successor and waits for the predecessor's at the end of the call -/
  (announce awaits : Bool := false)

/-- Matrices, one message each, whose elements have `k` rows. The order is by matrix, element and lane. -/
def matrices (shapes : List (Nat × Nat × Nat)) : Message × List Piece × Nat :=
  shapes.foldl (init := (⟨[], []⟩, [], 0)) fun (m, stream, used) (k, rows, lanes) =>
    let pieces (start : Nat) : List Piece := (range (rows / k)).flatMap fun e => (range lanes).map fun l =>
      ⟨(range k).map fun c => start + (e * k + c) * 64 * words lanes + l, k == 4⟩
    let bytes := 8 * rows * words lanes
    (⟨m.parts ++ [bytes], m.pieces ++ pieces (8 * m.parts.sum)⟩, stream ++ pieces (128 * used), used + blocks bytes)

/-- A round of a gate: rows in groups of 512 lanes, of which the message leaves out the unused bytes. The order is by lane. -/
def sliced (sizes : List Nat) (lanes : Nat) : Frame :=
  let rows := sizes.sum
  let pieces (width : Nat → Nat) : List Piece := (range lanes).flatMap fun l => sizes.zipIdx.map fun (k, n) =>
    ⟨(range k).map fun c => 512 * rows * (l / 512) + width (l / 512) * ((sizes.take n).sum + c) + l % 512, false⟩
  { toPrev := fun _ => some ⟨[rows * lanes / 8], pieces fun i => min 512 (lanes - 512 * i)⟩
    main := fun _ => (pieces fun _ => 512, 4 * rows * ((lanes + 511) / 512)) }

def elementsFrame (count : Nat) : Frame := { main := fun _ => (straight (128 * count), count) }

def checkFrames (p : Plan) : List Frame := (p.ops []).map fun op => elementsFrame (op.need 0 .main / 128)

/-! ## From calls to instructions -/

/-- The bits that the code opens: whole words, and then zeros up to a whole block. -/
def padded (values : List Matrix) : List Lin :=
  let bits := values.flatMap fun x => (range x.size).flatMap fun r => (range (64 * words x.lanes)).map (x.get r)
  (bits ++ List.replicate (127 - (bits.length + 127) % 128) fun _ => false).map fun (b : Sec Bool) s => .ofBool (b s)

/-- A name starts with 1 if the code multiplies Shamir shares. -/
def shamir (p : Product) : Bool := p.name.head? == some 1 || p.field == .big

structure Compiled where
  (secret pub : Array Matrix := #[])
  values : List ByteArray
  inputs : Party → Nat := fun _ => 0
  coins : Nat := 0
  stage : Nat := 2
  unchecked : Unchecked := {}
  /-- whether the code has fixed the seeds, or the inputs, or has yet to wait for the empty message -/
  (seeds fixed owed : Bool := false)
  (limit : Nat := 256 <<< 20) (whole : Bool)

/-- An instruction, the frames of its steps, and its settings. -/
structure Step where
  instr : Instr
  frames : List Frame
  plan : Option Plan := none
  manner : Manner := { shamir }

abbrev Compile := StateM (Compiled × Array Step)

def emit (i : Instr) (frames : List Frame) (plan : Option Plan := none) (manner : Manner := { shamir }) : Compile Unit :=
  modify fun (c, steps) => (c, steps.push ⟨i, frames, plan, manner⟩)
def change (f : Compiled → Compiled) : Compile Unit := modify fun (c, steps) => (f c, steps)
def create (x : Matrix) : Compile Unit := change fun c => { c with secret := c.secret.push x }
def record (f : Unchecked → Unchecked) : Compile Unit := change fun c => { c with unchecked := f c.unchecked }

def check : Compile Unit := do
  let c := (← get).1
  let p := c.unchecked.plan c.whole
  emit .check (checkFrames p) p
  change fun c => { c with unchecked := {}, seeds := true, fixed := true }

/-- Returns the number of the first product. -/
def layer (ps : List Product) (f : Frame) (manner : Manner := { shamir }) : Compile Nat := do
  let c := (← get).1
  let announce := !c.seeds && (f.toNext 0).isNone
  emit (.layer ps) [{ f with announce }] none manner
  change fun c => { c with owed := c.owed || announce, seeds := true, stage := c.stage + 1, unchecked.count := c.unchecked.count + ps.length }
  return c.unchecked.count

def endLayer : Compile Unit := do
  modify fun (c, steps) => if c.owed then
    ({ c with owed := false }, steps.modify (steps.size - 1) fun s => { s with frames := s.frames.map ({ · with awaits := true }) }) else (c, steps)
  if (← get).1.unchecked.bytes > (← get).1.limit then check

def reveal (i : Instr) : Compile Unit := do
  if (← get).1.unchecked.bytes > 0 then check
  emit i (if (← get).1.fixed then [{}] else [{}, {}])
  change fun c => { c with seeds := true, fixed := true }

def draw (instrs : List Instr) (k rows lanes : Nat) : Compile Unit := do
  let (_, pieces, used) := matrices [(k, rows, lanes)]
  for (i, p, n) in instrs.zip pieces.zipIdx do
    emit i [{ main := fun _ => ([p], if n + 1 = pieces.length then used else 0) }]

/-- Four rows of a vector make one gate in each lane. -/
def recordProduct (first k rows lanes : Nat) : Compile Unit := do
  for g in range ((rows + 3) / 4) do
    record fun u => u.add .product lanes (productGate first k rows lanes g)

/-- Every call except `open`, whose results come from the run. The masks of secret value `n` have the names `[0, n, e, lane]`. -/
def call (name : String) (n : List Nat) : Compile Unit := do
  let c := (← get).1
  let x (i : Nat) : Matrix := c.secret[n[i]!]!
  match name with
  | "limit" => change ({ · with limit := n[0]! })
  | "input" =>
    for (o, rows, lanes) in triples n do
      let i : Party := Fin.ofNat 3 o
      let start := (← get).1.inputs i
      create (.ofFn rows lanes fun r l => inputBit i (start + r * lanes + l))
      change fun c => { c with inputs := fun j => if j = i then start + rows * lanes else c.inputs j, values := c.values.tail }
  | "random" =>
    draw ((range (n[0]! * n[1]!)).map fun j => .coin (c.coins + j)) 1 n[0]! n[1]!
    create (.ofFn n[0]! n[1]! fun r l => coinBit (c.coins + r * n[1]! + l))
    change ({ · with coins := c.coins + n[0]! * n[1]! })
  | "mask" =>
    let (k, rows, lanes) := (n[0]!, n[1]!, n[2]!)
    draw ((range (rows / k)).flatMap fun e => (range lanes).map fun l => .mask [0, c.secret.size, e, l] (fieldOf k)) k rows lanes
    create (ofElements k rows lanes fun e l => (·.val (.mask [0, c.secret.size, e, l])))
  | "mul" =>
    let shapes := (triples n).map fun (k, _, y) => (k, c.secret[y]!.size, c.secret[y]!.lanes)
    let ps := (triples n).zipIdx.flatMap fun ((k, x, y), m) => (range (c.secret[y]!.size / k)).flatMap fun e =>
      (range c.secret[y]!.lanes).map fun l =>
        { name := [c.stage, m, e, l], field := fieldOf k, x := c.secret[x]!.element k 0 l, y := c.secret[y]!.element k e l : Product }
    let (message, stream) := matrices shapes
    let mut first ← layer ps { toPrev := fun _ => some message, main := fun _ => stream }
    for ((k, rows, lanes), m) in shapes.zipIdx do
      recordProduct first k rows lanes
      create (ofElements k rows lanes fun e l => (·.val (.result [c.stage, m, e, l])))
      first := first + rows / k * lanes
    endLayer
  | "masked" =>
    let (k, rows, lanes) := (n[0]!, (x 2).size, (x 2).lanes)
    let ps := (range (rows / k)).flatMap fun e => (range lanes).map fun l =>
      (⟨[0, n[3]!, e, l], fieldOf k, (x 1).element k 0 l, (x 2).element k e l, (x 4).element k e l, true⟩ : Product)
    let (message, stream) := matrices [(k, rows, lanes)]
    let first ← layer ps { toPrev := fun _ => some message, toNext := fun _ => some message, main := fun _ => stream }
      (slicedManner shamir k (rows / k) lanes)
    recordProduct first k rows lanes
    change fun c => { c with pub := c.pub.push (ofElements k rows lanes fun e l => (·.pub [0, n[3]!, e, l])) }
    endLayer
  | "inverse" =>
    let lanes := 8 * (((x 0).lanes + 7) / 8)
    let boxes := (Array.range lanes).map fun l =>
      let bits := (Array.range 8).map ((x 0).get · l)
      (Sbox.direct 0 fun s => (⟨bvOfFn 8 fun r => bits[r]! s⟩ : B8) ^ (256 / frobenius)).run 1 (6 * (1024 * 1024 * c.stage + l))
    let mut first := #[]
    for (sizes, t) in [[4], [2], [2, 2], [4, 4]].zipIdx do
      let ps := boxes.toList.flatMap fun b => (b.2.filter (·.2.round = t)).map fun g => g.2.product g.1
      first := first.push (← layer ps (sliced sizes lanes))
    record fun u => u.add .inversion lanes fun l =>
      let (ab, cd, sc, ta) := (first[0]! + l, first[1]! + l, first[2]! + 2 * l, first[3]! + 2 * l)
      ⟨[cell (.x ab), cell (.y ab), cell (.x cd), cell (.y cd), cell (.x sc), cell (.x ta)],
        [(.F16, [ab]), (.F4, [cd]), (.F4, [sc, sc + 1]), (.F16, [ta]), (.F16, [ta + 1])]⟩
    create (.ofFn 8 (x 0).lanes fun r l => let y := (boxes.getD l (fun _ => 0, [])).1; fun s => (y s ^ frobenius).val.getLsbD r)
    endLayer
  | "chi" =>
    let lanes := 8 * (((x 0).lanes + 7) / 8)
    let ps := (range lanes).flatMap fun l => (range 5).map fun j =>
      { name := [c.stage, j, l], field := .F2, x := (x 0).element 1 j l, y := (x 0).element 1 ((j + 1) % 5) l : Product }
    let first ← layer ps (sliced [1, 1, 1, 1, 1] lanes)
    record fun u => u.add .chi lanes fun l =>
      let z := first + 5 * l
      ⟨(range 5).map fun j => cell (.x (z + j)), [(.F2, [z, z + 1, z + 2, z + 3]), (.F2, [z + 4])]⟩
    create (.ofFn 5 (x 0).lanes fun j l =>
      let a := (x 0).get j l; let b := (x 0).get ((j + 2) % 5) l
      fun s => a s ^^ b s ^^ K.bit (s.val (.result [c.stage, (j + 1) % 5, l])))
    endLayer
  | "big" =>
    let row (x : Matrix) (r : Nat) : Lin := let bits := x[r]!; fun s => ⟨bvOfFn 128 fun l => bits[l]! s⟩
    let ps := (range (x 0).size).map fun r => { name := [c.stage, r], field := .big, x := row (x 0) r, y := row (x 1) r : Product }
    let first ← layer ps (elementsFrame ps.length)
    record fun u => { u with large := u.large ++ (range ps.length).map (first + ·) }
    create (.ofFn ps.length 128 fun r l s => (s.val (.result [c.stage, r])).val.getLsbD l)
    endLayer
  | "xor" => create ((x 0).zip xor (x 1))
  | "rows" => create (n.tail.toArray.map ((x 0)[·]!))
  | "lanes" => create ((x 0).map (·.extract n[1]! n[2]!))
  | "stack" => create ((n.toArray.map (c.secret[·]!)).flatten)
  | "constant" =>
    change ({ · with pub := c.pub.push (valueMatrix n[0]! n[1]! (bitAt c.values.head!)), values := c.values.tail })
  | "add" => create ((x 0).zip xor c.pub[n[1]!]!)
  | "and" => create ((x 0).zip and c.pub[n[1]!]!)
  | "choose" => create (if c.pub[n[0]!]!.get 0 0 ⟨fun _ => 0, fun _ => 0⟩ then x 1 else x 2)
  | "give" => reveal (.give fun i => if i.val = n[0]! then some (padded [x 1]) else none)
  | "open" => reveal (.opening (padded (n.map (c.secret[·]!))))
  | _ => panic! name

instance : Inhabited Compiled := ⟨{ values := [], whole := false }⟩

def afterOpening (c : Compiled) (n : List Nat) (v : Bits) : Compiled :=
  let v := v.toArray
  (n.foldl (init := (c, 0)) fun (c, start) i =>
    let x := c.secret[i]!
    ({ c with pub := c.pub.push (valueMatrix x.size x.lanes fun j => v.getD (start + j) false) }, start + 64 * words x.lanes * x.size)).1

def listing : List (String × List Nat) → Compiled → Listing
  | [], _ => .done
  | (name, n) :: rest, c =>
    let (c, steps) := ((call name n).run (c, #[])).2
    let instrs := steps.toList.map (·.instr)
    if name == "open" then .seq instrs.dropLast (.step (instrs.getLastD .check) fun v => listing rest (afterOpening c n v))
    else .seq instrs (listing rest c)

/-- The steps of the branch in which zeros are opened. All branches have the same frames and plans. -/
def steps (calls : List (String × List Nat)) (c : Compiled) : Compiled × Array Step :=
  calls.foldl (init := (c, #[])) fun s (name, n) =>
    let (c, steps) := ((call name n).run s).2
    (if name == "open" then afterOpening c n [] else c, steps)

/-! ## Streams and messages -/

/-- The places in the code's stream `j` of the bits that the model reads in sequence, and the number of blocks. -/
def streamLayout (path : List (Op × Frame)) (j : Party) : List Piece × Nat :=
  let (pieces, used) := path.foldl (init := (#[], 0)) fun (pieces, used) (op, f) =>
    let shift (by' : Nat) (p : Piece) : Piece := { p with places := p.places.map (128 * by' + ·) }
    let (main, a) := f.main j
    let b := op.need j .pad / 128
    let hashed := ((f.toNext 0).map (8 * ·.parts.sum)).or (op.shows (j + 2))
    (pieces ++ main.map (shift used) ++ (straight (op.need j .pad)).map (shift (used + a)) ++
      (straight (op.need j .keys)).map (shift (used + a + b)), used + a + b + hashed.elim 0 (17 + · / 2048))
  (pieces.toList, used)

def messageOf (op : Op) (f : Frame) (toNext : Bool) (sender : Party) : Option Message :=
  (if toNext then op.sizeToNext sender else op.sizeToPrev sender).map fun bits =>
    ((if toNext then f.toNext sender else f.toPrev sender).getD (.plain bits))

/-- The model's messages that the code's messages represent. One of another length represents one of another length. Unless
the empty message has `arrived`, the party gets no further than the step in which the code waits for it. -/
def decode (path : List (Op × Frame)) (toNext : Bool) (sender : Party) (wire : List ByteArray) (arrived := true) : List Bits := Id.run do
  let mut out := (wire.take 2).toArray.map unpackBits
  let mut wire := wire.drop 2
  for (op, f) in path do
    if toNext && f.announce then wire := wire.tail
    if f.awaits && !arrived then break
    if let some m := messageOf op f toNext sender then
      let parts := wire.take m.parts.length
      if parts.length < m.parts.length then break
      out := out.push <| if parts.map (·.size) == m.parts then gather m.pieces (bitAt (parts.foldl (· ++ ·) .empty))
        else List.replicate (8 * m.parts.sum + 1) false
      wire := wire.drop m.parts.length
  return out.toList

/-- The code's messages for those of the model. `other` is the number of messages to the predecessor. -/
def encode (path : List (Op × Frame)) (toNext : Bool) (sender : Party) (sent : List Bits) (other : Nat) : Array ByteArray := Id.run do
  let mut out := (sent.take 2).toArray.map packBits
  let mut sent := sent.drop 2
  let mut other := other - 2
  for (op, f) in path do
    if toNext && f.announce && other > 0 then out := out.push .empty
    if (op.sizeToPrev sender).isSome then other := other - 1
    if let some m := messageOf op f toNext sender then
      let x :: rest := sent | continue
      let all := scatter m.pieces m.parts.sum x
      for (size, n) in m.parts.zipIdx do out := out.push (all.extract (m.parts.take n).sum ((m.parts.take n).sum + size))
      sent := rest
  return out

structure Expander where
  bits : Party × Seed → ByteArray

def replay (whole : Bool) (r : Run) : IO (Except String Count) := do
  let calls := (r.all ["call"]).map fun l => (l.head!, l.tail.map String.toNat!)
  let values := (r.all ["value"]).map fun l => unhex l.head!
  let start : Compiled := { values, whole }
  let (last, steps) := steps calls start
  let plans := steps.filterMap (·.plan)
  let manners := steps.map (·.manner)
  let S : Settings := ⟨0, fun before => manners.getD before.length { shamir }, fun before => plans.getD (before.countP (· matches .check)) (plainPlan [])⟩
  let shapes := triples ((calls.lookup "input").getD [])
  let inputFrame (i : Party) := matrices (shapes.filterMap fun (o, rows, lanes) => if o = i.val then some (1, rows, lanes) else none)
  let input (i : Party) : Bits := (shapes.zip values).flatMap fun ((o, rows, lanes), v) =>
    if o = i.val then gather (matrices [(1, rows, lanes)]).1.pieces (bitAt v) else []
  let ops := S.path last.inputs (steps.toList.map (·.instr))
  let frames := { toPrev := fun i => some (inputFrame i).1, main := fun j => (inputFrame (j + 2)).2 : Frame } :: steps.toList.flatMap (·.frames)
  let path := ops.zip frames
  let layouts := (List.finRange 3).toArray.map (streamLayout path)
  let parties := List.finRange 3
  unless ops.length == frames.length && frobenius < 256 && ((range 16).all fun x => let b := (range 4).map x.testBit; toTower (fromTower b) == b) &&
      (parties.all fun j => distinct layouts[j.val]!.1 (bitsRead ops j) (128 * layouts[j.val]!.2)) &&
      path.all fun (op, f) => parties.all fun i => [false, true].all fun d => (messageOf op f d i).all fun m =>
        distinct m.pieces ((if d then op.sizeToNext i else op.sizeToPrev i).getD 0) (8 * m.parts.sum) do
    return .error "the frames do not fit the listing"
  let expander : Expander := ⟨memo% fun (j, seed) =>
    let bytes := ctrBytes seed layouts[j.val]!.2
    ⟨(gather layouts[j.val]!.1 (bitAt bytes)).toArray.map (·.toUInt8)⟩⟩
  let π := protocol last.inputs fun _ => ⟨listing calls start, S⟩
  let mut total : Count := {}
  for i in parties do
    if (r.get? ["end", toString i]).isNone then continue
    let wire (a b : Party) := r.messages (toString a) (toString b)
    let fresh (j : Party) : Seed := ofBits 256 (unpackBits (wire i j)[0]!)
    let proc := π.start (fun j seed n => (expander.bits (j, seed))[n]! == 1) (fresh (i + 2), fresh (i + 1)) i (unpackBits ((wire i (i + 1)).getD 1 .empty)) (input i)
    let (p, n) := (decode path true (i + 2) (wire (i + 2) i).toList, decode path false (i + 1) (wire (i + 1) i).toList ((wire (i + 2) i)[2]?.any (·.isEmpty)))
    let t := proc.run p n
    let result := match t.status with | .output (a, b) => some [packBits a, packBits b] | _ => none
    match (do
      let a ← sameMessages s!"{i} to {i + 2}" (encode path false i t.toPrev 0) (wire i (i + 2))
      let b ← sameMessages s!"{i} to {i + 1}" (encode path true i t.toNext t.toPrev.length) (wire i (i + 1))
      -- The code reads one message at a time, so it can see a wrong length while the other message of the round is missing.
      let reason := " ".intercalate ((r.get? ["end", toString i, "stop"]).getD [])
      if (t.status matches .stopped) != reason.startsWith "Abort" && reason != "Abort(\"message length\")" then
        throw s!"{i}: stops in one and waits in the other"
      pure (a.add (b.add (← sameEnd (toString i) result (r.output (toString i))))) : Except String Count) with
    | .ok c => total := total.add c
    | .error e => return .error e
  return if total.parties = r.nat ["honest"] then .ok total else .error "an honest party is missing"

end Test.Replay.Rep3

def main (args : List String) : IO UInt32 := do
  unless Test.Replay.fastIsRight do throw (.userError "the fast arithmetic differs from that of Spec")
  Test.Replay.main (Test.Replay.Rep3.replay ((← IO.getEnv "WHOLE").isSome)) args
