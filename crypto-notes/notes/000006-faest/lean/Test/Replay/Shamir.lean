import Shamir.Spec.Party
import Shamir.Spec.Polynomials
import Test.Replay.Calls
import Test.Potluck.Mutant
import Std.Data.HashSet
/-!
The members of `Shamir/Spec/Party.lean` against transcripts of the crate `tf-shamir`, as printed by its example `replay_shamir`. A
crate program becomes a listing and settings, tested against `Committee.Fits`. `slot` and `parts` say where the code places a
message's elements.
usage: replay-shamir FILE…
-/
namespace Test.Replay.Shamir
open Faest Faest.Rep3 Faest.Shamir
open Faest.Rep3.Three (Plan Recorded cell plainPlan)
open List (range finRange)
open Std (HashMap HashSet)

/-! ## Pieces as sums -/

/-- What occurs an odd number of times. -/
def odd (l : List Nat) : List Nat := l.eraseDups.filter (l.count · % 2 == 1)
def pickBy (images : List Nat) (b : Nat) (l : List Nat) : List Nat := (images.zip l).filterMap fun (x, a) => if x.testBit b then some a else none
/-- The places whose sum is coordinate `b`. -/
def sums (p : Piece) (b : Nat) : List Nat := if p.poly then pickBy [1, 4, 6, 14] b p.places else p.places[b]?.toList
/-- The coordinates whose sum stands at place number `i`. -/
def coordinates (p : Piece) (i : Nat) : List Nat := if p.poly then pickBy [1, 6, 2, 12] i (range 4) else [i]
def shift (a : Nat) (p : Piece) : Piece := { p with places := p.places.map (a + ·) }
def run (a size : Nat) : Piece := ⟨List.range' a size, false⟩

/-- For each of `size` places, the bits whose sum stands there, if the coordinates of the pieces are numbered from `first` on. -/
def spread (size first : Nat) (pieces : List Piece) : Array (List Nat) :=
  (pieces.foldl (init := (Array.replicate size [], first)) fun (a, at') p =>
    (p.places.zipIdx.foldl (fun a (x, i) => a.set! x ((coordinates p i).map (at' + ·))) a, at' + p.places.length)).1

@[noinline] def sumsIn (a : Array (List Nat)) (j b : Nat) : List Nat := a.getD (128 * j + b) []
def layoutOf (a : Array (List Nat)) : Layout := ⟨(a.size + 127) / 128, sumsIn a⟩

/-! ## The state of the code -/

structure Shape where
  (n k d direct : Nat)
  seeded : Bool

def Shape.court (h : Shape) (king i : Nat) : Bool := (i + h.n - king) % h.n < h.n - h.d
/-- The bits in a batch of masks. -/
def Shape.batch (h : Shape) : Nat := 64 * if h.seeded then 520 else h.k * (h.d + 1) * 136
def Shape.inParts (h : Shape) (bytes : Nat) : Bool := bytes * (h.n - 5) > h.direct

/-- How many bits of each kind of stream have been read. `low` is for the pad streams of the lower-numbered member of a pair. -/
structure Used where
  (own low high : Nat := 0)
  share : Array Nat

/-- The step in which a batch was made, its number in that step, and the streams at that time. -/
structure Batch where
  (step number : Nat)
  used : Used

structure Layer where
  pieces : HashMap Name Piece := {}
  /-- the king, and the first bit and the end of its slice -/
  slices : List (Nat × Nat × Nat) := []
  via : Bool := false

/-- The contents of the settings for one instruction. -/
structure Info where
  step : Nat := 0
  /-- the first batch of this step, and their number -/
  (first batches : Nat := 0)
  /-- the masks of each double sharing, numbered through all batches -/
  draws : Array Piece := #[]
  /-- for masked products: where their zero shares start and what is hashed -/
  zeros : Array Piece := #[]
  hashed : Array (List Nat) := #[]
  layer : Layer := {}
  (vars : Nat := 0) (fresh : Array (List Nat) := #[]) (mono : Array Nat := #[])
  (refill : List Nat := []) (taken : HashMap (List Nat) Nat := {})
  plan : Option Plan := none
  parts : Bool := false

structure Compiled where
  shape : Shape
  (secret pub : Array Matrix := #[])
  values : List ByteArray
  /-- the owner, the first bit, the number of bits and the place in the owner's share streams -/
  inputs : Array (Nat × Nat × Nat × Nat) := #[]
  (coins stage step turn head stockIds freshBits given : Nat := 0)
  used : Used
  batches : Array Batch := #[]
  /-- for every bit of every record of fresh sharings, its bits ordered as in the model -/
  records : Array (Array (List Nat)) := #[]
  stock : Array Nat := #[]
  (drawn : Nat := 0) (limit : Nat := 112 <<< 20) (whole : Bool)
  unchecked : Unchecked := {}
  /-- the receiver of each private bit, and the order of the code per output -/
  receivers : Array Nat := #[]
  infos : Array Info := #[]
  instrs : Array Instr := #[]

abbrev Compile := StateM Compiled

def emit (i : Instr) (info : Info) (steps : Nat) : Compile Unit :=
  modify fun c => { c with instrs := c.instrs.push i, infos := c.infos.push info, step := c.step + steps }

/-- `Masks::start`. It returns the first bit of the masks. -/
def masks (info : Info) (vectors spare : Nat) : Compile (Nat × Info) := do
  let c ← get
  let h := c.shape
  let missing := c.head + 512 * vectors - c.batches.size * h.batch
  let count := if missing = 0 then 0 else (missing + 512 * spare + h.batch - 1) / h.batch
  let info := if info.batches = 0 then { info with step := c.step, first := c.batches.size } else info
  for m in range count do
    modify fun c => { c with
      batches := c.batches.push ⟨c.step, info.batches + m, c.used⟩
      used := if h.seeded then { c.used with low := c.used.low + h.batch } else
        let s := 64 * 136 * h.k
        ⟨c.used.own + s, c.used.low + s, c.used.high + s, c.used.share.map (· + h.k * s)⟩ }
  modify fun c => { c with head := c.head + 512 * vectors }
  return (c.head, { info with batches := info.batches + count })

def addRecord (size : Nat) (pieces : List Piece) : Compile Unit := modify fun c =>
  { c with records := c.records.push (spread size c.freshBits pieces), freshBits := c.freshBits + (pieces.map (·.places.length)).sum }

/-- The bits of a record that hold nothing are masks that no product uses. -/
def padding (size : Nat) (pieces : List Piece) : List Piece :=
  let used := pieces.foldl (fun a p => p.places.foldl (·.set! · true) a) (Array.replicate size false)
  let free := (range size).filter (!used[·]!)
  ([128, 4, 2, 1].foldl (init := ([], free)) fun (done, free) size =>
    (done ++ (range (free.length / size)).map fun i => ⟨(free.drop (size * i)).take size, false⟩, free.drop (free.length / size * size))).1

def drawPadding (start : Nat) (pad : List Piece) : Compile Unit := do
  for (p, i) in pad.zipIdx do
    let c ← get
    emit (.mask [2, start, i] (fieldOf p.places.length)) { step := c.step, draws := #[shift start p] } 1

/-- `Party::certify`, after a refill of the stock by this many vectors. -/
def certify (refill : Option Nat) : Compile Info := do
  let mut info : Info := {}
  if let some vectors := refill then
    let (start, i) ← masks info vectors 9
    let c ← get
    let ids := List.range' c.stockIds (4 * vectors)
    info := { i with refill := ids, draws := ((range (4 * vectors)).map fun e => run (start + 128 * e) 128).toArray }
    addRecord (512 * vectors) [run 0 (512 * vectors)]
    modify fun c => { c with stock := c.stock ++ ids, stockIds := c.stockIds + 4 * vectors }
  let records := (← get).records
  let blocks := records.toList.flatMap fun r => (range ((r.size / 128 + 255) / 256)).map fun b => min 256 (r.size / 128 - 256 * b)
  let s := 8 + (if blocks.isEmpty then 0 else blocks.length.log2 + 1)
  let reversed (x bits : Nat) := (range bits).foldl (fun y b => 2 * y + (x >>> b) % 2) 0
  let mono := blocks.zipIdx.flatMap fun (size, b) => (range size).map fun i => reversed i 8 + 256 * reversed (b + 1) (s - 8)
  let (start, i) ← masks info ((s + 4) / 4) 0
  modify fun c => { c with records := #[], freshBits := 0 }
  return { i with vars := s, fresh := records.flatten, mono := mono.toArray
                  draws := i.draws ++ (range (s + 1)).map fun e => run (start + 128 * e) 128 }

def revealsInParts (h : Shape) (p : Plan) (m : Nat) : Bool :=
  h.inParts (16 * if m = 2 * p.folds.length + 3 then 2 * p.length + 1 else p.tossed (m / 2))

def itemKey : Item → List Nat | .toss _ s k => [s, k] | .reshared _ s (a, b) => [s, a, b] | .part _ l => [l] | _ => []

def check : Compile Unit := do
  let c ← get
  let p := c.unchecked.plan c.whole
  let info ← certify (some ((4096 - c.stock.size + 3) / 4))
  let (q, f) := (c.instrs.size, p.folds.length)
  let mut taken : HashMap (List Nat) Nat := {}
  for m in range (2 * f + 3) do
    let (early, late) := (needs q p m).partition (· matches .part ..)
    for items in [early, late] do
      let stock := (← get).stock
      taken := taken.insertMany ((items.map itemKey).zip (stock.extract (stock.size - items.length) stock.size).toList)
      modify ({ · with stock := stock.shrink (stock.size - items.length) })
  let twice := ((range (f + 2)).map (2 * ·) ++ [2 * f + 3]).countP (revealsInParts c.shape p)
  emit .check { info with taken, plan := p } (4 + 2 * (2 * f + 3) + 2 + twice)
  modify ({ · with unchecked := {} })

/-- `Shamir::verify`, and then the instruction. -/
def verify (i : Instr) (parts : Bool) : Compile Unit := do
  if (← get).unchecked.bytes > 0 then check
  if (← get).records.isEmpty then emit i { parts } (1 + parts.toNat) else emit i { ← certify none with parts } (5 + parts.toNat)

def recorded : Compile Unit := do
  let c ← get
  modify ({ · with drawn := 0 })
  if ((c.records.map (·.size / 8)).sum + c.unchecked.bytes) * c.shape.k > c.limit then
    if c.unchecked.bytes > 0 then check else verify (.opening []) false

/-- `Party::reshare`. It returns the number of the first product. -/
def reshare (ps : List Product) (pieces : List Piece) (vectors : Nat) : Compile Nat := do
  let (start, info) ← masks {} vectors 0
  let c ← get
  let h := c.shape
  let via := 64 * vectors * h.d > h.direct
  let kings := if via then max 1 (min h.n (((range (h.n + 2)).filter fun x => x * x ≤ 64 * vectors * h.n / 16384).length - 1)) else 1
  let slices := (range kings).map fun s => ((c.turn + s) % h.n, 512 * (s * vectors / kings), 512 * ((s + 1) * vectors / kings))
  let layer : Layer := ⟨.ofList ((ps.map (·.name)).zip pieces), slices, via⟩
  emit (.layer ps) { info with layer, draws := (pieces.map (shift start)).toArray } 2
  let pad := padding (512 * vectors) pieces
  drawPadding start pad
  addRecord (512 * vectors) (pieces ++ pad)
  modify fun c => { c with turn := (c.turn + kings) % h.n, stage := c.stage + 1, unchecked.count := c.unchecked.count + ps.length }
  return c.unchecked.count

/-- Matrices in sequence, whose elements have `k` rows. The order is by matrix, element and lane. -/
def matrices (shapes : List (Nat × Nat × Nat)) : List Piece × Nat :=
  shapes.foldl (init := ([], 0)) fun (pieces, start) (k, rows, lanes) =>
    (pieces ++ (range (rows / k)).flatMap fun e => (range lanes).map fun l =>
      ⟨(range k).map fun c => start + (e * k + c) * 64 * words lanes + l, k == 4⟩, start + 64 * rows * words lanes)

/-- A round of a gate: rows in groups of 512 lanes. The order is by lane. -/
def sliced (sizes : List Nat) (lanes : Nat) : List Piece := (range lanes).flatMap fun l => sizes.zipIdx.map fun (k, m) =>
  ⟨(range k).map fun c => 512 * (sizes.sum * (l / 512) + (sizes.take m).sum + c) + l % 512, false⟩

def random (instrs : List Instr) (k rows lanes : Nat) : Compile Unit := do
  let (pieces, bits) := matrices [(k, rows, lanes)]
  let vectors := (bits + 511) / 512
  let drawn := (← get).drawn
  let (start, info) ← masks {} vectors drawn
  for (i, p, m) in instrs.zip pieces.zipIdx do
    let step := (← get).step
    emit i { (if m = 0 then info else { step }) with draws := #[shift start p] } 1
  let pad := padding (512 * vectors) pieces
  drawPadding start pad
  addRecord (512 * vectors) (pieces ++ pad)
  recorded
  modify ({ · with drawn := drawn + vectors })

/-- The code cuts the words into runs, and combines the bits at one place of each run. This is the place of bit `v` of the model. -/
def placeInRuns (runs length v : Nat) : Nat := v % runs * length + v / runs
def runsOf (h : Shape) (parts : Bool) (values : List Matrix) : Nat × Nat :=
  let runs := h.k * if parts then h.d + 1 else 1
  (runs, 64 * (((values.map fun x => x.size * words x.lanes).sum + runs - 1) / runs))
def arranged (h : Shape) (parts : Bool) (values : List Matrix) : List Lin :=
  let bits := (values.flatMap fun x => (range x.size).flatMap fun r => (range (64 * words x.lanes)).map (x.get r)).toArray
  let (runs, length) := runsOf h parts values
  (range (runs * length)).map fun v => let b := bits.getD (placeInRuns runs length v) fun _ => false; fun s => .ofBool (b s)
def opensInParts (h : Shape) (values : List Matrix) : Bool := h.inParts (8 * (values.map fun x => x.size * words x.lanes).sum)

open Tower in
/-- `Sbox.direct`, with the squares added after each product. -/
def inverse (x : Sec B8) : Build (Sec B8) := do
  let y : Sec B8 := fun s => x s ^ 16
  let ab ← mulBytes 0 .F16 (fun s => lo (y s)) fun s => hi (y s)
  let N : Sec B8 := fun s => (ab s + lo (y s) ^ 2 + g * w * hi (y s) ^ 2) ^ 4
  let cd ← mulBytes 1 .F4 (fun s => lo' (N s)) fun s => hi' (N s)
  let t ← Sbox.scale' 2 (fun s => (cd s + lo' (N s) ^ 2 + g * hi' (N s) ^ 2) ^ 2) N
  Sbox.scale 3 t y

/-- All calls. The results of `open` come from the run. The masks of secret value `n` are named `[0, n, e, lane]`. -/
def call (name : String) (n : List Nat) : Compile Unit := do
  let c ← get
  let x (i : Nat) : Matrix := c.secret[n[i]!]!
  let create (x : Matrix) : Compile Unit := modify fun c => { c with secret := c.secret.push x }
  let record (f : Unchecked → Unchecked) : Compile Unit := modify fun c => { c with unchecked := f c.unchecked }
  let recordProduct (first k rows lanes : Nat) : Compile Unit :=
    (range ((rows + 3) / 4)).forM fun g => record (·.add .product lanes (productGate first k rows lanes g))
  match name with
  | "committee" | "shift" => pure ()
  | "limit" => modify ({ · with limit := n[0]! })
  | "input" =>
    for (o, rows, lanes) in triples n do
      let c ← get
      let (start, size) := (c.freshBits, 512 * ((rows * words lanes + 7) / 8))
      create (.ofFn rows lanes fun r l => inputBit 0 (start + 64 * words lanes * r + l))
      addRecord size [run 0 size]
      modify fun c => { c with inputs := c.inputs.push (o, start, size, c.used.share[o]!), values := c.values.tail
                               used.share := c.used.share.modify o (· + c.shape.k * size) }
    recorded
  | "random" =>
    create (.ofFn n[0]! n[1]! fun r l => coinBit (c.coins + r * n[1]! + l))
    modify ({ · with coins := c.coins + n[0]! * n[1]! })
    random ((range (n[0]! * n[1]!)).map fun j => .coin (c.coins + j)) 1 n[0]! n[1]!
  | "mask" =>
    let (k, rows, lanes) := (n[0]!, n[1]!, n[2]!)
    create (ofElements k rows lanes fun e l => (·.val (.mask [0, c.secret.size, e, l])))
    random ((range (rows / k)).flatMap fun e => (range lanes).map fun l => .mask [0, c.secret.size, e, l] (fieldOf k)) k rows lanes
  | "mul" =>
    let shapes := (triples n).map fun (k, _, y) => (k, c.secret[y]!.size, c.secret[y]!.lanes)
    let ps := (triples n).zipIdx.flatMap fun ((k, x, y), m) => (range (c.secret[y]!.size / k)).flatMap fun e =>
      (range c.secret[y]!.lanes).map fun l =>
        { name := [3, c.stage, m, e, l], field := fieldOf k, x := c.secret[x]!.element k 0 l, y := c.secret[y]!.element k e l : Product }
    let (pieces, bits) := matrices shapes
    let mut first ← reshare ps pieces ((bits + 511) / 512)
    for ((k, rows, lanes), m) in shapes.zipIdx do
      recordProduct first k rows lanes
      create (ofElements k rows lanes fun e l => (·.val (.result [3, c.stage, m, e, l])))
      first := first + rows / k * lanes
    recorded
  | "masked" =>
    let (k, rows, lanes) := (n[0]!, (x 2).size, (x 2).lanes)
    let ps := (range (rows / k)).flatMap fun e => (range lanes).map fun l =>
      (⟨[0, n[3]!, e, l], fieldOf k, (x 1).element k 0 l, (x 2).element k e l, (x 4).element k e l, true⟩ : Product)
    let (pieces, bits) := matrices [(k, rows, lanes)]
    emit (.layer ps) { step := c.step, zeros := (pieces.map (shift c.used.low)).toArray, hashed := spread bits 0 pieces
                       layer := ⟨.ofList ((ps.map (·.name)).zip pieces), [(0, 0, bits)], false⟩ } 2
    recordProduct c.unchecked.count k rows lanes
    modify fun c => { c with pub := c.pub.push (ofElements k rows lanes fun e l => (·.pub [0, n[3]!, e, l]))
                             used.low := c.used.low + 128 * blocks (bits / 8), unchecked.count := c.unchecked.count + ps.length }
    recorded
  | "inverse" =>
    let lanes := 512 * (((x 0).lanes + 511) / 512)
    let boxes := (Array.range lanes).map fun l =>
      let bits := (Array.range 8).map ((x 0).get · l)
      (inverse fun s => (⟨bvOfFn 8 fun r => bits[r]! s⟩ : B8) ^ (256 / frobenius)).run 1 (6 * (1024 * 1024 * c.stage + l))
    let mut first := #[]
    for (sizes, t) in [[4], [2], [2, 2], [4, 4]].zipIdx do
      let ps := boxes.toList.flatMap fun b => (b.2.filter (·.2.round = t)).map fun g => g.2.product g.1
      first := first.push (← reshare ps (sliced sizes lanes) (sizes.sum * lanes / 512))
    record fun u => u.add .inversion lanes fun l =>
      let (ab, cd, sc, ta) := (first[0]! + l, first[1]! + l, first[2]! + 2 * l, first[3]! + 2 * l)
      ⟨[cell (.x ab), cell (.y ab), cell (.x cd), cell (.y cd), cell (.x sc), cell (.x ta)],
        [(.F16, [ab]), (.F4, [cd]), (.F4, [sc, sc + 1]), (.F16, [ta]), (.F16, [ta + 1])]⟩
    create (.ofFn 8 (x 0).lanes fun r l => let y := (boxes.getD l (fun _ => 0, [])).1; fun s => (y s ^ frobenius).val.getLsbD r)
    recorded
  | "chi" =>
    let lanes := 512 * (((x 0).lanes + 511) / 512)
    let ps := (range lanes).flatMap fun l => (range 5).map fun j =>
      { name := [3, c.stage, j, l], field := .F2, x := (x 0).element 1 j l, y := (x 0).element 1 ((j + 1) % 5) l : Product }
    let first ← reshare ps (sliced [1, 1, 1, 1, 1] lanes) (5 * lanes / 512)
    record fun u => u.add .chi lanes fun l =>
      let z := first + 5 * l
      ⟨(range 5).map fun j => cell (.x (z + j)), [(.F2, [z, z + 1, z + 2, z + 3]), (.F2, [z + 4])]⟩
    create (.ofFn 5 (x 0).lanes fun j l =>
      let a := (x 0).get j l; let b := (x 0).get ((j + 2) % 5) l
      fun s => a s ^^ b s ^^ K.bit (s.val (.result [3, c.stage, (j + 1) % 5, l])))
    recorded
  | "big" =>
    let row (x : Matrix) (r : Nat) : Lin := let bits := x[r]!; fun s => ⟨bvOfFn 128 fun l => bits[l]! s⟩
    let ps := (range (x 0).size).map fun r => { name := [3, c.stage, r], field := .big, x := row (x 0) r, y := row (x 1) r : Product }
    let first ← reshare ps ((range ps.length).map fun r => run (128 * r) 128) ((ps.length + 3) / 4)
    record fun u => { u with large := u.large ++ (range ps.length).map (first + ·) }
    create (.ofFn ps.length 128 fun r l s => (s.val (.result [3, c.stage, r])).val.getLsbD l)
    recorded
  | "xor" => create ((x 0).zip xor (x 1))
  | "rows" => create (n.tail.toArray.map ((x 0)[·]!))
  | "lanes" => create ((x 0).map (·.extract n[1]! n[2]!))
  | "stack" => create ((n.toArray.map (c.secret[·]!)).flatten)
  | "concat" => create ((Array.range (x 0).size).map fun r => (n.toArray.map (c.secret[·]![r]!)).flatten)
  | "constant" => modify ({ · with pub := c.pub.push (valueMatrix n[0]! n[1]! (bitAt c.values.head!)), values := c.values.tail })
  | "add" => create ((x 0).zip xor c.pub[n[1]!]!)
  | "and" => create ((x 0).zip and c.pub[n[1]!]!)
  | "choose" => create (if c.pub[n[0]!]!.get 0 0 ⟨fun _ => 0, fun _ => 0⟩ then x 1 else x 2)
  | "give" =>
    let bits := arranged c.shape false [x 1]
    verify (.give fun a => if a = 0 then some bits else none) false
    modify fun c => { c with receivers := c.receivers ++ Array.replicate bits.length n[0]! }
  | "open" =>
    let values := n.map (c.secret[·]!)
    verify (.opening (arranged c.shape (opensInParts c.shape values) values)) (opensInParts c.shape values)
  | _ => panic! name

/-- The code's words, from the model's bits. -/
def inWords (h : Shape) (parts : Bool) (values : List Matrix) (v : Bits) : Array Bool :=
  let (runs, length) := runsOf h parts values
  (v.zipIdx.foldl (fun a (b, i) => a.set! (placeInRuns runs length i) b) (Array.replicate (runs * length) false)).extract 0
    (64 * (values.map fun x => x.size * words x.lanes).sum)

def afterOpening (c : Compiled) (n : List Nat) (v : Bits) : Compiled :=
  let values := n.map (c.secret[·]!)
  let v := inWords c.shape (opensInParts c.shape values) values v
  (values.foldl (init := (c, 0)) fun (c, start) x =>
    ({ c with pub := c.pub.push (valueMatrix x.size x.lanes fun j => v.getD (start + j) false) }, start + 64 * words x.lanes * x.size)).1

def listing : List (String × List Nat) → Compiled → Listing
  | [], _ => .done
  | (name, n) :: rest, c =>
    let c' := ((call name n).run c).2
    let instrs := (c'.instrs.extract c.instrs.size c'.instrs.size).toList
    if name == "open" then .seq instrs.dropLast (.step (instrs.getLastD .check) fun v => listing rest (afterOpening c' n v))
    else .seq instrs (listing rest c')

/-- The branch in which zeros are opened. All branches have the same settings. -/
def compile (calls : List (String × List Nat)) (c : Compiled) : Compiled :=
  calls.foldl (init := c) fun c (name, n) => let c := ((call name n).run c).2; if name == "open" then afterOpening c n [] else c

/-- The outputs as the example prints them. -/
def printed (calls : List (String × List Nat)) (c : Compiled) (i : Nat) (o : Output) : List ByteArray :=
  let pad (v : Array Bool) : ByteArray := packBits (v.toList ++ List.replicate (127 - (v.size + 127) % 128) false)
  let (a, b, _) := calls.foldl (init := (ByteArray.empty, ByteArray.empty, o.opened, o.given 0)) fun (a, b, x, y) (name, n) =>
    let values := (match name with | "give" => n.tail | "open" => n | _ => []).map (c.secret[·]!)
    let parts := name == "open" && opensInParts c.shape values
    let size := (runsOf c.shape parts values).1 * (runsOf c.shape parts values).2
    match name with
    | "open" => (a ++ pad (inWords c.shape parts values (x.take size)), b, x.drop size, y)
    | "give" => (a, if n[0]! = i then b ++ pad (inWords c.shape parts values (y.take size)) else b, x, y.drop size)
    | _ => (a, b, x, y)
  [a, b]

/-! ## Settings -/

variable {n : Nat} [NeZero n]
instance : Inhabited Info := ⟨{}⟩
instance : Inhabited Batch := ⟨⟨0, 0, { share := #[] }⟩⟩
instance : Inhabited Piece := ⟨⟨[], false⟩⟩

/-- Word `w` of plane `p` in a dealing of `total` words, which is cut into strips of 136. -/
def stripWord (k total w p : Nat) : Nat := w / 136 * k * 136 + p * min 136 (total - w / 136 * 136) + w % 136

def inputAt (c : Compiled) (b : Nat) : Nat × Nat × Nat × Nat := (c.inputs.find? fun (_, start, size, _) => b < start + size).getD default
def inputPlace (c : Compiled) (b p : Nat) : Nat :=
  let (_, start, size, _) := inputAt c b
  64 * stripWord c.shape.k (size / 64) ((b - start) / 64) p + b % 64

def supply (c : Compiled) (info : Info) : Supply n where
  batches := if c.shape.seeded then 0 else 68 * info.batches
  hashed := layoutOf info.hashed
  origin t b := (sums info.draws[t]! b).map fun g =>
    let (made, off) := (c.batches[g / c.shape.batch]!, g % c.shape.batch)
    ⟨info.step - made.step, 68 * made.number + off % 8704 / 128, off / 8704, off % 128⟩
  place id t lane p b :=
    let k := c.shape.k
    let used (_ : Unit) := c.batches[info.first + t / 68]!.used
    match id with
    | .group _ => sums info.draws[t]! b
    | .own _ => [(used ()).own + 8704 * lane + 128 * (t % 68) + b]
    | .share j _ => [(used ()).share[j.val]! + 8704 * (lane * k + p) + 128 * (t % 68) + b]
    | .pad i j =>
      if lane = k then (sums info.draws[t]! b).map fun g => c.batches[g / c.shape.batch]!.used.low + g % c.shape.batch
      else if lane = k + 1 then sums info.zeros[t]! b
      else [(if i < j then (used ()).low else (used ()).high) + 8704 * lane + 128 * (t % 68) + b]

def Layer.kings (l : Layer) : Kings n where
  first _ := Fin.ofNat n l.slices.head!.1
  piece m j b :=
    let p := l.pieces[m]!
    let mine := (l.slices.lookup j.val).elim [] fun (lo, hi) => (range p.places.length).filter fun i => lo ≤ p.places[i]! ∧ p.places[i]! < hi
    odd (((sums { p with places := range p.places.length } b).filter (· ∈ mine)).flatMap (coordinates p))

def settings (c : Compiled) : Settings n :=
  let info (before : List Instr) := c.infos[before.length]!
  { king := fun before => (info before).layer.kings
    via := fun before => (info before).layer.via
    plan := fun before => (info before).plan.getD (plainPlan [])
    first := ⟨fun | .share _ _, b, _, p, _ => [(inputAt c b).2.2.2 + inputPlace c b p] | _, _, _, _, _ => [], 0, fun _ _ => [], .plain 0⟩
    supply := fun before _ => supply c (info before)
    vars := fun before _ => (info before).vars
    weights := fun before _ _ => ⟨layoutOf (info before).fresh, ((info before).mono[·]!)⟩
    refill := fun before m => if m = 0 then (info before).refill else []
    taken := fun before it => (info before).taken[itemKey it]!
    parts := fun before m => (info before).plan.elim (info before).parts (revealsInParts c.shape · m) }

/-! ## Messages -/

inductive Slot where
  /-- 16 bytes -/
  | whole (byte : Nat)
  /-- places outside the message are `none` -/
  | bits (F : Subfield) (places : List (Option Nat)) (poly : Bool)

def Slot.read (b : ByteArray) : Slot → K
  | .whole a => ⟨.ofNat _ (natOfBytes (b.extract a (a + 16)))⟩
  | .bits F places poly => F.decode ((if poly then toTower else id) (places.map (·.any (bitAt b))))

/-- An element that does not fit its places makes the message longer. -/
def Slot.write (b : ByteArray) (x : K) : Slot → ByteArray
  | .whole a => (bytesOfNat x.val.toNat 16).copySlice 0 b a 16
  | .bits F places poly => (places.zip ((if poly then fromTower else id) (F.encode x))).foldl (init := if F.proj x = x then b else b.push 0) fun
    | b, (some p, true) => b.set! (p / 8) (b[p / 8]! ||| 1 <<< (p % 8).toUInt8)
    | b, (none, true) => b.push 0
    | b, _ => b

section
variable (c : Compiled) (G : Committee n) (layer : Layer) (op : Op n) (i j : Fin n)

def opensBits : Op n → Bool | .opening .. | .give .. | .spread (.opening ..) => true | _ => false
def dealing : Nat := 8 * 136 * G.ν * G.ν
def dealings : List Nat := if (G.dealKeys op i j).isEmpty then [] else List.replicate (op.batches / 68) (dealing G)
def ownInputs : List (Nat × Nat × Nat × Nat) := c.inputs.toList.filter (·.1 = i.val)
/-- The bits of the layer that go from `i` to `j`. -/
def slice : Nat × Nat :=
  ((if layer.via then layer.slices.lookup (if op matches .settle .. then i else j).val else none).getD layer.slices.head!.2)

/-- The lengths of the code's messages. -/
def parts : List Nat := match op with
  | .input .. => (ownInputs c i).map (G.ν * ·.2.2.1 / 8)
  | .draw .. => dealings G op i j
  | .layer .. | .settle .. => dealings G op i j ++
    if (G.keys op i j).any (· matches .product _) then [((slice layer op i j).2 - (slice layer op i j).1) / 8] else []
  | op => [if opensBits op then (G.keys op i j).length / 8 else 16 * (G.keys op i j).length]

def slot (groups : Nat) : Key G.ν → Slot
  | .deal b k p => .whole (b / 68 * dealing G + 8 * 136 * (k * G.ν + p) + 16 * (b % 68))
  | .input _ b p =>
    .bits .F2 [some (G.ν * (((ownInputs c i).takeWhile (·.2.1 < (inputAt c b).2.1)).map (·.2.2.1)).sum + inputPlace c b p)] false
  | .product m =>
    let (p, (lo, hi), start) := (layer.pieces[m]!, slice layer op i j, if G.scheme.court i j ∧ i ≠ j ∧ op matches .layer .. then 8 * (op.batches / 68 * dealing G) else 0)
    .bits (fieldOf p.places.length) (p.places.map fun x => if lo ≤ x ∧ x < hi then some (start + x - lo) else none) p.poly
  | .sum k => .whole (16 * k)
  | .plane g q =>
    if opensBits op then .bits .F2 [some (q * groups + g)] false else .whole (16 * (q * max 1 groups + g))

/-- In a certification the code sends the bits of a share in the place of its planes. -/
def toShare (m : Msg) : Msg := match op with
  | .certify .. => (finRange G.ν).map fun q => (G.scheme.pack i q).eval fun k p => if k.val = 0 then m.getD p 0 else 0
  | _ => m
def toPlanes (m : Msg) : Msg := match op with
  | .certify .. => (finRange G.ν).map fun p => Shamir.sum fun q : Fin G.ν => times (Small.planes i (Small.power q) p) (m.getD q 0)
  | _ => m
end

variable (c : Compiled) (G : Committee n) (path : List (Op n × Layer)) (i j : Fin n)

/-- The messages of the model that the code's messages stand for. One of another length stands for one of another length. -/
def decode (wire : List ByteArray) : List Msg := Id.run do
  let mut out := #[]
  let mut wire := wire
  for (op, layer) in path do
    if G.link op i j then
      let sizes := parts c G layer op i j
      let got := wire.take sizes.length
      let all := got.foldl (· ++ ·) .empty
      if (got.zip sizes).any fun (m, size) => m.size ≠ size then return (out.push []).toList
      if got.length < sizes.length then break
      let groups := G.groups j op
      out := out.push (toPlanes G op i ((G.keys op i j).map fun key => (slot c G layer op i j groups key).read all))
      wire := wire.drop sizes.length
  return out.toList

def encode (sent : List Msg) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut sent := sent
  for (op, layer) in path do
    if G.link op i j then
      let m :: rest := sent | break
      let sizes := parts c G layer op i j
      let groups := G.groups j op
      let all := ((G.keys op i j).zip (toShare G op i m)).foldl (init := ⟨.replicate sizes.sum 0⟩) fun b (key, x) =>
        (slot c G layer op i j groups key).write b x
      for (size, k) in sizes.zipIdx do
        out := out.push (all.extract (sizes.take k).sum (if k + 1 = sizes.length then all.size else (sizes.take k).sum + size))
      sent := rest
  return out

def elementsOf (b : ByteArray) : Msg := (range (b.size / 16)).map fun e => (Slot.whole (16 * e)).read b
def bytesOf (m : Msg) : ByteArray := m.foldl (fun b x => b ++ bytesOfNat x.val.toNat 16) .empty

/-! ## The hypotheses of the theorem -/

/-- The rank over `F₂` of these sums. -/
def rank (rows : List (List Nat)) : Nat := Id.run do
  let mut pivots : HashMap Nat (List Nat) := {}
  for row in rows do
    let mut row := odd row
    for _ in [0:64] do
      let some top := row.max? | break
      match pivots[top]? with
      | some p => row := odd (row ++ p)
      | none => pivots := pivots.insert top row; break
  return pivots.size

def independent (rows : List (List Nat)) : Bool := rank rows == rows.length
def keeps (L : Layout) (size : Nat) : Bool :=
  rank ((range L.count).flatMap fun e => (range 128).map fun b => (L.sums e b).filter (· < size)) == size
def nodup (l : List Nat) : Bool := (HashSet.ofList l).size == l.length

/-- `Committee.Reads` -/
def reads (op : Op n) (s : StreamId n) : List (Subfield × Nat × Nat × Nat) :=
  let batches (planes : Nat) := (range op.batches).flatMap fun b => (range G.ν).flatMap fun k => (range planes).map (.big, b, k, ·)
  let draws (k : Nat) := if G.seeded then op.draws.zipIdx.map fun (e, t) => (e.2, t, k, 0) else []
  match s, op with
  | .share a _, .input bits _ => (bits.filter fun (x, b) => G.roles.owner x b = a).flatMap fun (x, b) => (range G.ν).map (.F2, b, x.val, ·)
  | .own _, _ => batches 1
  | .share .., _ => batches G.ν
  | .pad a b, _ => batches 1 ++
    if a < b then draws G.ν ++ op.products.zipIdx.filterMap fun (p, t) => if p.masked then some (p.field, t, G.ν + 1, 0) else none else []
  | .group _, _ => draws 0

/-- The clauses of `Committee.Fits`, for one stream of every kind and every dealer of inputs. -/
def fits (B : Nat) (path : List (Op n)) : Bool :=
  let ops := path.toArray
  let streams : List (StreamId n) := [.own 0, .pad 0 1, .pad 1 0, .group 0] ++ (c.inputs.toList.map fun o => Fin.ofNat n o.1).eraseDups.map fun a => .share a (a - 1)
  let origins := path.zipIdx.flatMap fun (op, r) => op.draws.zipIdx.flatMap fun (e, t) => (range e.2.size).map fun b => (r, op.supply.origin t b)
  (streams.all fun s =>
    let rows := path.flatMap fun op => (reads G op s).flatMap fun (F, t, k, p) => (range F.size).map (op.supply.place s t k p)
    independent rows && rows.all (·.all (· < B))) &&
  (G.seeded || origins.all (fun (r, l) => l.all fun o => o.back ≤ r && o.batch < (ops.getD (r - o.back) .compare).batches && o.output < G.scheme.batch && o.bit < 128) &&
    independent (origins.map fun (r, l) => l.map fun o => (((r - o.back) <<< 20 + o.batch) <<< 10 + o.output) <<< 7 + o.bit)) &&
  nodup (path.flatMap Op.stocked) && nodup (path.flatMap Op.taken) &&
  (path.foldl (init := (true, ({} : HashSet Nat))) fun (ok, seen) op => (ok && op.taken.all seen.contains, seen.insertMany op.stocked)).1 &&
  path.all fun
    | .layer ps king via u => keeps u.hashed (Three.packedSize (Three.maskedOf ps)) && (!via || (ordinary ps).all fun p => (range p.field.size).all fun b =>
      let w := p.field.decode ((range p.field.size).map (· == b)); (Shamir.sum fun j => king.part p j w) == w)
    | .certify _ s w fresh => s ≤ 32 && keeps w.toLayout (bitCount fresh) && nodup ((range w.count).map w.mono) &&
      (range w.count).all fun j => 0 < w.mono j && w.mono j < 2 ^ s
    | _ => true

/-- Planted faults in the settings, which `fits` must refuse. -/
def spoiled (c : Compiled) : Compiled :=
  let again {α : Type} (a : Array α) : Array α := a.back?.elim a (a.setIfInBounds 0 ·)
  { c with
    batches := if mutant "reused stream" then c.batches.map ({ · with used.own := 0 }) else c.batches
    infos := c.infos.map fun i => { i with
      draws := if mutant "reused mask" then again i.draws else i.draws
      zeros := if mutant "reused zero" then again i.zeros else i.zeros
      fresh := if mutant "uncertified bit" then i.fresh.setIfInBounds 0 [] else i.fresh
      hashed := if mutant "unhashed bit" then i.hashed.setIfInBounds 0 [] else i.hashed
      mono := if mutant "repeated monomial" then again i.mono else i.mono
      refill := if mutant "repeated stock" then (again i.refill.toArray).toList else i.refill
      layer.slices := if mutant "lost piece" then i.layer.slices.map fun (king, lo, hi) => (king, lo + 1, hi) else i.layer.slices } }

/-! ## The replay -/

def toArray {a b : Nat} (t : Table a b) : Array (Array Bool) := .ofFn fun i => .ofFn (t i)
@[noinline] def look {a b : Nat} (t : Array (Array Bool)) : Table a b := fun i p => t[i.val]![p.val]!
@[noinline] def look₁ {a b : Nat} (t : Nat → Array (Array Bool)) (x : Nat) : Table a b := fun i p => (t x)[i.val]![p.val]!
@[noinline] def look₂ {a b x y : Nat} (t : Fin x × Fin y → Array (Array Bool)) (u : Fin x) (v : Fin y) : Table a b := fun i p => (t (u, v))[i.val]![p.val]!
def number (Q : Members n) : Nat := (finRange n).foldr (fun i x => 2 * x + (Q i).toNat) 0
@[noinline] def lookOne {b : Nat} (t : Nat → Array (Array Bool)) (Q : Members n) : Table n b := fun i p => (t (number Q))[i.val]![p.val]!
@[noinline] def lookFill {b : Nat} (t : Nat × Fin n × Fin b → Array (Array Bool)) (Q : Members n) (u : Fin n) (v : Fin b) : Table n b :=
  fun i p => (t (number Q, u, v))[i.val]![p.val]!

/-- The same scheme, with every table computed once. -/
def tabulate (S : Scheme n) : Scheme n := { S with
  checks := (S.checks.map toArray).map look, degree := (S.degree.map toArray).map look, parity := (S.parity.map toArray).map look
  unit := look (toArray S.unit)
  one := lookOne (memo% fun Q : Nat => toArray (S.one (Q.testBit ·)))
  fill := lookFill (memo% fun (Q, i, p) => toArray (S.fill (Q.testBit ·) i p))
  pack := look₂ (memo% fun (i, q) => toArray (S.pack i q))
  unpack := look₂ (x := 1) (memo% fun (_, k) => toArray (S.unpack k)) 0
  mix := look₁ (memo% fun a => toArray (S.mix a))
  extend := look₂ (memo% fun (i, q) => toArray (S.extend i q))
  decode := look₂ (memo% fun (i, q) => toArray (S.decode i q)) }

def lastBlock : USize := global 20
def block (seed : Shamir.Seed) (b : Nat) : ByteArray :=
  fastEnc (fastKS (bytesOfNat seed.1.val.toNat 16)) (bytesOfNat (seed.2.val ^^^ counter b).toNat 16)
/-- `ctrStream` -/
def expand (_ : StreamId n) (seed : Shamir.Seed) (k : Nat) : Bool := bitAt (lookback₂ (located lastBlock) block seed (k / 128)) (k % 128)

def replayWith (S : Scheme n) (h : Shape) (calls : List (String × List Nat)) (most : Nat) (whole : Bool) (r : Run) : Except String Count := do
  let values := (r.all ["value"]).map fun l => unhex l.head!
  let start : Compiled := { shape := h, values, step := 1, used := { share := .replicate n 0 }, whole }
  let c := compile calls start
  let hash (m : Msg) : K × K := let x := elementsOf (shake 168 (bytesOf m) 32); (x.getD 0 0, x.getD 1 0)
  let G : Committee n := ⟨S, h.seeded, ⟨fun _ b => .ofNat n (inputAt c b).1, fun _ k => .ofNat n c.receivers[k]!⟩, hash⟩
  let inputs (a : Party) := if a = 0 then (c.inputs.map (·.2.2.1)).sum else 0
  let input : Bits := (c.inputs.toList.zip values).flatMap fun ((_, _, size, _), v) => (range size).map fun b => b < 8 * v.size && bitAt v b
  let ops := (settings c).path inputs c.instrs.toList
  let layers : HashMap Name Layer := .ofList (c.infos.toList.flatMap fun i => i.layer.pieces.keys.map (·, i.layer))
  let path := ops.map fun op => (op, match op with | .layer (p :: _) .. | .settle (p :: _) .. => layers.getD p.name {} | _ => {})
  -- The settings are the same in all runs of a program, and the first run has no corrupt member.
  let B := if mutant "short streams" then 2 ^ 10 else 2 ^ 32
  unless ops.length == c.step && (r.nat ["honest"] < n || fits c G B ((settings (spoiled c)).path inputs c.instrs.toList)) do
    throw "the settings do not fit"
  let groups := if h.seeded then G.quorums else []
  let mut total : Count := {}
  for i in ((finRange n).filter fun i => (r.get? ["end", toString i]).isSome).take most do
    let wire (a b : Fin n) := r.messages (toString a) (toString b)
    let peers := (finRange n).filter (· ≠ i)
    -- The code sends the strings for the groups first, and a fifth string for each pair, which goes into the private streams.
    let own := (elementsOf (r.bytes ["seeds", toString i])).toArray
    let mine := groups.filter (setOf · i)
    let seed (x : Array K) (e : Nat) : Shamir.Seed := (x.getD (2 * e) 0, x.getD (2 * e + 1) 0)
    let fifth (j : Fin n) := seed own (mine.length + 5 * j + 4)
    let first (j : Fin n) := (elementsOf ((wire j i).getD 0 .empty)).toArray
    let secret := peers.foldl (init := fifth i) fun s j =>
      let (a, b) := (fifth j, seed (first j) ((first j).size / 2 - 1)); (s.1 + a.1 + b.1, s.2 + a.2 + b.2)
    let pair (a b : Fin n) (e : Nat) := seed own (mine.length + 5 * (if a = i then b else a) + (if a < b then 0 else 2) + e)
    let fresh : StreamId n → Shamir.Seed
      | .own _ => secret | .share a b => pair a b 0 | .pad a b => pair a b 1 | .group Q => seed own (mine.idxOf Q)
    let name := (wire i peers.head!).getD 1 .empty
    -- A first message of another length stops the code. The model reads what is missing as zero.
    let short := peers.any fun j => (wire j i)[0]?.any (·.size ≠ 32 * (5 + mine.countP (setOf · j)))
    let got := Array.ofFn fun j : Fin n => if j = i then [] else
      let m := (first j).toList
      let setup := [(m.drop (m.length - 10)).take 8 ++ m.take (m.length - 10), (unpackBits ((wire j i).getD 1 .empty)).map GF.ofBool]
      if short then [] else setup.take (wire j i).size ++ decode c G path j i ((wire j i).toList.drop 2)
    let t := ((protocol G inputs fun _ => ⟨listing calls start, settings c⟩).start G.ids expand fresh i (unpackBits name) fun _ => input).run (got.getD · [])
    for j in peers do
      let sent := t.sent j
      let setup := (sent.take 1).map (fun m => bytesOf (m.drop 8 ++ m.take 8 ++ [(fifth j).1, (fifth j).2])) ++
        ((sent.drop 1).take 1).map fun m => packBits (m.map K.bit)
      total := total.add (← sameMessages s!"{i} to {j}" (setup.toArray ++ encode c G path i j (sent.drop 2)) (wire i j))
    let reason := " ".intercalate ((r.get? ["end", toString i, "stop"]).getD [])
    -- The code reads one message at a time, so it can see a wrong length while another message of the round is missing.
    if (t.status matches .stopped) != reason.startsWith "Abort" && reason != "Abort(\"message length\")" then
      throw s!"{i}: stops in one and waits in the other"
    let result := match t.status with | .output o => some (printed calls c i o) | _ => none
    total := total.add (← sameEnd (toString i) result (r.output (toString i)))
  unless total.parties == min most (r.nat ["honest"]) do throw "a member is missing"
  return total

def lastScheme : USize := global 21
def replay (most : Nat) (whole : Bool) (r : Run) : IO (Except String Count) := do
  let calls := (r.all ["call"]).map fun l => (l.head!, l.tail.map String.toNat!)
  let some [n + 1, seeded, direct] := calls.lookup "committee" | return .error "no committee"
  let S := lookback (located lastScheme) (fun _ => tabulate (shamir (n + 1))) n
  return replayWith S ⟨n + 1, S.ν, S.d, direct, seeded == 1⟩ calls (if (calls.lookup "shift").isSome then 1 else most) whole r

end Test.Replay.Shamir

open Test.Replay in
/-- `MEMBERS` bounds how many members each run replays. If the others shift their shares, it is just the first member. -/
def main (args : List String) : IO UInt32 := do
  unless fastIsRight && frobenius < 256 do throw (.userError "the fast arithmetic differs from that of Spec")
  Test.Replay.main (Shamir.replay (((← IO.getEnv "MEMBERS").bind (·.toNat?)).getD 64) (← IO.getEnv "WHOLE").isSome) args
