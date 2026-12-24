import Rep3.Spec.Plans
import Rep3.Spec.Sboxes
import Rep3.Spec.RealGame
import Test.Replay.Transcript
import Test.Replay.Memo
/-! Common to the replays of both MPC protocols: bit matrices, the record of gates and the streams of the Rust code. -/
namespace Test.Replay
open Faest Faest.Rep3 Faest.Rep3.Three
open List (range)

/-- The places of the bits of one value. The code writes elements of `F₁₆` in plain products in the basis `1, w, w², w³`. -/
structure Piece where
  places : List Nat
  poly : Bool := false

def linear (images : List Nat) (x : Bits) : Bits :=
  let y := (images.zip x).foldl (fun y (i, b) => if b then y ^^^ i else y) 0
  (range 4).map y.testBit
def toTower : Bits → Bits := linear [1, 4, 6, 14]
def fromTower : Bits → Bits := linear [1, 6, 2, 12]

def gather (pieces : List Piece) (bit : Nat → Bool) : Bits :=
  pieces.flatMap fun p => if p.poly then toTower (p.places.map bit) else p.places.map bit

def scatter (pieces : List Piece) (bytes : Nat) (x : Bits) : ByteArray := Id.run do
  let mut out : ByteArray := ⟨Array.replicate bytes 0⟩
  let mut x := x
  for p in pieces do
    let y := x.take p.places.length
    for (n, b) in p.places.zip (if p.poly then fromTower y else y) do
      if b then out := out.set! (n / 8) (out[n / 8]! ||| 1 <<< (n % 8).toUInt8)
    x := x.drop p.places.length
  return out

def bitAt (b : ByteArray) (n : Nat) : Bool := b[n / 8]! >>> (n % 8).toUInt8 &&& 1 == 1

/-- No place is used twice. The pieces have as many bits as the model says. -/
def distinct (pieces : List Piece) (bits bound : Nat) : Bool := Id.run do
  let mut seen := Array.replicate bound false
  let mut count := 0
  for p in pieces do
    for n in p.places do
      if seen.getD n true then return false
      seen := seen.set! n true
      count := count + 1
  return count == bits

def words (lanes : Nat) : Nat := (lanes + 63) / 64
def blocks (bytes : Nat) : Nat := (bytes + 15) / 16

abbrev Matrix := Array (Array (Sec Bool))
def Matrix.lanes (x : Matrix) : Nat := x[0]!.size
def Matrix.ofFn (rows lanes : Nat) (f : Nat → Nat → Sec Bool) : Matrix := (Array.range rows).map fun r => (Array.range lanes).map (f r)
def Matrix.get (x : Matrix) (r l : Nat) : Sec Bool := (x.getD r #[]).getD l fun _ => false
def Matrix.zip (f : Bool → Bool → Bool) (x y : Matrix) : Matrix := .ofFn x.size x.lanes fun r l =>
  let a := x.get r l; let b := y.get r l; fun s => f (a s) (b s)

def fieldOf : Nat → Subfield | 1 => .F2 | 2 => .F4 | 4 => .F16 | _ => .big
/-- Element `e` in lane `l`, and back. -/
def Matrix.element (x : Matrix) (k e l : Nat) : Lin :=
  let bits := (range k).map fun c => x.get (e * k + c) l
  fun s => (fieldOf k).decode ((if k == 4 then toTower else id) (bits.map (· s)))
def ofElements (k rows lanes : Nat) (f : Nat → Nat → Lin) : Matrix := .ofFn rows lanes fun r l =>
  let x := f (r / k) l; fun s => ((if k == 4 then fromTower else id) ((fieldOf k).encode (x s))).getD (r % k) false

def triples : List Nat → List (Nat × Nat × Nat) | a :: b :: c :: rest => (a, b, c) :: triples rest | _ => []

def valueMatrix (rows lanes : Nat) (v : Nat → Bool) : Matrix := .ofFn rows lanes fun r l => let b := v (64 * words lanes * r + l); fun _ => b

/-- The code's tower in the AES field is the image of `Tower` under this power. -/
def frobenius : Nat := 2 ^ (((range 8).find? fun k =>
  [Tower.g, Tower.w, Tower.Y].map (· ^ 2 ^ k) == [byte 0xbd, byte 0xe0, byte 0x43]).getD 8)

/-- The gates since the last check. -/
structure Unchecked where
  count : Nat := 0
  kinds : List Kind := []
  /-- for each kind, 512 lanes at a time -/
  lanes : Array (Array (Array Recorded)) := #[#[], #[], #[]]
  large : Array Nat := #[]

def Unchecked.gates (u : Unchecked) (k : Kind) : Array (Array Recorded) := u.lanes.getD k.ctorIdx #[]

def Unchecked.add (u : Unchecked) (k : Kind) (lanes : Nat) (gate : Nat → Recorded) : Unchecked :=
  let more := (Array.range ((lanes + 511) / 512)).map fun i => (Array.range (min 512 (lanes - 512 * i))).map fun l => gate (512 * i + l)
  { u with kinds := if k ∈ u.kinds then u.kinds else u.kinds ++ [k], lanes := u.lanes.modify k.ctorIdx (· ++ more) }

def Unchecked.bytes (u : Unchecked) : Nat :=
  64 * (32 * (u.gates .inversion).size + 16 * (u.gates .chi).size + 12 * (u.gates .product).size) + 48 * u.large.size

@[noinline] def relationIn (t : Array Relation) (a b : Nat) : Relation := t.getD (8 * a + b) ⟨[], []⟩

/-- The implemented plan. Unless `whole`, it leaves out unused gates, which add zero to every sum. -/
def Unchecked.plan (u : Unchecked) (whole : Bool) : Plan :=
  let T : Transcript := ⟨u.kinds, fun k => ((u.gates k).size + 63) / 64,
    fun k tile lane n => ((u.gates k).getD (64 * tile + n) #[]).getD lane {}, u.large.toList⟩
  let used (g : Grid) := (square (range 8)).any fun (a, b) => !(g.relation a b).terms.isEmpty
  let table (g : Grid) := (square (range 8)).toArray.map fun (a, b) => let r := g.relation a b; if r.terms.isEmpty then ⟨[], []⟩ else r
  if whole then T.plan else { T.plan with grids := (T.plan.grids.filter used).map fun g => { g with relation := relationIn (table g) } }

/-- The gate for rows `4 g` to `4 g + 3` of a vector in lane `l`, if the products are numbered from `first` on by element and lane. -/
def productGate (first k rows lanes g l : Nat) : Recorded :=
  let zs := ((range (4 / k)).map (g * (4 / k) + ·)).filterMap fun e => if e * k < rows then some (first + e * lanes + l) else none
  ⟨[cell (.x (zs.headD 0)), combine (((packing (fieldOf k)).zip zs).map fun t => (t.1, cell (.y t.2)))], [(fieldOf k, zs)]⟩

/-- `encode` of `tf-core/src/prg.rs` -/
def counter (n : Nat) : BitVec 128 := .ofNat _ <|
  [(0, 3, 0), (3, 3, 1), (6, 24, 2), (30, 24, 7), (54, 10, 13)].foldl (fun x (start, bits, place) => x ||| (n >>> start % 2 ^ bits) <<< (8 * place)) 0

def ctrBytes (seed : Seed) (count : Nat) : ByteArray := Id.run do
  let keys := fastKS (bytesOfNat (seed.extractLsb' 0 128).toNat 16)
  let mut out := ByteArray.emptyWithCapacity (16 * count)
  for n in [0:count] do out := out ++ fastEnc keys (bytesOfNat (seed.extractLsb' 128 128 ^^^ counter n).toNat 16)
  return out

/-- The faster arithmetic of build.py and the faster stream against the definitions. -/
def fastIsRight : Bool :=
  let r (i : Nat) := natOfBytes (shake 168 (bytesOfNat i 8) 32)
  let slow (n a b : Nat) := pmod (clmul a b) (modulus n)
  let bits := unpackBits (ctrBytes (.ofNat _ (r 0)) 600)
  ((range 200).all fun i => let (a, b) := (r i % 2 ^ 128 * (i % 7).min 1, r i / 2 ^ 128)
    (GF.mk (.ofNat 128 a) * ⟨.ofNat 128 b⟩).val.toNat == slow 128 a b &&
      dot (.ofNat 128 a) (.ofNat 128 b) == ((range 128).countP (fun j => a.testBit j && b.testBit j) % 2 == 1)) &&
  ((range 65536).all fun i => (byte (i / 256) * byte (i % 256)).val.toNat == slow 8 (i / 256) (i % 256)) &&
  ((range 16).all fun i => i == 0 || nibble i * (nibble i).inverse == 1) &&
  (range 60).all fun i => E2E.ctrStream counter (.ofNat _ (r 0)) (1277 * i) == bits.getD (1277 * i) false

end Test.Replay
