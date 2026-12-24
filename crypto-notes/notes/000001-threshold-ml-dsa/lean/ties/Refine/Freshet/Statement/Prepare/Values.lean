import Refine.Freshet.Statement.Gather
/-!
# The preparation on bytes: sizes, hashes, lots and dealings

A dealer shares two rows of values mod q. The low row has degree f and its values at zero: the seeds of all lots, the openings
of the key lots, the master, 36 values for each view and 16 masks. The high row has degree e and its values at the slots: the
packed first part of each lot, and 10 masks.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec
open Refine.Nilas (label padOf drawnVec used bodyBytes padBytes)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen seedBytes lagrange points blend inner addVals subVals shuffled)
variable (O : Oracles)

/-! ## The group and the shape -/

/-- The sizes, the members and the matrix with its seed. -/
structure Group where (s : Setting) (m : Members) (a : Rho × Mat)
/-- The points of the slots. -/
def slotPoints (s : Setting) : Vals := (List.range s.slots).map slot
namespace Group
variable (g : Group)
/-- What a state keeps in order to refuse another group. -/
def mark : Bytes := List.ofFn g.a.1 ++ g.m.hash
/-- Party l is among the f parties that follow dealer i in cyclic order. -/
def Streams (i l : ℕ) : Prop := 1 ≤ (l + g.s.n - i) % g.s.n ∧ (l + g.s.n - i) % g.s.n ≤ g.s.f
def followers (i : ℕ) : List ℕ := (List.range g.s.f).map fun j => (i + j) % g.s.n + 1
/-- The points that fix the polynomials of dealer i: zero or the slots, and its followers. -/
def lowBase (i : ℕ) : Vals := 0 :: points (g.followers i)
def highBase (i : ℕ) : Vals := slotPoints g.s ++ points (g.followers i)
def rootsAt : ℕ := 128 + 64 * g.s.n
def scoresAt : ℕ := g.rootsAt + 48 * g.s.n
def scores : ℕ := 16 * (g.s.f + 1) + 10 * (g.s.degree + 1)
def headerLen : ℕ := g.scoresAt + packedLen g.scores
/-- The bytes by which the request of round 3 shows one party: its digests, its key for the dealer and its signature. -/
def shownJoinLen : ℕ := 64 * g.s.n + 1568 + 3309
end Group

/-- The views of a session, the spare lots of a dealer and the number of the attempt. -/
structure Shape where (note : Bytes) (first views span spareNonces spareKeys attempt : ℕ)
namespace Shape
variable (sh : Shape) (g : Group)
def terms (keys : Bytes) : Terms := ⟨sh.note, sh.first, sh.views, sh.span, keys⟩
def bytes : Bytes := (sh.terms []).bytes ++ be 2 sh.spareNonces ++ be 2 sh.spareKeys ++ le 1 sh.attempt
def Fits : Prop := (∃ k, keyCount g.s sh.first sh.views sh.span = .ok k) ∧ sh.note ≠ [] ∧ sh.note.length ≤ 255 ∧
  sh.spareNonces < 1024 ∧ sh.spareKeys < 1024
def keys : ℕ := (sh.views + sh.span - 1) / sh.span
def keyLots : ℕ := sh.keys * (1 + sh.spareKeys)
def kept : ℕ := (sh.views * (g.s.f + 1) + g.s.n - 1) / g.s.n
def lots : ℕ := sh.keyLots + sh.kept g + sh.spareNonces
def spares : ℕ := sh.keys * sh.spareKeys + sh.spareNonces
/-- The values that round 6 opens for a dealer: the seeds of its spares, then the openings of its spare key lots. -/
def opened : ℕ := 17 * (sh.spares + sh.keys * sh.spareKeys)
/-- The nonces that p passing dealers give. -/
def nonces (p : ℕ) : ℕ := min sh.views (p * sh.kept g / (g.s.f + 1))
/-- The places of the openings, the master and the rows of the locks in the low row, and the lengths of both rows. -/
def openingsAt : ℕ := 17 * sh.lots g
def masterAt : ℕ := sh.openingsAt g + 17 * sh.keyLots
def locksAt : ℕ := sh.masterAt g + 17
def low : ℕ := sh.locksAt g + 36 * sh.views + 16
def high : ℕ := g.s.width * sh.lots g + 10
/-- The places of the body and of the listed opening of lot a in the back of a dealing. -/
def bodyAt (a : ℕ) : ℕ := if a < sh.keyLots then 4416 * a else 4416 * sh.keyLots + 192 * g.s.bits * (a - sh.keyLots)
def listedAt (a : ℕ) : ℕ := sh.bodyAt g (sh.lots g) + 48 * (a - sh.keyLots)
def frontLen : ℕ := g.headerLen + 7219 + 64 * sh.keyLots
def parcelLen (i l : ℕ) : ℕ := if g.Streams i l then 1568 else 1568 + packedLen (sh.low g + sh.high g)
def showingLen : ℕ := 48 * sh.lots g + (32 + g.s.shareLen) * sh.spares
/-- The uniform values that a dealer draws: seeds, master, rows at zero and masks. -/
def fresh : ℕ := 17 * (sh.lots g + 1) + 36 * sh.views + 16 + 10 * g.s.slots
end Shape

/-! ## Sums over rows -/

/-- n packed values below q. -/
def readVals (x : Bytes) (n : ℕ) : Except Abort Vals := (unpack x n).mapError fun _ => .Malformed
/-- The weights that one repeat of a test reads on len values in chunks of this width. -/
def weightCount (len width : ℕ) : ℕ := width + (len + width - 1) / width
/-- The sum of α(a) β(k) times value k of chunk a. The weights are the β, then the α. -/
def score (v : Vals) (width : ℕ) (w : Vals) : Fq :=
  ∑ a ∈ Finset.range ((v.length + width - 1) / width), w[width + a]! * inner (cut v (width * a) width) w
/-- The scores of a row that ends in one mask for each repeat. -/
def maskedScores (row : Vals) (width repeats : ℕ) (w : Vals) : Vals :=
  let len := row.length - repeats
  (List.range repeats).map fun r => row[len + r]! + score (row.take len) width (w.drop (weightCount len width * r))
/-- For each power of X, the weights that carry values at the points P to its coefficient. -/
def toCoefficients (P : Vals) : List Vals := (List.range P.length).map fun e => (List.range P.length).map fun j =>
  (Lagrange.basis (Finset.range P.length) (P[·]!) j).coeff e
/-- For each power, the coefficients of the polynomials through the rows at the points P, on the n places from place a. -/
def coefficients (rows : List Vals) (P : Vals) (a n : ℕ) : List Vals := (toCoefficients P).map fun w => blend rows w a n
/-- The rows of the listed parties. -/
def rowsAt (rows : List Vals) (S : List ℕ) : List Vals := S.map (rows[· - 1]!)
/-- The g ring elements from place a on. -/
def vecAt (v : Vals) (a g : ℕ) : Vec g Fq := fun k => v[a + k.val]!
/-- The 17 values of each listed lot. -/
def seedsOf (low : Vals) (lots : List ℕ) : Vals := lots.flatMap fun a => cut low (17 * a) 17

/-! ## Hashes -/

def lotName (i a : ℕ) : Bytes := le 1 i ++ be 2 a
def onceSeed (seed lasting d : Bytes) (i : ℕ) : Bytes := bytesG O "freshet/once" (seed ++ lasting ++ d ++ le 1 i) 32
def keyDig (k : Bytes) : Bytes := bytesG O "freshet/ek" k 64
def sessionId (group lives : Bytes) (sh : Shape) : Bytes := bytesG O "freshet/session" (group ++ lives ++ sh.bytes) 64
/-- The body that a party signs at Join: the digests of its keys, for this session. -/
def joinBody (sid : Bytes) (l : ℕ) (keys : Bytes) : Bytes := [15] ++ bytesG O "freshet/join" (sid ++ le 1 l ++ keys) 64
/-- Digest and pad of a key lot, and the pad of a nonce lot. -/
def commit (sid : Bytes) (i a : ℕ) (op : Bytes) : Bytes × Vec 6 Fq :=
  let y := O.gq (label "freshet/commit") (sid ++ lotName i a ++ op); (List.ofFn y.1, y.2)
def cover (sid : Bytes) (i a : ℕ) (op : Bytes) (b : ℕ) : Pad b := padOf b (O.g (label "freshet/cover") (sid ++ lotName i a ++ op))
/-- The opening of a nonce lot plus the bytes that the master gives for it, bit by bit. -/
def listed (sid : Bytes) (i a : ℕ) (master op : Bytes) : Bytes :=
  List.zipWith (· ^^^ ·) (bytesG O "freshet/listed" (sid ++ lotName i a ++ master) 48) op
def pair (sid : Bytes) (i l : ℕ) : Bytes := sid ++ le 1 i ++ le 1 l
def stream (sid : Bytes) (i l : ℕ) (secret : Bytes) (n : ℕ) : Vals := valsG O "freshet/stream" (pair sid i l ++ secret) 0 n
/-- The keys from dealer i to receiver l, each behind their names: for echoes and columns, and for the salts of leaves. -/
def link (sid : Bytes) (i l : ℕ) (secret : Bytes) : Bytes := pair sid i l ++ bytesG O "freshet/link" (pair sid i l ++ secret) 32
def sieve (sid : Bytes) (i l : ℕ) (secret : Bytes) : Bytes := pair sid i l ++ bytesG O "freshet/sieve" (pair sid i l ++ secret) 32
def echoTag (k d : Bytes) : Bytes := bytesG O "freshet/echo" (k ++ d) 32
def stamp (k covered : Bytes) : Bytes := bytesG O "freshet/stamp" (k ++ covered) 32
def columnPad (k : Bytes) (n : ℕ) : Vals := valsG O "freshet/column" k 0 n
def leaf (names salted : Bytes) : Bytes := bytesG O "freshet/leaf" (names ++ salted) 48
def root (leaves : Bytes) : Bytes := bytesG O "freshet/root" leaves 48
def digestsDig (x : Bytes) : Bytes := bytesG O "freshet/digests" x 64
def backDig (x : Bytes) : Bytes := bytesG O "freshet/back" x 64
def parcelDig (key pc : Bytes) : Bytes := bytesG O "freshet/parcel" (key ++ pc) 64
def headerDig (sid : Bytes) (i : ℕ) (header : Bytes) : Bytes := bytesG O "freshet/header" (sid ++ le 1 i ++ header) 64
def dealDig (sid req headers : Bytes) : Bytes := bytesG O "freshet/deal" (sid ++ req ++ headers) 64
def planDig (deal req : Bytes) : Bytes := bytesG O "freshet/plan" (deal ++ req) 64
/-- The rotation of the lot at place j of nonce v. -/
def spin (plan : Bytes) (v j : ℕ) : ZMod 512 :=
  let y := O.g (label "freshet/spins") (plan ++ be 4 v); ((y (2 * j)).val + 256 * (y (2 * j + 1)).val : ℕ)
def coins (seed : Bytes) (n : ℕ) : Vals := valsG O "freshet/coins" seed 0 n

/-! ## Lots -/
variable (g : Group) (sh : Shape)

/-- The short vector and both forms of an opening that a seed gives under two rows of weights. -/
structure Draw where (x : Pair) (op : Bytes) (vals : Vals)
def draw (sid : Bytes) (i a : ℕ) (seed : Bytes) (w₁ w₂ : Fin 6 → ℤ) : Draw :=
  let x := sid ++ lotName i a ++ seed
  let n₁ := 4096 * used w₁ * 5; let n := n₁ + 4096 * used w₂ * 6
  let y := bytesG O "freshet/draw" x (n + 48)
  ⟨(drawnVec 5 w₁ y 0, drawnVec 6 w₂ y n₁), y.drop n, valsG O "freshet/draw" x (n + 48) 17⟩
/-- A lot: its draw, its body, and the digest of a key lot or zeros. -/
structure Lot extends Draw where (body digest : Bytes)
/-- Lot a of dealer i from its seed. -/
def form (sid : Bytes) (i a : ℕ) (seed : Bytes) : Lot :=
  if a < sh.keyLots then
    let d := draw O sid i a seed ![1, 7, 0, 0, 0, 0] ![1, 3, 0, 0, 0, 0]
    let y := commit O sid i a (seedBytes d.vals)
    ⟨d, bodyBytes (y.2 + image g.a.2 d.x), y.1⟩
  else
    let d := draw O sid i a seed ![1, 7, 49, 346, 519, 0] ![1, 7, 49, g.s.last, 0, 0]
    ⟨d, padBytes (cover O sid i a d.op g.s.bits + ShortLived.enc g.s.bits (image g.a.2 d.x)), zeros 64⟩
/-- What slot u holds of a lot: in group m, ring element m ν + u of the first part, or zero past the fifth. -/
def Lot.atSlot (t : Lot) (s : Setting) (u : ℕ) : Vals :=
  (List.range s.width).map fun k => (List.ofFn (modq t.x.1))[256 * (k / 256 * s.slots + u) + k % 256]!

/-- The kept lot for each key, the spare lots and the kept nonce lots of a dealer. -/
structure Sorted where (keys spare kept : List ℕ)
instance : Inhabited Sorted := ⟨⟨[], [], []⟩⟩
def sort (deal : Bytes) (i : ℕ) : Sorted :=
  let all := sh.kept g + sh.spareNonces; let each := 1 + sh.spareKeys
  let d := valsG O "freshet/spares" (deal ++ le 1 i) 0 (sh.keys + all)
  let order := (shuffled (List.range all) (fun j => d[sh.keys + j]!.val) all).map (sh.keyLots + ·)
  let Keeps (a : ℕ) := a % each = d[a / each]!.val % each
  ⟨(List.range sh.keyLots).filter Keeps, (List.range sh.keyLots).filter (¬ Keeps ·) ++ order.take sh.spareNonces,
    order.drop sh.spareNonces⟩
def sortAll (deal : Bytes) (S : List ℕ) : List Sorted := g.s.parties.map fun i => if i ∈ S then sort O g sh deal i else default
/-- The dealer and lot at place j of nonce v, among the passing dealers P. -/
def place (sorted : List Sorted) (P : List ℕ) (v j : ℕ) : ℕ × ℕ :=
  let x := v * (g.s.f + 1) + j; let i := P[x % P.length]!; (i, sorted[i - 1]!.kept[x / P.length]!)

/-! ## Dealings -/

/-- A dealer's rows at both bases, the digests of its key lots, and its bodies and listed openings. -/
structure Dealing where (low high : List Vals) (digests back : Bytes)
/-- The weights of the tests of both degrees, from the header without its scores. -/
def testWeights (sid : Bytes) (i : ℕ) (front : Bytes) : Vals × Vals :=
  let low := 16 * weightCount (sh.low g - 16) 128; let high := 10 * weightCount (sh.high g - 10) g.s.width
  let w := valsG O "freshet/weights" (sid ++ le 1 i ++ front) 0 (low + high)
  (w.take low, w.drop low)
namespace Dealing
/-- All lots, and the rows at zero and at the slots. -/
def new (sid : Bytes) (i : ℕ) (fresh : Vals) : Dealing :=
  let lot a := form O g sh sid i a (seedBytes (cut fresh (17 * a) 17))
  let o := sh.openingsAt g; let tail := sh.low g - sh.masterAt g
  ⟨[fresh.take o ++ (List.range sh.keyLots).flatMap (fun a => (lot a).vals) ++ cut fresh o tail],
    (List.range g.s.slots).map fun u =>
      (List.range (sh.lots g)).flatMap (fun a => (lot a).atSlot g.s u) ++ cut fresh (o + tail + 10 * u) 10,
    (List.range sh.keyLots).flatMap fun a => (lot a).digest,
    (List.range (sh.lots g)).flatMap (fun a => (lot a).body) ++ (List.range' sh.keyLots (sh.lots g - sh.keyLots)).flatMap fun a =>
      listed O sid i a (seedBytes (cut fresh o 17)) (lot a).op⟩
variable (d : Dealing)
/-- Appends the rows of a party that reads a stream. -/
def addStream (v : Vals) : Dealing :=
  { d with low := d.low ++ [v.take d.low[0]!.length], high := d.high ++ [v.drop d.low[0]!.length] }
/-- The points of party l in the dealing of i. -/
def lowAt (i l : ℕ) : Vals := blend d.low (lagrange (g.lowBase i) l) 0 d.low[0]!.length
def highAt (i l : ℕ) : Vals := blend d.high (lagrange (g.highBase i) l) 0 d.high[0]!.length
/-- The header: its front, then the scores at both bases. -/
def close (sid : Bytes) (i : ℕ) (front : Bytes) : Bytes :=
  let w := testWeights O g sh sid i front
  front ++ pack (d.low.flatMap (maskedScores · 128 16 w.1) ++ d.high.flatMap (maskedScores · g.s.width 10 w.2))
end Dealing
/-- The salt and the packed points of lot a, which its leaf hashes, and the leaves of all lots. -/
def salted (k : Bytes) (high : Vals) (a : ℕ) : Bytes :=
  bytesG O "freshet/grain" (k ++ be 2 a) 32 ++ pack (cut high (g.s.width * a) g.s.width)
def leaves (k : Bytes) (high : Vals) : Bytes := (List.range (sh.lots g)).flatMap fun a => leaf O (k.take 66) (salted O g k high a)
/-- The one-time key with the digest once signed the header, and the digests of the key lots match it. -/
def Sealed (sid : Bytes) (i : ℕ) (once front : Bytes) : Prop :=
  let a := g.headerLen
  front.take 64 = digestsDig O (front.drop (a + 7219)) ∧ once = keyDig O (cut front a 2592) ∧
    O.verify 87 (cut front a 2592) (Nilas.formatted (label "freshet/deal") (headerDig O sid i (front.take a)))
      (cut front (a + 2592) 4627) = true
/-- The header names this parcel for l, with the digest of the key of l for this dealer. -/
def Named (header : Bytes) (l : ℕ) (key pc : Bytes) : Prop := cut header (128 + 64 * (l - 1)) 64 = parcelDig O key pc
/-- The values at l of the polynomials through rows of n scores at the base. -/
def claimed (v base : Vals) (n l : ℕ) : Vals := blend ((List.range base.length).map fun j => cut v (n * j) n) (lagrange base l) 0 n
/-- What a receiver keeps of a dealing: its points, the link and the key for salts. -/
structure Received where (low high : Vals) (link sieve : Bytes)
/-- The points of l in the dealing of i, if both degree tests and the root pass. -/
def receive (sid : Bytes) (i l : ℕ) (header pc seed : Bytes) : Except Abort Received := do
  let v ← readVals (header.drop g.scoresAt) g.scores
  let c := 16 * (g.s.f + 1)
  let secret := O.decaps seed (pc.take 1568)
  let y := stream O sid i l secret (sh.low g + sh.high g)
  let all ← if g.Streams i l then pure y else addVals y <$> readVals (pc.drop 1568) (sh.low g + sh.high g)
  let low := all.take (sh.low g); let high := all.drop (sh.low g)
  let w := testWeights O g sh sid i (header.take g.scoresAt)
  if maskedScores low 128 16 w.1 ++ maskedScores high g.s.width 10 w.2 =
      claimed (v.take c) (g.lowBase i) 16 l ++ claimed (v.drop c) (g.highBase i) 10 l ∧
    root O (leaves O g sh (sieve O sid i l secret) high) = cut header (g.rootsAt + 48 * (l - 1)) 48
  then pure ⟨low, high, link O sid i l secret, sieve O sid i l secret⟩ else .error .Dealers

/-! ## The test on spare lots -/

/-- Two sums over the values of the spares of dealer i, which stand one after the other. -/
def spotSums (deal : Bytes) (i : ℕ) (v : Vals) : Vals :=
  let w := valsG O "freshet/spot" (deal ++ le 1 i) 0 (2 * weightCount (g.s.width * sh.spares) g.s.width)
  (List.range 2).map fun r => score v g.s.width (w.drop (weightCount v.length g.s.width * r))
/-- The points of the listed lots. -/
def gather (high : Vals) (lots : List ℕ) : Vals := lots.flatMap fun a => cut high (g.s.width * a) g.s.width
/-- The value y at place k of the senders x lies on the nearest polynomial of degree e with the values z at the slots. -/
def Meets (x : List ℕ) (y z : Vals) (k : ℕ) : Prop :=
  let rest := (List.range x.length).map fun j => (y[j]! - inner z (lagrange (slotPoints g.s) (points x)[j]!)) *
    (∏ u ∈ Finset.range g.s.slots, ((points x)[j]! - slot u))⁻¹
  ∃ p ∈ nearest x rest (g.s.f - 1), p.eval (points x)[k]! = rest[k]!
/-- The points that a showing holds, if its leaves give the root and each spare gives its leaf. -/
def shown (names rt : Bytes) (spare : List ℕ) (showing : Bytes) : Option Vals :=
  let head := 48 * sh.lots g; let each := 32 + g.s.shareLen
  let part j := cut showing (head + each * j) each
  let read j := (readVals ((part j).drop 32) g.s.width).toOption
  if root O (showing.take head) = rt ∧
    ∀ j < spare.length, leaf O names (part j) = cut showing (48 * spare[j]!) 48 ∧ (read j).isSome
  then some ((List.range spare.length).flatMap fun j => (read j).getD []) else none

end Refine.Freshet.Prepare
