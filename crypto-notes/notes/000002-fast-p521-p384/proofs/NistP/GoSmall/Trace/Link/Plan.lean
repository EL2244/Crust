import NistP.GoSmall.Trace.Link.Impl
import NistP.GoSmall.Check.Calls
import NistP.GoSmall.Words.VectorSpec
import NistP.GoSmall.Words.VectorSizes
/-!
# How a call acts on words (part of the statements)

A plan names the words that a call reads, in the order of the Go parameters, the cells and the data that it writes, and the relation
between the two that is proved of its text (`Tie.lean`).  Go's own operators have their plain meaning.
-/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words Classical

inductive In where
  | cells (l : List ℕ) | words (a : Arg) | word (a : Arg) | table (h off len : ℕ) | bytes (a : Arg)
  | halves (l : List Arg)       -- numbers of 16 bits, four to a word

inductive Rel where
  | mul | sqr | add | sub | setWords | words | put (step : ℕ) | scan (n : ℕ) | pick (n : ℕ) | negate
  | split (n : ℕ) | merge (n : ℕ) | entry (n len : ℕ) | weave (x y : ℕ) (order : List ℕ) | unit (u : String) (args : List ℕ) | look (len off count : ℕ) (args : List ℕ)
  | six (u : String) (ptrs nums : List ℕ) | three (groups : ℕ) | touch (e k n : ℕ)
  | setBytes (n : ℕ) | fillBytes (n : ℕ) | sum | diff | half | veil | unveil | isZero | inRange (m : ℕ) | reduce (m : ℕ) | inverse (m scale : ℕ) (units shown : Bool) | product
  | leftmost | digits (s : Shape) (m z : ℕ) | readDER (n : ℕ) | writeDER (n : ℕ)

structure Plan where
  rel : Rel
  ins : List In
  cells : List (List ℕ) := []
  width : ℕ := 0                -- words of the first result; the others have one
  junk : List ℕ := []

def Data.number : Data → ℕ
  | .num n => n | _ => 0
def Data.asBytes : Data → Bytes
  | .bytes b => b | _ => []
def Data.asTable : Data → List W
  | .table w => w | _ => []
def value (env : ℕ → Data) : Arg → Data
  | .int i => .num i.toNat | .const n | .items n => .num n
  | .dat h | .tab h .. => env h
  | _ => .num 0

def nine (n : ℕ) : List W := (List.range 9).map fun i => .ofNat 64 (n / 2 ^ (64 * i))
def byteWords (h : Bytes) : List W := h.map fun b => BitVec.ofNat 64 b.toNat
/-- n bytes, of which y are the first and the others zero, and the length of y. -/
def filledWords (n : ℕ) (y : Bytes) : List W := byteWords (y ++ NistP.zeros (n - y.length)) ++ [.ofNat 64 y.length]
def pack : List ℕ → List W
  | a :: b :: c :: d :: r => .ofNat 64 (a % 2 ^ 16 + 2 ^ 16 * (b % 2 ^ 16 + 2 ^ 16 * (c % 2 ^ 16 + 2 ^ 16 * (d % 2 ^ 16)))) :: pack r
  | _ => []

def In.read (mem : ℕ → W) (env : ℕ → Data) : In → List W
  | .cells l => l.map mem
  | .words a => nine (value env a).number
  | .word a => [.ofNat 64 (value env a).number]
  | .table h off len => ((env h).asTable.drop off).take len
  | .bytes a => byteWords (value env a).asBytes
  | .halves l => pack (l.map fun a => (value env a).number)

variable (c : Params) (F : Forms)

def Negates (x r : List W) : Prop := ∀ a (s : Bool), x = a ++ [if s then -1 else 0] → Bounded F c.p 32 a →
  Bounded F c.p 32 r ∧ (val (radix F) r : ZMod c.p) = (1 - 2 * s.toNat) * val (radix F) a

def binary (op : ZMod c.p → ZMod c.p → ZMod c.p) : List W → List W → Prop :=
  two F.words fun a b r => Bounded F c.p 7 a → Bounded F c.p 7 b → Bounded F c.p 1 r ∧ (val (radix F) r : ZMod c.p) = op (val (radix F) a) (val (radix F) b)

/-- When the call has to end. -/
def Rel.pre : Rel → List (List W) → Prop
  | .pick n, x => Digit F.words n x.flatten
  | .entry n len, x => Named F.vec.planes n (len / (2 * F.vec.planes)) x.flatten
  | .touch _ _ n, x => ∀ d ∈ (x.drop 1).flatten, d.toNat < 2 * n
  | .leftmost, x => 1 ≤ x.flatten.length ∧ x.flatten.length ≤ 128
  | .setBytes n, x => x.flatten.length = n
  | .readDER _, x => x.flatten.length < 2 ^ 63
  | .writeDER n, x => x.flatten.length = 2 * n
  | .scan n, x => x.flatten.length = (n + 3) / 4 * 4 * F.words + 1
  | _, _ => True

def Rel.flat : Rel → List W → List W → Prop
  | .mul => binary c F (· * ·)
  | .sub => binary c F (· - ·)
  | .add => if F.heaviest = 1 then binary c F (· + ·) else
      two 9 fun a b r => ∀ i j, i + j ≤ 63 → Weight i a → Weight j b → Weight (i + j) r ∧ val 58 r = val 58 a + val 58 b
  | .sqr => fun a r => Weight 7 a → Weight 1 r ∧ (val 58 r : ZMod c.p) = val 58 a ^ 2
  | .setWords => fun a r => if F.heaviest = 1 then a.length = 9 → r = a.take 6 else Below 9 (2 ^ 521) a → Tight r ∧ (val 58 r : ZMod c.p) = val 64 a
  | .words => fun a r => if F.heaviest = 1 then a.length = 6 → r = a ++ [0, 0, 0] else Weight 7 a → Below 9 c.p r ∧ (val 64 r : ZMod c.p) = val 58 a
  | .put step => fun x r => ∀ a t, x = a ++ t → t.length = step * (F.words - 1) + 1 →
      if F.heaviest = 1 then a.length = 6 → r = spread step a t
      else Weight 7 a → ∃ k, (Tight k ∧ val 58 k < c.p) ∧ (val 58 k : ZMod c.p) = val 58 a ∧ r = spread step k t
  | .scan n => Scans F.words n
  | .pick n => Picks F.words n (Negates c F)
  | .negate => Negates c F
  | .split n => Splits F.vec c.p n
  | .merge n => Merges F.vec c.p n
  | .entry n len => Enters F.vec c.p n len
  | .weave x y order => fun w r => ∃ u, Weaves F.vec x y order (w ++ u) r      -- u: what lies behind the space
  | .three groups => (Asm.threeLook groups).Holds
  | .setBytes n => fun x y => ∀ h : Bytes, h.length = n → x = byteWords h → y.length = 9 ∧ val 64 y = beNat h
  | .leftmost => fun x y => ∀ h : Bytes, h.length = x.length → x = byteWords h → y.length = 9 ∧ val 64 y = Exec.bits2int c h
  | .readDER n => fun x y => ∀ d : Bytes, x = byteWords d → y = filledWords (2 * n) (Der.raw n d)
  | .writeDER n => fun x y => ∀ d : Bytes, d.length = 2 * n → x = byteWords d → y = filledWords (2 * n + 9) (Der.signature (beNat (d.take n)) (beNat (d.drop n)))
  | .fillBytes n => fun x y => y = byteWords (beBytes n (val 64 x))
  | .sum => two 9 fun a b y => y.length = 9 ∧ val 64 y = (val 64 a + val 64 b) % 2 ^ 576
  | .diff => two 9 fun a b y => ∃ z k, y = z ++ [k] ∧ z.length = 9 ∧ k = (if val 64 a < val 64 b then 1 else 0) ∧ val 64 z + val 64 b = val 64 a + 2 ^ 576 * k.toNat
  | .half => two 9 fun a m y => y.length = 9 ∧ val 64 y = (val 64 a + if val 64 a % 2 = 1 then val 64 m else 0) % 2 ^ 576 / 2
  | .veil => fun x y => y = veilWords (val 64 x)
  | .unveil => fun x y => ∀ a < 2 ^ 540, x = veilWords a → y.length = 9 ∧ val 64 y = a
  | .isZero => fun x y => x.length = 9 → y = [if val 64 x = 0 then 1 else 0]
  | .inRange m => fun x y => x.length = 9 → y = [if 0 < val 64 x ∧ val 64 x < m then 1 else 0]
  | .reduce m => fun x y => x.length = 9 → val 64 x < 2 * m → y.length = 9 ∧ val 64 y = val 64 x % m
  | .inverse m scale _ _ => fun x y => x.length = 9 → val 64 x < m → y.length = 9 ∧ val 64 y < m ∧ (val 64 y : ZMod m) = scale * (val 64 x : ZMod m)⁻¹
  | .product => two 9 fun a b y => val 64 a < c.n → val 64 b < c.n → y.length = 9 ∧ val 64 y < c.n ∧ (val 64 y : ZMod c.n) * 2 ^ (64 * F.words) = val 64 a * val 64 b
  | .digits s m z => fun x y => y.map (·.toNat) = (List.range s.columns).map (s.mark (val 64 x) m · + 2 ^ 15 * z)
  | _ => fun _ _ => True

def Rel.holds : Rel → List (List W) → List (List W) → Prop
  | .unit u args, x, y => ∀ t, F.vec.task u (fun _ => 0) args = some t → (∃ m, x = [t.sources.map m]) →
      ∃ m m', x = [t.sources.map m] ∧ y = t.lanes.map (·.1.cells.map m') ∧ F.vec.Does c.p u args m m'
  | .look len off count args, x, y => ∀ s t ds, F.vec.scan len off count args = some s → x = t :: ds → t.length = len → ∀ i e, s.lanes[i]? = some e →
      let d := (ds.flatten.getD e.2.1 0).toNat % 2 ^ 15
      d / 2 < len / (2 * F.vec.planes) → ∀ v, F.vec.Holds c.p F.vec.stored (F.vec.entry t 1 (d / 2) e.2.2) v → F.vec.Holds c.p e.1.cls (y.getD i []) (if e.2.2 = 1 ∧ d % 2 = 1 then -v else v)
  | .six u ptrs nums, x, y => ∀ t, wordTask u ptrs nums = some t → (∃ m, x = [t.sources.map m]) →
      ∃ m m', x = [t.sources.map m] ∧ y = t.lanes.map (·.1.cells.map m') ∧ t.Made c.p m m'
  | r, x, y => Rel.flat c F r x.flatten y.flatten

/-- A result is a number, but for the table that woven writes. -/
def Rel.data : Rel → List W → Data
  | .weave .., y => .table y | _, y => .num (val 64 y)

def small : Arg → Bool
  | .dat _ => true | .const n => n < 2 ^ 576 | .int i => i < 2 ^ 63 | _ => false

def byte : Arg → Bool
  | .dat _ => true | .const b => b < 256 | _ => false

def span (a n : ℕ) : List ℕ := (List.range n).map (a + ·)

/-- The calls for which the texts are proved one by one. -/
structure Sizes where
  shapes : List Shape
  touches : List (ℕ × ℕ × ℕ)

/-- The calls of a field for vector code. -/
def vector (lanes : Bool) (k : Call) : Option Plan :=
  let V := F.vec
  let own := if k.args.take V.tag.length = V.tag then k.args.drop V.tag.length else []
  let high (l n : ℕ) := span (l + V.planes) (n - V.planes)
  if !lanes then none
  else if k.name = V.format ++ ".split" then
    match own with
    | [.cells l n, v] => if k.count = 0 ∧ small v ∧ V.planes ≤ n then some ⟨.split n, [.cells (span l n), .words v], [span l n], 0, high l n⟩ else none
    | _ => none
  else if k.name = V.format ++ ".merge" then
    match own with
    | [.cells l n] => if k.count = 1 ∧ V.planes ≤ n then some ⟨.merge n, [.cells (span l n)], [], 9, span l n⟩ else none
    | _ => none
  else if k.name = V.format ++ ".entry" then
    match halves own with
    | [.cells x n, .cells y _, .tab h 0 len, d] =>
      if k.count = 0 ∧ 0 < V.planes ∧ V.planes ≤ n ∧ len < 2 ^ 32 ∧ small d ∧ len % (2 * V.planes) = 0 then some ⟨.entry n len, [.cells (span x n), .cells (span y n), .table h 0 len, .word d], [span x n, span y n], 0, []⟩ else none
    | _ => none
  else if k.name = V.name ++ ".table done" then none
  else if k.name = V.name ++ ".woven" then do
    let (σ, r) ← V.space k.args
    let (a, n, x, y, order) ← weaving r
    if k.count = 1 ∧ V.woven ∧ n = 2 * V.planes * order.length ∧ (V.planes, x, y, order) ∈ wovenCalls ∧ (a + n ≤ σ 0 ∨ σ 0 + V.size ≤ a) ∧ V.first = 0 ∧
        (∀ i < order.length, ∀ z < 2, (V.place 1 n i z).all (· < n) ∧ (inPlanes V.planes V.stride 0 ((if z = 1 then y else x) + order.getD i 0) 0).cells.all (· < V.size)) then
      some ⟨.weave x y order, [.cells ((List.range V.size).map σ)], [], n, span a n⟩ else none
  else if k.count ≠ 0 then none
  else if k.name = "scan" ++ V.suffix then do
    let (σ, r) ← V.space k.args
    let (h, len, off, ds, nums) ← V.looked r
    let s ← V.scan len off ds.length nums
    if ds.all small then some ⟨.look len off ds.length nums, .table h 0 len :: ds.map .word, s.lanes.map (·.1.cells.map σ), 0, s.junk.map σ⟩ else none
  else do
    let (σ, r) ← V.space k.args
    let u ← V.unit k.name
    let l ← V.given u r
    let t ← V.task u (fun _ => 0) l
    some ⟨.unit u l, [.cells (t.sources.map σ)], t.lanes.map (·.1.cells.map σ), 0, t.junk.map σ⟩

def plan (lanes : Bool) (Z : Sizes) (k : Call) : Option Plan :=
  let el (a : ℕ) := span a F.words
  let e (m : String) := "element" ++ F.name ++ "." ++ m
  let own (m : ℕ) := m = c.p ∨ m = c.n
  if k.name ∈ F.vec.names then vector F lanes k else
  if k.name ∈ wordUnits then
    if k.count = 0 ∧ F.heaviest = 1 then (wordCall k.args).bind fun x => (wordTask k.name x.2.1 x.2.2).map fun t =>
      ⟨.six k.name x.2.1 x.2.2, [.cells (t.sources.map (x.1 + ·))], t.lanes.map (·.1.cells.map (x.1 + ·)), 0, t.junk.map (x.1 + ·)⟩ else none else
  match k.args with
  | [.cell z, .cell x, .cell y] =>
    if k.count ≠ 0 then none
    else if k.name = e "mul" then some ⟨.mul, [.cells (el x), .cells (el y)], [el z], 0, []⟩
    else if k.name = e "sub" then some ⟨.sub, [.cells (el x), .cells (el y)], [el z], 0, []⟩
    else if k.name = e "add" then some ⟨.add, [.cells (el x), .cells (el y)], [el z], 0, []⟩ else none
  | [.cell z, .cell x] => if k.name = e "sqr" ∧ k.count = 0 ∧ F.heaviest ≠ 1 then some ⟨.sqr, [.cells (el x)], [el z], 0, []⟩ else none
  | [.cell x] => if k.name = e "words" ∧ k.count = 1 then some ⟨.words, [.cells (el x)], [], 9, []⟩ else none
  | [.cell z, .const v] => if k.name = e "setWords" ∧ k.count = 0 ∧ v < 2 ^ 576 then some ⟨.setWords, [.words (.const v)], [el z], 0, []⟩ else none
  | [.cell z, .dat v] =>
    if k.count ≠ 0 then none
    else if k.name = e "setWords" then some ⟨.setWords, [.words (.dat v)], [el z], 0, []⟩
    else if k.name = e "negate" then some ⟨.negate, [.cells (el z), .word (.dat v)], [el z], 0, []⟩ else none
  | [.cell x, .cells t _, .int (.ofNat step)] =>
    let w := span t (step * (F.words - 1) + 1)
    if k.name = e "put" ∧ k.count = 0 ∧ (step = 1 ∨ step = 4) then some ⟨.put step, [.cells (el x), .cells w], [w], 0, []⟩ else none
  | [.cell z, .tab h off len, .dat i] =>
    if k.name = e "scan" ∧ k.count = 0 ∧ len % (4 * F.words) = 0 ∧ len / F.words ∈ [8, 16, 32, 64, 128, 256] ∧ !lanes then
      some ⟨.scan (len / F.words), [.table h off len, .word (.dat i)], [el z], 0, []⟩ else none
  | [.cell x, .cell n, .tab h 0 len, d] =>
    if k.name = e "pick" ∧ k.count = 0 ∧ len % (2 * F.words) = 0 ∧ len / (2 * F.words) ∈ [4, 32, 64, 128, 256, 512] ∧ !lanes ∧ small d then
      some ⟨.pick (len / (2 * F.words)), [.table h 0 len, .word d], [el x, el n], 0, []⟩ else none
  | [.cell z, .tab h off _, .int (.ofNat limbs), .int (.ofNat groups), .items 4, a, b, u, v] =>
    let w := (List.range 4).map fun j => span (z + limbs * j) 3
    if k.name = "scanThree" ∧ k.count = 0 ∧ groups ∈ [1, 2, 4, 8, 16, 32, 64] ∧ [a, b, u, v].all small ∧ !lanes then
      some ⟨.three groups, .cells w.flatten :: (List.range groups).map (fun g => .table h (off + 4 * limbs * g) 12) ++ [.halves [a, b, u, v]], w, 0, []⟩ else none
  | .items n :: r =>
    if k.name = "curve.leftmost" then
      if k.count = 1 ∧ 0 < n ∧ r.length = n ∧ r.all (fun | .dat _ => true | .const b => b < 256 | _ => false) then some ⟨.leftmost, r.map .word, [], 9, []⟩ else none
    else if k.name = "words.setBytes" then
      if k.count = 1 ∧ 0 < n ∧ r.length = n ∧ r.all (fun | .dat _ => true | .const b => b < 256 | _ => false) ∧ n ∈ [33, c.bytes] then some ⟨.setBytes n, r.map .word, [], 9, []⟩ else none
    else if k.count ≠ n + 1 ∨ r.take n ≠ .replicate n (.const 0) then none      -- zeros are written over
    else match r.drop n with
      | [.dat a] => if k.name = "readDER" ∧ n = 2 * c.bytes then some ⟨.readDER c.bytes, [.bytes (.dat a)], [], 1, []⟩ else none
      | .items _ :: x => if k.name = "writeDER" ∧ n = 2 * c.bytes + 9 ∧ x.length = 2 * c.bytes ∧ x.all byte then some ⟨.writeDER c.bytes, x.map .word, [], 1, []⟩ else none
      | _ => none
  | .tab h 0 len :: .items _ :: r =>
    match r.getLast? with
    | some (.int (.ofNat e)) =>
      if k.name = "touch" ∧ k.count = 1 ∧ len < 2 ^ 32 ∧ r.all small ∧ len % e = 0 ∧ (e, r.length - 1, len / e) ∈ Z.touches then
        some ⟨.touch e (r.length - 1) (len / e), .table h 0 len :: r.dropLast.map .word, [], 1, []⟩ else none
    | _ => none
  | [.dat a] =>
    if k.count ≠ 1 then none
    else if k.name = "words.setBytes" then some ⟨.setBytes c.bytes, [.bytes (.dat a)], [], 9, []⟩
    else if k.name = "curve.leftmost" then some ⟨.leftmost, [.bytes (.dat a)], [], 9, []⟩
    else if k.name = "limbs.setWords" then some ⟨.veil, [.words (.dat a)], [], 9, []⟩
    else if k.name = "words.setLimbs" then some ⟨.unveil, [.words (.dat a)], [], 9, []⟩
    else if k.name = "words.isZero" then some ⟨.isZero, [.words (.dat a)], [], 1, []⟩ else none
  | [.dat a, .int (.ofNat n)] =>
    if k.name = "words.fillBytes" ∧ n = c.bytes ∧ k.count = n then some ⟨.fillBytes n, [.words (.dat a)], [], 1, []⟩ else none
  | [.dat a, .dat b] => if k.name = "words.add" ∧ k.count = 1 then some ⟨.sum, [.words (.dat a), .words (.dat b)], [], 9, []⟩
    else if k.name = "words.sub" ∧ k.count = 2 then some ⟨.diff, [.words (.dat a), .words (.dat b)], [], 9, []⟩ else none
  | [.dat a, .const b] => if k.name = "words.add" ∧ k.count = 1 ∧ b < 2 ^ 576 then some ⟨.sum, [.words (.dat a), .words (.const b)], [], 9, []⟩
    else if k.name = "words.sub" ∧ k.count = 2 ∧ b < 2 ^ 576 then some ⟨.diff, [.words (.dat a), .words (.const b)], [], 9, []⟩
    else if k.name = "words.halve" ∧ k.count = 1 ∧ b < 2 ^ 576 then some ⟨.half, [.words (.dat a), .words (.const b)], [], 9, []⟩ else none
  | [.const m, .dat a] =>
    if k.count ≠ 1 ∨ ¬ own m then none
    else if k.name = "modulus.inRange" then some ⟨.inRange m, [.words (.dat a)], [], 1, []⟩
    else if k.name = "modulus.reduce" then some ⟨.reduce m, [.words (.dat a)], [], 9, []⟩ else none
  | [.const m, .dat a, .int i] =>
    if (k.name = "modulus.inverseGeneric" ∨ k.name = "modulus.inverseByUnits") ∧ k.count = 1 ∧ own m ∧ (i = 0 ∨ i = 1) then
      some ⟨.inverse m (if m = c.n then 2 ^ (64 * F.words - 1) else 1) (k.name = "modulus.inverseByUnits") (i = 1), [.words (.dat a)], [], 9, []⟩ else none
  | [.const _, .dat a, b] =>
    if k.name = "modulus.mul" ∧ k.count = 1 ∧ small b then some ⟨.product, [.words (.dat a), .words b], [], 9, []⟩ else none
  | [.int (.ofNat x), .int (.ofNat y), .int (.ofNat z), .int (.ofNat n), .dat u, .int (.ofNat m), .int (.ofNat mark)] =>
    if k.name = "shape.digits" ∧ ⟨x, y, z, 0, 0⟩ ∈ Z.shapes ∧ n = x ∧ k.count = n ∧ m < z ∧ 0 < x then some ⟨.digits ⟨x, y, z, 0, 0⟩ m mark, [.words (.dat u)], [], 1, []⟩ else none
  | _ => none

variable {C : Curve} {F} {h : Pair C F} {lanes : Bool}

/-- The call ends, the words that it reads and writes are related, and nothing else changes. -/
def Behaves (Φ : Call → St (impl h lanes) → Option (St (impl h lanes))) (k : Call) (P : Plan) : Prop :=
  ∀ s, Rel.pre F P.rel (P.ins.map (·.read s.mem s.env)) → ∃ (t : St (impl h lanes)) (res : List (List W)), Φ k s = some t ∧
    Rel.holds C.toParams F P.rel (P.ins.map (·.read s.mem s.env)) (P.cells.map (List.map (β := W) t.mem) ++ res) ∧
    (∀ a, a ∉ P.junk → a ∉ P.cells.flatten → t.mem a = s.mem a) ∧
    res.length = k.count ∧ (∀ j (h : j < res.length), res[j].length = (if j = 0 then P.width else 1) ∧ t.env (k.first + j) = P.rel.data res[j]) ∧
    ∀ i, i < k.first ∨ k.count = 0 → t.env i = s.env i

/-- Go's operators and what the interpreter of go/ssa adds. -/
def plain (mem : ℕ → W) (k : Call) (v : List Data) : Option Data :=
  match k.name, k.args, v with
  | "==", _, [a, b] => some (.num (if a.number = b.number then 1 else 0))
  | "!=", _, [a, b] => some (.num (if a.number = b.number then 0 else 1))
  | "&", _, [a, b] => some (.num (a.number &&& b.number))
  | "|", _, [a, b] => some (.num (a.number ||| b.number))
  | ">>", _, [a, b] => some (.num (a.number >>> b.number))
  | "<<", _, [a, b] => some (.num (a.number <<< b.number % 2 ^ 64))
  | "+", _, [a, b] => some (.num ((a.number + b.number) % 2 ^ 64))
  | "uint64", [.dat _], [a] => some a
  | "-uint64", _, [a] => some (.num ((2 ^ 64 - a.number) % 2 ^ 64))
  | "uint8", _, [a] => some (.num (a.number % 256))
  | "len", [.dat _], [a] => some (.num a.asBytes.length)
  | "cut", .dat _ :: _, [a, i, j] => if i.number ≤ j.number ∧ j.number ≤ a.asBytes.length then some (.bytes ((a.asBytes.take j.number).drop i.number)) else none
  | "byte", .dat _ :: _, [a, i] => (a.asBytes[i.number]?).map fun b => .num b.toNat
  | "bytes", .items _ :: _, _ :: l => some (.bytes (l.map fun b => .ofNat b.number))
  | "length", _, _ => some (.num 0)
  | "^", _, [a, b] => some (.num (a.number ^^^ b.number))
  | "word", _, [a, i] => if i.number < 9 then some (.num (a.number / 2 ^ (64 * i.number) % 2 ^ 64)) else none
  | _, .cells a n :: _, _ => some (.table ((span a n).map mem))      -- "table done"
  | _, _, _ => none

/-- The calls that have a plain meaning. -/
def isPlain (F : Forms) (lanes : Bool) (k : Call) : Bool :=
  k.count == 1 &&
  match k.args with
  | [.cells _ n, _, .int (.ofNat e), _, _, .int (.ofNat secret)] =>
    k.name == (if lanes then F.vec.name else "field" ++ F.name) ++ ".table done" && secret ≤ 1 && !(lanes && F.vec.woven && secret == 1) &&
      (List.range (2 * e)).all fun j => (F.place lanes secret n (j / 2) (j % 2)).all (· < n)
  | [.dat _] => ["uint64", "-uint64", "uint8", "len"].contains k.name
  | [.dat _, i, j] => k.name == "cut" && small i && small j
  | [.tab .., .int _] => k.name == "length"
  | .items n :: l => k.name == "bytes" && n < 2 ^ 63 && l.length == n && l.all byte
  | [a, b] => ["==", "!=", "&", "|", ">>", "<<", "+", "^", "word"].contains k.name && small a && small b ||
      k.name == "byte" && match a, b with | .dat _, .int (.ofNat i) => i < 2 ^ 63 | _, _ => false
  | _ => false

def isBuiltIn (k : Call) : Bool := ["copy", "clear", "make", "pooled"].contains k.name && k.args.any (· matches .cells ..)

/-- Calls of the standard library, whose contracts are assumptions; `lent` is what other users of a pool do, each of which is shown to keep its zeros. -/
def isAssumed (k : Call) : Bool := k.name == "lent" || ["PublicKey.standardVerify", "hashReset", "hashWrite", "hashSave", "hashLoad"].contains k.name

/-- Φ does at `k` what its plan or its plain meaning says. -/
def Does (D : Ideal) (Z : Sizes) (Φ : Call → St (impl h lanes) → Option (St (impl h lanes))) (k : Call) : Prop :=
  (∀ P, plan C.toParams F lanes Z k = some P → Behaves Φ k P) ∧
  (isPlain F lanes k → ∀ s d, plain s.mem k (k.args.map (value s.env)) = some d → Φ k s = some ⟨s.mem, fun i => if i = k.first then d else s.env i⟩) ∧
  (isAssumed k → Meets (impl h lanes) D Φ k)

def covered (c : Params) (F : Forms) (lanes : Bool) (Z : Sizes) (k : Call) : Bool :=
  isBuiltIn k || isAssumed k || isPlain F lanes k || (plan c F lanes Z k).isSome

end NistP.GoSmall.Trace.Link
