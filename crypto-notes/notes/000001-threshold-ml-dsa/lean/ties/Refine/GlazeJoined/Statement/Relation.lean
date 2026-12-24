import Refine.GlazeJoined.Statement.Argument
import Refine.Glaze.Statement.Parts.Normal
import Rust.GlazeJoined.Funs
/-! # The proof of a score and the proof on the key block (section 5 of specs/glaze-joined.md)

Places are numbered row by row. The tables of shells and of sizes are read from the crates. -/
noncomputable section
namespace Refine.GlazeJoined
open Finset Classical Rust
open Common (Bytes)
open Fips204 (R integerToBits bytesToBits bitsToBytes)
open Fips204.Keccak (encodeString)
open Mldsa (read intProduct)
open Glaze (F Four Hash Flow strings stream eight firstKept draws rounded roundedUp sq)
open Glaze.Argument (Reads many elements tagged taggedF taggedN challenges sample eval)

/-- The sizes of a block and of the key block, the rows of the test of shortness, its bound, and log2 M with 100 bits after the point. -/
structure Layout where
  (block key : Sizes)
  rows : ℕ
  (bound logM : ℤ)
def narrow : Layout := ⟨⟨48, 49, 2, 5, 5, 21, 17⟩, ⟨48, 76, 3, 5, 5, 21, 17⟩, 70, 5251282789294080, 3423214029581706102431583160434⟩
def wide : Layout := ⟨⟨64, 49, 2, 6, 6, 26, 19⟩, ⟨64, 76, 3, 6, 6, 26, 19⟩, 82, 6151502696030208, 3684921608320933779660887482483⟩
namespace Layout
variable (L : Layout)
/-- The place of the first bit, and the pairs of rows whose places multiply. -/
def bits : ℕ := 533 + L.rows
def pairs : List (ℕ × ℕ) := (List.range 8).map (fun r => (r, r)) ++ (List.range 8).map (fun r => (r, r + 8)) ++
  ((List.range' 16 33).filter fun r => r ≤ 31 ∨ L.bits / 17 ≤ r).map fun r => (r, r)
/-- The longest proof of a score, and the length of a proof on a key block. -/
def mostProof : ℕ := (L.block.fixedBits + 44 * (400 + L.rows) + 256 + 26 * L.rows + 215 + 7) / 8 + L.block.mostNodes * L.block.hash
def keyProof : ℕ := (L.key.fixedBits + 7) / 8 + L.key.mostNodes * L.key.hash
end Layout

/-! ## Ranges and roots -/

/-- The weight of bit i in the range [0, R]. -/
def weight (R i : ℕ) : ℕ := (R + 2 ^ i) / 2 ^ (i + 1)
/-- The n bits of x, from the lowest up, and what is left. The value is in range if nothing is left. -/
def split (R n : ℕ) (x : ℤ) : List ℕ × ℤ := (List.range n).foldl (fun (b, x) i =>
  if 0 < weight R i ∧ weight R i ≤ x then (b ++ [1], x - weight R i) else (b ++ [0], x)) ([], x)
def ranged (bit : ℕ → Law) (first n R : ℕ) : Law := ∑ i ∈ range n, (weight R i : F) • bit (first + i)
def zeta (j : ℕ) : F := (148483674554 ^ 256) ^ (2 * j + 1)
def residues (x : List ℤ) : List F := x.map Int.cast
/-- The element with kappa_t = h_t below 128, kappa_128 = 0 and kappa_(256 - t) = -h_t, and its values at 128 roots. -/
def adjoined (h : List ℤ) : R := .ofFn fun t => if t.val < 128 then h[t.val]! else if t.val = 128 then 0 else -h[256 - t.val]!
def hat (h : List ℤ) : List F := (List.range 128).map fun j => eval (residues (adjoined h).toList) (zeta j)
def low : List ℕ := nats glaze.tables.LOW.val
def high : List ℕ := nats glaze.tables.HIGH.val

/-! ## The statement and what a proof sends first -/

/-- The numbers of a row that the relation reads. -/
structure Numbers where (m0 m1 b C slack N1 : ℤ)
structure Input where
  (context binding : Bytes)
  attempt : ℕ
  row : Numbers
  c : R
  /-- The rounded rotation, by rows. -/
  rotation : List ℤ
  shifts : ℕ × ℕ
  lambda : List Four
  upsilon : List (List F)
  tie : Four
  score : F
  link : Four
def Input.Formed (s : Input) : Prop := s.rotation.length = 257 * 257 ∧ s.shifts.1 < 32 ∧ s.shifts.2 < 32 ∧
  0 < s.row.m0 ∧ s.row.m0 < 2 ^ 7 ∧ 0 ≤ s.row.m1 ∧ s.row.m1 < 2 ^ 11 ∧ 0 < s.row.b ∧ s.row.b ≤ 45200 ∧ |s.row.C| < 2 ^ 40 ∧
  0 < s.row.slack ∧ s.row.slack < 2 ^ 32 ∧ 0 < s.row.N1 ∧ s.row.N1 ≤ 1120700 ∧ ∀ x ∈ s.c, |x| ≤ 1
structure Sent where
  root : Bytes
  (test leaf : List F)
  salt : Bytes
  masked : List F
  z : List ℤ
  later : List F
  flips : List ℕ
def leafPlaces : List ℕ := List.range' 272 257 ++ [271, 134] ++ List.range' 264 4 ++ List.range' 529 4
def laterPlaces : List ℕ := List.range' 136 128 ++ [132, 133, 268, 269, 270]
/-- The function with these values at these places, and zero elsewhere. -/
def placed (x : List (ℕ × F)) : ℕ → F := x.foldl (fun d y => Function.update d y.1 y.2) 0
def Sent.offsets (m : Sent) : ℕ → F :=
  placed (leafPlaces.zip m.leaf ++ (List.range' 533 m.masked.length).zip m.masked ++ laterPlaces.zip m.later)

variable (H : Hash) (L : Layout)
/-- The laws of a block, in the order of their coefficients, for the matrix G of the test. -/
def laws (s : Input) (G : List ℤ) (m : Sent) : List Law :=
  let bit (i : ℕ) : Law := let d : F := m.flips[i]!; const d + (1 - 2 * d) • entry (L.bits + i)
  let shell (i : ℕ) := bit (17 + i); let all (first n : ℕ) := ranged bit first n (2 ^ n - 1)
  let back (i δ : ℕ) : F := ((i + 32 - δ) % 32 : ℕ)
  let ends (e : List ℕ) : Law := ∑ i ∈ range 63, (e[i]! : F) • shell i
  let on (M : List ℤ) (t : ℕ) : Law := ∑ i ∈ range 257, (M[257 * t + i]! : F) • entry (272 + i)
  let c := eval (residues s.c.toList); let f (x : F) : Law := ∑ t ∈ range 256, x ^ t • on s.rotation t
  (List.range 215).map (fun i => times (L.bits + i) (L.bits + i) - entry (L.bits + i)) ++
  [∑ i ∈ range 257, times (272 + i) (272 + i) + all 0 17 - const (4101 ^ 2),
   ∑ i ∈ range 63, shell i - const 1,
   entry 270 - ∑ u ∈ range 32, shell (31 + u),
   ∑ i ∈ range 31, back i s.shifts.1 • shell i + back 31 s.shifts.1 • entry 270 - entry 271,
   ∑ u ∈ range 32, back u s.shifts.2 • shell (31 + u) - times 134 270,
   entry 133 - ends low - all 80 13,
   ends high - entry 133 - all 93 13,
   ∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 132 132 + all 106 17 - const (s.row.b ^ 2),
   (2 : F) • entry 132 - all 106 17 - all 123 17] ++
  (List.range 128).map (fun j => entry (136 + j) - (256 : F)⁻¹ • (c (zeta j) • f (zeta j)⁻¹ + c (zeta j)⁻¹ • f (zeta j))) ++
  [entry 268 - on s.rotation 256,
   ∑ j ∈ range 128, times j (136 + j) + times 132 268 - (2 ^ 20 : F) • entry 269 - all 162 20 + const (2 ^ 19),
   entry 269 - ranged bit 140 22 (2 * s.row.N1).toNat + const s.row.N1,
   const (s.score - s.row.C) - entry (264 + s.attempt % 4) + (s.row.m0 : F) • times 133 269 + (s.row.m1 : F) • times 133 133 -
     ranged bit 182 33 (2 * s.row.slack).toNat + const s.row.slack] ++
  List.ofFn (fun j : Fin 4 => entry (529 + j) + ∑ p ∈ range 4, s.lambda[p]! j • entry (264 + p) - const (s.link j)) ++
  List.ofFn (fun j : Fin 4 => entry (128 + j) + ∑ i ∈ range 128, (s.upsilon[j.val]!).getD i 0 • entry i - const (s.tie j)) ++
  (List.range L.rows).map fun j => entry (533 + j) + on G j - const (m.z[j]! : ℤ)

/-- The transcript up to the test, with the masked y, and with all that is sent before the combinations. -/
def opening (s : Input) (m : Sent) : Bytes :=
  tagged "context" s.context ++ tagged "block" (blockDigest H L.block s.context m.root m.test) ++ tagged "binding" s.binding ++
  taggedN "attempt" s.attempt ++ taggedF "row" (residues [s.row.m0, s.row.m1, s.row.b, s.row.C, s.row.slack, s.row.N1]) ++
  tagged "challenge" (s.c.toList.flatMap fun x => le 1 (x % 2 ^ 8).toNat) ++
  tagged "rotation" (s.rotation.flatMap fun x => le 2 (x % 2 ^ 16).toNat) ++ tagged "shifts" (le 1 s.shifts.1 ++ le 1 s.shifts.2) ++
  (List.range 4).flatMap (fun j => taggedF "lambda" (List.ofFn s.lambda[j]!) ++ taggedF "upsilon" s.upsilon[j]!) ++
  taggedF "tie" (List.ofFn s.tie) ++ taggedF "score" [s.score] ++ taggedF "link" (List.ofFn s.link) ++ taggedF "leaf" m.leaf ++
  tagged "salt" m.salt
def withMask (T : Bytes) (masked : List F) : Bytes := T ++ taggedF "masked y" masked
def closing (s : Input) (m : Sent) : Bytes := withMask (opening H L s m) m.masked ++ taggedF "z" (residues m.z) ++
  taggedF "later" m.later ++ tagged "bits" (m.flips.flatMap (le 1))
def leafDigest (ctx : Bytes) (a : ℕ) (salt : Bytes) (values : List F) : Bytes :=
  short H L.block.hash "glaze-joined/leaf" (encodeString ctx ++ eight a ++ salt ++ elements values)

/-! ## The test of shortness -/

def sizes : List ℕ := nats glaze_joined.short.SIZES.val
/-- A row of G: 257 words, and then for each word past the table further words until one is not. -/
def matrixRow (f : Flow) : Reads (List ℤ) := fun a =>
  let fits (b : Bytes) := if number b / 2 < 2147483548 then some (number b) else none
  let value (w : ℕ) : ℤ := (if w % 2 = 1 then -1 else 1) * ((sizes.take 190).countP (· ≤ w / 2) : ℕ)
  (List.range 257).foldlM (fun (x, j) i => ((fits (read f (a + 4 * i) 4)).elim (firstKept 4 fits f j) fun w => some (w, j)).map
    fun (w, j) => (x ++ [value w], j)) ([], a + 1028)
/-- The matrix G after the transcript T, by rows. -/
def testMatrix (T : Bytes) : Option (List ℤ) :=
  (many L.rows (matrixRow (challenges H "glaze-joined/proof" T "matrix")) 0).map (·.1.flatten)
def sigma : ℤ := 7873920
/-- An entry of the mask y. -/
def maskEntry (f : Flow) : Reads ℤ := fun i => do
  let (x, i) ← Glaze.Normal.standard f i
  Glaze.Normal.round (rounded (Nat.sqrt ((sigma ^ 2 - 256).toNat * 2 ^ 192) * x) 112) f i
/-- 2^-x for x in [0, 1) with 100 bits after the point, at 120 bits, by 28 terms of a series and with 2^-110 more. -/
def power (x : ℤ) : ℤ :=
  let t := rounded (x * 2 ^ 20 * 58966440806378323534486035691038621099) 126
  (List.range 28).foldl (fun a (i : ℕ) => 2 ^ 120 - rounded (rounded (t * a) 120 * (2 ^ 120 / (28 - i))) 120) (2 ^ 120) + 2 ^ 10
/-- The trial is kept, on the 32 bytes from place i on. -/
def Keeps (y z : List ℤ) (f : Flow) (i : ℕ) : Prop :=
  let e := max (rounded ((sq z - sq y) * 2 ^ 14 * 16605880064005514135954460904090) 64 + L.logM - 16) 0
  (∀ j : ℕ, j < 128 → (j : ℤ) < e / 2 ^ 100 → ¬ (number (read f i 16)).testBit j) ∧ (number (read f (i + 16) 16) / 2 ^ 8 : ℕ) < power (e % 2 ^ 100) ∧
  sq z ≤ L.bound ∧ ∀ x ∈ z, |x| ≤ 4 * sigma
/-- At most n trials from place i of the stream. A kept one gives G, the masked y and z. -/
def trials (T : Bytes) (mask : List F) (a : List ℤ) (f : Flow) : ℕ → ℕ → Option (Option (List ℤ × List F × List ℤ))
  | 0, _ => some none
  | n + 1, i => do
    let (y, i) ← many L.rows (maskEntry f) i
    let masked := (List.range L.rows).map fun j => ((y[j]! : ℤ) : F) - mask.getD (533 + j) 0
    let G ← testMatrix H L (withMask T masked)
    let z := (List.range L.rows).map fun j => y[j]! + ∑ t ∈ range 257, G[257 * j + t]! * a[t]!
    if Keeps L y z f i then pure (some (G, masked, z)) else trials T mask a f n (i + 32)

/-! ## The verifier -/

def readSent (B : Bytes) : Soft Sent := do
  let root ← readB B L.block.hash
  let test ← readF B (L.block.tests * L.block.span)
  let leaf ← readF B 267
  let salt ← readB B 32
  let masked ← readF B L.rows
  let z ← softs L.rows ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26)
  let later ← readF B 133
  pure ⟨root, test, leaf, salt, masked, z, later, ← softs 215 (readN B 1)⟩
/-- The digests of block and leaf that the proof B opens to, or none. -/
def verify (s : Input) (B : Bytes) : Option (Option (Bytes × Bytes)) :=
  if ¬ s.Formed ∨ L.mostProof < B.length then some none else
  let (m, i) := readSent L B (some 0)
  if L.bound < sq m.z then some none else do
  let G ← testMatrix H L (withMask (opening H L s m) m.masked)
  let γ ← combinations H L.block (laws L s G m) "glaze-joined/proof" (closing H L s m)
  let r ← check H L.block s.context L.pairs m.root m.test m.offsets γ "glaze-joined/proof" (closing H L s m) B i
  pure (if ∃ x ∈ r, Ended B x.2 then
    some (blockDigest H L.block s.context m.root m.test, leafDigest H L s.context s.attempt m.salt m.leaf) else none)

/-! ## The prover -/

/-- A block as its prover knows it, and what a leaf holds. -/
structure Block where
  (context seed : Bytes)
  kappa : List ℤ
  nu : Four
structure Leaf where
  a : List ℤ
  j : ℕ × ℕ
  (e mu : Four)
def Leaf.entries (x : Leaf) : List F := residues x.a ++ [(x.j.1 : F), x.j.2] ++ List.ofFn x.e ++ List.ofFn x.mu
inductive Fail | witness | tries | form
variable (b : Block)
/-- The values to which a block commits, and the place in its coins after them. -/
def masks : Option (List F × ℕ) :=
  let f := coins H b.context b.seed
  (List.range' 132 701).foldlM (fun (v, i) p =>
    if L.bits ≤ p ∧ p < L.bits + 215 then some (v ++ [((number (read f 0 27)).testBit (p - L.bits)).toNat.cast], i)
    else (sample f i).map fun (x, i) => (v ++ [x], i)) (hat b.kappa ++ List.ofFn b.nu, 27)
/-- The digest of the block and its cap. -/
def commitBlock : Option (Bytes × Bytes) := do
  let (v, i) ← masks H L b
  let c ← commit H L.block b.context v (coins H b.context b.seed) i
  pure (c.digest H L.block b.context, c.cap)
def salt (a : ℕ) : Bytes := read (stream H "glaze-joined/leaf-salt" [b.context, b.seed, eight a]) 0 32
def less (w mask : ℕ → F) (places : List ℕ) : List F := places.map fun p => w p - mask p
/-- The digests of the leaves of the attempts first, first + 1, … -/
def leaves (first : ℕ) (x : List Leaf) : Option (List Bytes) := (masks H L b).map fun v => x.zipIdx.map fun (y, k) =>
  leafDigest H L b.context (first + k) (salt H b (first + k)) (less (placed (leafPlaces.zip y.entries)) (v.1.getD · 0) leafPlaces)
/-- The witness at the radius r: its values at the places of the leaf, of the later entries and of the bits, and zero elsewhere, if all ranges, the link and the
tie hold. As the code does, it also refuses an index of 32 or more and an entry of kappa outside [-2^15, 2^15). Section 5 does not list these two tests, which
each drawn index and each key after KeyCheck pass. -/
def witness (s : Input) (x : Leaf) (r : ℤ) : Option (ℕ → F) :=
  let first := (x.j.1 + s.shifts.1) % 32; let shell := if first = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else first
  let kc := (intProduct (adjoined b.kappa) s.c).toList; let room := s.row.b ^ 2 - sq kc; let pad := room.sqrt
  let f := (List.range 257).map fun t => ∑ i ∈ range 257, s.rotation[257 * t + i]! * x.a[i]!
  let inner := ∑ t ∈ range 256, kc[t]! * f[t]! + pad * f[256]!; let n1 := roundedUp inner 20
  let slack := (s.score - x.e (Fin.ofNat 4 s.attempt) - (s.row.C - r * (s.row.m0 * n1 + s.row.m1 * r) : ℤ)).valMinAbs
  let all (n : ℕ) := split (2 ^ n - 1) n
  let parts := [all 17 (4101 ^ 2 - sq x.a), ((List.range 63).map fun i => if i = shell then 1 else 0, 0), all 13 (r - low[shell]!),
    all 13 (high[shell]! - r), all 17 (room - pad ^ 2), all 17 (2 * pad - (room - pad ^ 2)), split (2 * s.row.N1).toNat 22 (n1 + s.row.N1),
    all 20 (inner - 2 ^ 20 * n1 + 2 ^ 19), split (2 * s.row.slack).toNat 33 (slack + s.row.slack)]
  let c := eval (residues s.c.toList); let f0 := eval (residues (f.take 256))
  let phi := (List.range 128).map fun j => (c (zeta j) * f0 (zeta j)⁻¹ + c (zeta j)⁻¹ * f0 (zeta j)) / 256
  if x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧ (∀ v ∈ b.kappa, -2 ^ 15 ≤ v ∧ v < 2 ^ 15) ∧
    (∀ p ∈ parts, p.2 = 0) ∧ ∀ j : Fin 4, x.mu j + ∑ p : Fin 4, s.lambda[p.val]! j * x.e p = s.link j ∧
      b.nu j + ∑ i ∈ range 128, (s.upsilon[j.val]!).getD i 0 * (hat b.kappa).getD i 0 = s.tie j
  then some <| placed <| leafPlaces.zip x.entries ++ laterPlaces.zip (phi ++ residues [pad, r, f[256]!, n1, if first = 31 then 1 else 0]) ++
    (List.range' L.bits 215).zip ((parts.flatMap (·.1)).map Nat.cast)
  else none
def Sent.bits (m : Sent) : List Bool := bytesToBits m.root ++ bitsF m.test ++ bitsF m.leaf ++ bytesToBits m.salt ++ bitsF m.masked ++
  m.z.flatMap (fun x => integerToBits (x + 2 ^ 25).toNat 26) ++ bitsF m.later ++ m.flips.map (decide <| · = 1)
/-- The proof on a kept cap, at the radius r and on fresh bytes. -/
def prove (s : Input) (cap : Bytes) (x : Leaf) (r : ℤ) (fresh : Bytes) : Option (Except Fail Bytes) :=
  if ¬ s.Formed ∨ s.context ≠ b.context ∨ cap.length ≠ 512 * L.block.hash then some (.error .form) else
  match witness L b s x r with
  | none => some (.error .witness)
  | some w => do
    let (mask, i) ← masks H L b
    let c ← reopen H L.block b.context mask (coins H b.context b.seed) i cap
    let m : Sent := ⟨c.root, c.test, less w (mask.getD · 0) leafPlaces, salt H b s.attempt, [], [], [], []⟩
    let f := stream H "glaze-joined/trials" [b.context, eight s.attempt, b.seed, fresh]
    let some (G, masked, z) ← trials H L (opening H L s m) mask x.a f 4096 0 | pure (.error .tries)
    let m := { m with masked, z, later := less w (mask.getD · 0) laterPlaces
                      flips := (List.range' L.bits 215).map fun p => ((w p).val + (mask.getD p 0).val) % 2 }
    let γ ← combinations H L.block (laws L s G m) "glaze-joined/proof" (closing H L s m)
    let rest ← finish H L.block b.context L.pairs c m.offsets γ "glaze-joined/proof" (closing H L s m)
    pure (rest.elim (.error .tries) fun y => .ok (bitsToBytes (m.bits ++ y)))

/-! ## The key block -/

/-- The first place, the count of bits and the bound of coefficient t of kappa. -/
def reach (t : ℕ) : ℕ × ℕ × ℕ := if t = 0 then (4, 16, 29524) else (10 + 10 * t, 10, 364)
def keyBits (kappa : List ℤ) : List (List ℕ × ℤ) := (List.range 128).map fun t => let r := reach t; split (2 * r.2.2) r.2.1 (kappa[t]! + r.2.2)
def keyPairs : List (ℕ × ℕ) := (List.range 76).map fun r => (r, r)
/-- t = nu + Upsilon kappa-hat. -/
def tie (kappa : List ℤ) (nu : Four) (U : List (List F)) : Four := fun j => nu j + ∑ i ∈ range 128, (U[j.val]!).getD i 0 * (hat kappa).getD i 0
def keyLaws (U : List (List F)) (t : Four) : List Law :=
  let kappa (t : ℕ) : Law := let r := reach t; ranged entry r.1 r.2.1 (2 * r.2.2) - const r.2.2
  (List.range' 4 1286).map (fun p => times p p - entry p) ++ List.ofFn fun j : Fin 4 => entry j + ∑ i ∈ range 128, (U[j.val]!).getD i 0 •
    (kappa 0 + ∑ t ∈ Ico 1 128, (zeta i ^ t + (zeta i)⁻¹ ^ t) • kappa t) - const (t j)
def keyOpening (ctx block binding : Bytes) (U : List (List F)) (t : Four) : Bytes :=
  tagged "context" ctx ++ tagged "block" block ++ tagged "binding" binding ++ (List.range 4).flatMap (fun j => taggedF "upsilon" U[j]!) ++
  taggedF "tie" (List.ofFn t)
/-- The key block holds nu, the bits of kappa and two uniform values. -/
def keyHeld : Option Held := do
  let f := coins H b.context b.seed
  let (x, i) ← many 2 (sample f) 0
  commit H L.key b.context (List.ofFn b.nu ++ ((keyBits b.kappa).flatMap (·.1)).map Nat.cast ++ x) f i
def commitKey : Option Bytes := (keyHeld H L b).map (·.digest H L.key b.context)
/-- The proof, filled with zero bytes. The two uniform values are drawn before the test on the range of kappa. -/
def proveKey (binding : Bytes) (U : List (List F)) : Option (Except Fail Bytes) := do
  let _ ← many 2 (sample (coins H b.context b.seed)) 0
  if ∃ p ∈ keyBits b.kappa, p.2 ≠ 0 then pure (.error .witness) else
  let c ← keyHeld H L b
  let t := tie b.kappa b.nu U; let T := keyOpening b.context (c.digest H L.key b.context) binding U t
  let γ ← combinations H L.key (keyLaws U t) "glaze-joined/key-proof" T
  let rest ← finish H L.key b.context keyPairs c 0 γ "glaze-joined/key-proof" T
  pure (rest.elim (.error .tries) fun y => let x := bitsToBytes (bytesToBits c.root ++ bitsF c.test ++ y); .ok (x ++ zeros (L.keyProof - x.length)))
/-- Whether the proof B holds for this digest. -/
def verifyKey (ctx block binding : Bytes) (U : List (List F)) (t : Four) (B : Bytes) : Option Bool :=
  if B.length ≠ L.keyProof then some false else
  let ((root, test), i) := (do pure (← readB B L.key.hash, ← readF B (L.key.tests * L.key.span)) : Soft _) (some 0)
  if blockDigest H L.key ctx root test ≠ block then some false else do
  let T := keyOpening ctx block binding U t
  let γ ← combinations H L.key (keyLaws U t) "glaze-joined/key-proof" T
  let r ← check H L.key ctx keyPairs root test 0 γ "glaze-joined/key-proof" T B i
  pure (∃ x ∈ r, let (pad, i) := readB B ((L.key.mostNodes - x.1) * L.key.hash) x.2; (∀ y ∈ pad, y = 0) ∧ Ended B i)

end Refine.GlazeJoined
