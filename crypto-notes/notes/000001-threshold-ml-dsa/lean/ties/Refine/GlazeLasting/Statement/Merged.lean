import Refine.GlazeLasting.Statement.Argument
/-! # The merged block (section 8 of specs/glaze-lasting.md)

Laws, masks and witnesses stand on the numbers of entries, and a layout moves them to places. Ranges, roots, the test of shortness and the readers are
those of Refine.GlazeJoined.Statement.Relation. The inside of the commitment (points, order of leaves, layers, masked values, order of nodes) follows the
code, and LOW, HIGH, SIZES and the tables of the samplers are the constants of the code, which Refine.Glaze and Refine.GlazeJoined pin. An outer none
stands for a draw by rejection that does not end. In positions, in witness and in an inner option, none is a refusal. -/
noncomputable section
namespace Refine.GlazeLasting.Merged
open Finset Classical Rust
open Common (Bytes)
open Fips204 (R integerToBits bytesToBits bitsToBytes)
open Fips204.Keccak (encodeString)
open Mldsa (read intProduct)
open Glaze (F Four Hash Flow strings stream two eight roundedUp sq)
open Glaze.Argument (Reads many elements tagged taggedF taggedN challenges sample eval)
open GlazeJoined (Law entry times const ranged split zeta residues adjoined hat low high keyBits Numbers Sent Fail placed withMask matrixRow maskEntry
  Keeps narrow coins short Soft softs readF readB readN Ended bitsF)
open Argue

/-! ## Entries and places -/

/-- The place of entry e in rows of W, and the entry at place p. -/
def place (W e : ℕ) : ℕ := if 131 ≤ e ∧ e < 262 then e + (6 * W - 131) else if 262 ≤ e ∧ e < 262 + (6 * W - 131) then e - 131 else e
def entryAt (W p : ℕ) : ℕ := if 131 ≤ p ∧ p < 6 * W then p + 131 else if 6 * W ≤ p ∧ p < 6 * W + 131 then p - (6 * W - 131) else p
/-- A law on entries as a law on places, and values by entry as values by place. -/
def moved (W : ℕ) (g : Law) : Law := (g.1 ∘ entryAt W, fun x => g.2.1 (entryAt W x.1, entryAt W x.2), g.2.2)
def byPlace (W : ℕ) (v : List F) : List F := (List.range v.length).map fun p => v.getD (entryAt W p) 0
/-- The pairs of rows whose places multiply. -/
def pairs (rows : ℕ) : List (ℕ × ℕ) := (List.range 6).map (fun r => (r, r)) ++ (List.range 6).map (fun r => (r, r + 6)) ++
  (List.range' 13 (rows - 13)).map fun r => (r, r)
def leafEntries : List ℕ := List.range' 338 257 ++ [262, 130] ++ List.range' 263 5
def laterEntries : List ℕ := List.range' 131 128 ++ [128, 129, 259, 260, 261]

/-! ## The statement, the laws and the transcript -/

structure Input where
  (context binding : Bytes)
  attempt : ℕ
  row : Numbers
  c : R
  /-- The rounded rotation, by rows. -/
  rotation : List ℤ
  shifts : ℕ × ℕ
  lambda : Four
  score : F
  link : Four
def Input.Formed (s : Input) : Prop := s.rotation.length = 257 * 257 ∧ s.shifts.1 < 32 ∧ s.shifts.2 < 32 ∧
  0 < s.row.m0 ∧ s.row.m0 < 2 ^ 7 ∧ 0 ≤ s.row.m1 ∧ s.row.m1 < 2 ^ 11 ∧ 0 < s.row.b ∧ s.row.b ≤ 45200 ∧ |s.row.C| < 2 ^ 40 ∧
  0 < s.row.slack ∧ s.row.slack < 2 ^ 32 ∧ 0 < s.row.N1 ∧ s.row.N1 ≤ 1120700 ∧ ∀ x ∈ s.c, |x| ≤ 1
/-- What the witness adds to the committed values, by place. -/
def offsets (W : ℕ) (m : Sent) : ℕ → F :=
  placed (leafEntries.zip m.leaf ++ (List.range' 268 m.masked.length).zip m.masked ++ laterEntries.zip m.later) ∘ entryAt W
/-- Coefficient t of kappa, from its bits. -/
def coefficient (t : ℕ) : Law := if t = 0 then ranged entry 810 16 59048 - const 29524 else ranged entry (816 + 10 * t) 10 728 - const 364
/-- The 1,844 laws on entries, in the order of their coefficients, for the matrix G of the test. -/
def laws (s : Input) (G : List ℤ) (m : Sent) : List Law :=
  let bit (i : ℕ) : Law := let d : F := m.flips[i]!; const d + (1 - 2 * d) • entry (595 + i)
  let shell (i : ℕ) := bit (17 + i); let all (first n : ℕ) := ranged bit first n (2 ^ n - 1)
  let back (i δ : ℕ) : F := ((i + 32 - δ) % 32 : ℕ)
  let ends (e : List ℕ) : Law := ∑ i ∈ range 63, (e[i]! : F) • shell i
  let on (M : List ℤ) (t : ℕ) : Law := ∑ i ∈ range 257, (M[257 * t + i]! : F) • entry (338 + i)
  let c := eval (residues s.c.toList); let f (x : F) : Law := ∑ t ∈ range 256, x ^ t • on s.rotation t
  (List.range 215).map (fun i => times (595 + i) (595 + i) - entry (595 + i)) ++
  [∑ i ∈ range 257, times (338 + i) (338 + i) + all 0 17 - const (4101 ^ 2),
   ∑ i ∈ range 63, shell i - const 1,
   entry 261 - ∑ u ∈ range 32, shell (31 + u),
   ∑ i ∈ range 31, back i s.shifts.1 • shell i + back 31 s.shifts.1 • entry 261 - entry 262,
   ∑ u ∈ range 32, back u s.shifts.2 • shell (31 + u) - times 130 261,
   entry 129 - ends low - all 80 13,
   ends high - entry 129 - all 93 13,
   ∑ j ∈ range 128, (c (zeta j) * c (zeta j)⁻¹ / 128) • times j j + times 128 128 + all 106 17 - const (s.row.b ^ 2),
   (2 : F) • entry 128 - all 106 17 - all 123 17] ++
  (List.range 128).map (fun j => entry (131 + j) - (256 : F)⁻¹ • (c (zeta j) • f (zeta j)⁻¹ + c (zeta j)⁻¹ • f (zeta j))) ++
  [entry 259 - on s.rotation 256,
   ∑ j ∈ range 128, times j (131 + j) + times 128 259 - (2 ^ 20 : F) • entry 260 - all 162 20 + const (2 ^ 19),
   entry 260 - ranged bit 140 22 (2 * s.row.N1).toNat + const s.row.N1,
   const (s.score - s.row.C) - entry 263 + (s.row.m0 : F) • times 129 260 + (s.row.m1 : F) • times 129 129 -
     ranged bit 182 33 (2 * s.row.slack).toNat + const s.row.slack] ++
  List.ofFn (fun j : Fin 4 => entry (264 + j) + s.lambda j • entry 263 - const (s.link j)) ++
  (List.range 70).map (fun j => entry (268 + j) + on G j - const (m.z[j]! : ℤ)) ++
  (List.range 128).map (fun j => entry j - (coefficient 0 + ∑ t ∈ Ico 1 128, (zeta j ^ t - zeta j ^ (256 - t)) • coefficient t)) ++
  (List.range 1286).map fun i => times (810 + i) (810 + i) - entry (810 + i)

variable (H : Hash) {W L : ℕ} (S : Sizes W L)
def label : String := "glaze-lasting/proof"
/-- The transcript up to the test, and with all that is sent before the combinations. -/
def opening (s : Input) (m : Sent) : Bytes :=
  tagged "context" s.context ++ tagged "block" (blockDigest H S s.context m.root m.test) ++ tagged "binding" s.binding ++
  taggedN "attempt" s.attempt ++ taggedF "row" (residues [s.row.m0, s.row.m1, s.row.b, s.row.C, s.row.slack, s.row.N1]) ++
  tagged "challenge" (s.c.toList.flatMap fun x => le 1 (x % 2 ^ 8).toNat) ++
  tagged "rotation" (s.rotation.flatMap fun x => le 2 (x % 2 ^ 16).toNat) ++ tagged "shifts" (le 1 s.shifts.1 ++ le 1 s.shifts.2) ++
  taggedF "lambda" (List.ofFn s.lambda) ++ taggedF "score" [s.score] ++ taggedF "link" (List.ofFn s.link) ++ taggedF "leaf" m.leaf ++ tagged "salt" m.salt
def closing (s : Input) (m : Sent) : Bytes := withMask (opening H S s m) m.masked ++ taggedF "z" (residues m.z) ++
  taggedF "later" m.later ++ tagged "bits" (m.flips.flatMap (le 1))
/-- The five combined laws, on places. -/
def combined (s : Input) (G : List ℤ) (m : Sent) : Option (List Law) := combinations H S ((laws s G m).map (moved W)) label (closing H S s m)
def leafDigest (ctx : Bytes) (a : ℕ) (salt : Bytes) (values : List F) : Bytes :=
  short H 48 "glaze-lasting/leaf" (encodeString ctx ++ eight a ++ salt ++ elements values)
/-- The matrix G after the transcript T, by rows. -/
def testMatrix (T : Bytes) : Option (List ℤ) := (many 70 (matrixRow (challenges H label T "matrix")) 0).map (·.1.flatten)
/-- At most n trials from place i of the stream. A kept one gives G, the masked y and z. -/
def trials (T : Bytes) (mask : List F) (a : List ℤ) (f : Flow) : ℕ → ℕ → Option (Option (List ℤ × List F × List ℤ))
  | 0, _ => some none
  | n + 1, i => do
    let (y, i) ← many 70 (maskEntry f) i
    let masked := (List.range 70).map fun j => ((y[j]! : ℤ) : F) - mask.getD (268 + j) 0
    let G ← testMatrix H (withMask T masked)
    let z := (List.range 70).map fun j => y[j]! + ∑ t ∈ range 257, G[257 * j + t]! * a[t]!
    if Keeps narrow y z f i then pure (some (G, masked, z)) else trials T mask a f n (i + 32)

/-! ## The verifiers -/

def readEntries (B root : Bytes) (test : List F) : Soft Sent := do
  let leaf ← readF B 264
  let salt ← readB B 32
  let masked ← readF B 70
  let z ← softs 70 ((fun x : ℕ => (x : ℤ) - 2 ^ 25) <$> readN B 26)
  let later ← readF B 133
  pure ⟨root, test, leaf, salt, masked, z, later, ← softs 215 (readN B 1)⟩
/-- The digests of block and leaf. -/
def opened (s : Input) (m : Sent) : Bytes × Bytes := (blockDigest H S s.context m.root m.test, leafDigest H s.context s.attempt m.salt m.leaf)
/-- The digests that the plain proof B opens to, or none. -/
def verify (s : Input) (B : Bytes) : Option (Option (Bytes × Bytes)) :=
  if ¬ s.Formed ∨ 23547 + 200 * 48 < B.length then some none else
  let (m, i) := (do readEntries B (← readB B 48) (← readF B 952) : Soft Sent) (some 0)
  if narrow.bound < sq m.z then some none else do
  let G ← testMatrix H (withMask (opening H plain s m) m.masked)
  let γ ← combined H plain s G m
  let r ← check H plain s.context (pairs 84) m.root m.test (offsets 25 m) γ label (closing H plain s m) B i
  pure (if ∃ x ∈ r, Ended B x.2 then some (opened H plain s m) else none)
/-- The string m that fixes a first part. -/
def firstString (s : Input) (block first : Bytes) : Bytes := short H 48 "glaze-lasting/first" (encodeString s.context ++ block ++ s.binding ++ first)
/-- The digests that the two parts in B open to, and the string of the first part, on a root, coefficients and positions from the caller's memory. -/
def verifyTossed (s : Input) (root : Bytes) (γ : List (List F)) (P : List ℕ) (B : Bytes) : Option (Option ((Bytes × Bytes) × Bytes)) :=
  if ¬ s.Formed ∨ B.length < 8772 then some none else
  let first := B.take 8772; let second := B.drop 8772
  let (test, j) := readF second 540 (some 0)
  let (m, i) := readEntries first root test (some 0)
  if narrow.bound < sq m.z then some none else do
  let G ← testMatrix H (withMask (opening H tossed s m) m.masked)
  let g ← combined H tossed s G m
  let some (e, v, masked, _, i) ← checkFront H tossed (pairs 81) (offsets 26 m) g label (closing H tossed s m) first i | pure none
  pure (if ∃ x ∈ checkBack H tossed s.context root test γ e v masked P second j, Ended first i ∧ Ended second x.2 then
    some (opened H tossed s m, firstString H s (opened H tossed s m).1 first) else none)
/-- The coefficients of the degree test of a block, and the positions of a member: the first eleven distinct words among 64, rising. -/
def coefficients (early ctx : Bytes) : Option (List (List F)) := Glaze.Argument.matrix (stream H "glaze-lasting/coefficients" [early, ctx]) 12 93
def positions (sid : Bytes) (b : ℕ) (view secrets : Bytes) (party : ℕ) : Option (List ℕ) :=
  let x := number (read (stream H "glaze-lasting/positions" [sid, le 4 b, view, secrets, two party]) 0 104)
  let first := (((List.range 64).map fun i => x / 2 ^ (13 * i) % 2 ^ 13).eraseDups).take 11
  if first.length = 11 then some ((List.range (2 ^ 13)).filter (· ∈ first)) else none

/-! ## The provers -/

/-- A block as its prover knows it, and what a leaf holds. -/
structure Block where
  (context seed : Bytes)
  kappa : List ℤ
structure Leaf where
  a : List ℤ
  j : ℕ × ℕ
  e : F
  mu : Four
def Leaf.entries (x : Leaf) : List F := residues x.a ++ [(x.j.1 : F), x.j.2, x.e] ++ List.ofFn x.mu
/-- The bits of each coefficient of kappa leave no rest. -/
def InRange (kappa : List ℤ) : Prop := ∀ p ∈ keyBits kappa, p.2 = 0
variable (b : Block)
/-- The values to which a block commits, by entry, and the place in its coins after them. -/
def masks : Option (List F × ℕ) := do
  let f := coins H b.context b.seed
  let (x, i) ← many 467 (sample f) 27
  let (spare, i) ← many (W * S.rows - 2096) (sample f) i
  pure (hat b.kappa ++ x ++ (List.range 215).map (fun i => ((number (read f 0 27)).testBit i).toNat.cast) ++
    ((keyBits b.kappa).flatMap (·.1)).map Nat.cast ++ spare, i)
/-- The secrets of the block. -/
def sealed : Option (List F × Sealed) := do
  let (v, i) ← masks H S b
  pure (v, (← sealing S (byPlace W v) (coins H b.context b.seed) i).1)
/-- The digest of a plain block and its cap, the root of a tossed block and its cap, and its digest under tossed coefficients. -/
def commitBlock : Option (Bytes × Bytes) := do
  let (_, x) ← sealed H plain b
  let c ← onCap H plain b.context x (capOf H plain b.context x)
  pure (c.digest H plain b.context, c.cap)
def rootBlock : Option (Bytes × Bytes) := (sealed H tossed b).map fun (_, x) => let cap := capOf H tossed b.context x; (rootOf H tossed cap, cap)
def digestUnder (root : Bytes) (γ : List (List F)) : Option Bytes := (sealed H tossed b).map fun (_, x) => blockDigest H tossed b.context root (x.test tossed γ)
def salt (a : ℕ) : Bytes := read (stream H "glaze-lasting/leaf-salt" [b.context, b.seed, eight a]) 0 32
def less (w mask : ℕ → F) (entries : List ℕ) : List F := entries.map fun e => w e - mask e
/-- The digests of the leaves of the attempts first, first + 1, … -/
def leaves (first : ℕ) (x : List Leaf) : Option (List Bytes) := (masks H S b).map fun v => x.zipIdx.map fun (y, k) =>
  leafDigest H b.context (first + k) (salt H b (first + k)) (less (placed (leafEntries.zip y.entries)) (v.1.getD · 0) leafEntries)
/-- The witness at the radius r: its values at the sent entries but those of y, if all ranges and the link hold. -/
def witness (s : Input) (x : Leaf) (r : ℤ) : Option (ℕ → F) :=
  let first := (x.j.1 + s.shifts.1) % 32; let shell := if first = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else first
  let kc := (intProduct (adjoined b.kappa) s.c).toList; let room := s.row.b ^ 2 - sq kc; let pad := room.sqrt
  let f := (List.range 257).map fun t => ∑ i ∈ range 257, s.rotation[257 * t + i]! * x.a[i]!
  let inner := ∑ t ∈ range 256, kc[t]! * f[t]! + pad * f[256]!; let n1 := roundedUp inner 20
  let slack := (s.score - x.e - (s.row.C - r * (s.row.m0 * n1 + s.row.m1 * r) : ℤ)).valMinAbs
  let all (n : ℕ) := split (2 ^ n - 1) n
  let parts := [all 17 (4101 ^ 2 - sq x.a), ((List.range 63).map fun i => if i = shell then 1 else 0, 0), all 13 (r - low[shell]!),
    all 13 (high[shell]! - r), all 17 (room - pad ^ 2), all 17 (2 * pad - (room - pad ^ 2)), split (2 * s.row.N1).toNat 22 (n1 + s.row.N1),
    all 20 (inner - 2 ^ 20 * n1 + 2 ^ 19), split (2 * s.row.slack).toNat 33 (slack + s.row.slack)]
  let c := eval (residues s.c.toList); let f0 := eval (residues (f.take 256))
  let phi := (List.range 128).map fun j => (c (zeta j) * f0 (zeta j)⁻¹ + c (zeta j)⁻¹ * f0 (zeta j)) / 256
  if x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧ InRange b.kappa ∧
    (∀ p ∈ parts, p.2 = 0) ∧ ∀ j : Fin 4, x.mu j + s.lambda j * x.e = s.link j
  then some <| placed <| leafEntries.zip x.entries ++ laterEntries.zip (phi ++ residues [pad, r, f[256]!, n1, if first = 31 then 1 else 0]) ++
    (List.range' 595 215).zip ((parts.flatMap (·.1)).map Nat.cast)
  else none
def entryBits (m : Sent) : List Bool := bitsF m.leaf ++ bytesToBits m.salt ++ bitsF m.masked ++
  m.z.flatMap (fun x => integerToBits (x + 2 ^ 25).toNat 26) ++ bitsF m.later ++ m.flips.map (decide <| · = 1)
/-- The steps of both provers up to the combined laws, on a kept cap, at the radius r and on fresh bytes. The block on its secrets is made by hold. -/
def begun (hold : Sealed → Option Held) (s : Input) (cap : Bytes) (x : Leaf) (r : ℤ) (fresh : Bytes) : Option (Except Fail (Held × Sent × List Law)) :=
  if ¬ s.Formed ∨ s.context ≠ b.context ∨ cap.length ≠ 2 ^ (L - 5) * 48 then some (.error .form) else
  match witness b s x r with
  | none => some (.error .witness)
  | some w => do
    let (mask, y) ← sealed H S b
    let c ← hold y
    let m : Sent := ⟨c.root, c.test, less w (mask.getD · 0) leafEntries, salt H b s.attempt, [], [], [], []⟩
    let f := stream H "glaze-lasting/trials" [b.context, eight s.attempt, b.seed, fresh]
    let some (G, masked, z) ← trials H (opening H S s m) mask x.a f 4096 0 | pure (.error .tries)
    let m := { m with masked, z, later := less w (mask.getD · 0) laterEntries
                      flips := (List.range' 595 215).map fun p => ((w p).val + (mask.getD p 0).val) % 2 }
    pure (.ok (c, m, ← combined H S s G m))
/-- The plain proof. -/
def prove (s : Input) (cap : Bytes) (x : Leaf) (r : ℤ) (fresh : Bytes) : Option (Except Fail Bytes) :=
  begun H plain b (onCap H plain b.context · cap) s cap x r fresh >>= fun
  | .error e => some (.error e)
  | .ok (c, m, g) => (finish H plain b.context (pairs 84) c (offsets 25 m) g label (closing H plain s m)).map fun rest =>
    rest.elim (.error .tries) fun y => .ok (bitsToBytes (bytesToBits m.root ++ bitsF m.test ++ entryBits m ++ y))
/-- A block whose first part is made. -/
structure Part where
  held : Held
  (context first string : Bytes)
def fix (s : Input) (cap : Bytes) (γ : List (List F)) (x : Leaf) (r : ℤ) (fresh : Bytes) : Option (Except Fail Part) :=
  begun H tossed b (fun y => some (under H tossed y cap γ)) s cap x r fresh >>= fun
  | .error e => some (.error e)
  | .ok (c, m, g) => (front H tossed (pairs 81) c (offsets 26 m) g label (closing H tossed s m)).map fun rest =>
    rest.elim (.error .tries) fun y => let first := bitsToBytes (entryBits m ++ y.1)
      .ok ⟨c, s.context, first, firstString H s (c.digest H tossed s.context) first⟩
/-- Both parts, opened at the positions P. -/
def Part.opened (x : Part) (P : List ℕ) : Bytes := x.first ++ bitsToBytes (bitsF x.held.test ++ back H tossed x.context x.held P)

end Refine.GlazeLasting.Merged
