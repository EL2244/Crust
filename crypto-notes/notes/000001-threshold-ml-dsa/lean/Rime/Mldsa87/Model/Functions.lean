import Rime.Mldsa87.Model.Verifier
import Rime.Mldsa87.Proof.SampDefs
import Rime.Model.Functions
/-! # Rime at ML-DSA-87: functions of key generation and signing

The functions of the specification that call no oracle, at the constants of ML-DSA-87: packed images, the sampler, the
draw of a piece, pair masks, the sums that the key check and the accept test read, the first part of Steer, and
Combine. Integers are unbounded, and division rounds down at a positive divisor. Vectors are held flat, with 1,792 and
2,048 coefficients in the two parts. Byte encodings and constant time lie outside the model. cells and admissible here
serve the stamped form, whose Steer tries no coefficient near an edge and whose filter bound depends on the row. The
masked form has its own in Rime.Mldsa87.Masked.Model.Functions. No bound on forgery in an inner game reads shiftOf or combine.
Rime.Mldsa87.Standard.Statement shows that each signature from combine verifies, and no claim bounds how often combine
returns one. -/
open Rime.Lemmas.Sampler
namespace Rime.Mldsa87
open Finset
open Common (q Fq Vec Bytes scale centred size useHint modpm part)

/-- An image as packed: 23 bits for each of 2,048 coefficients. The exclusive or of two packed strings is that of their
values. -/
abbrev Wide := Vec 8 (Fin (2 ^ 23))
def Wide.xor (a b : Wide) : Wide := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (a i).2 (b i).2⟩
def Wide.of (v : Vec 8 Fq) : Wide := fun i => .ofNat _ (v i).val
/-- The decoder of pack_q, which refuses an entry of q or more. -/
def Wide.read (x : Wide) : Option (Vec 8 Fq) := if ∀ i, (x i).val < q then some fun i => ((x i).val : ℕ) else none
/-- The 448 blocks of F that Sample reads for one vector: string i is blocks 7i to 7i + 6. -/
abbrev Strings := Fin 448 → Block
/-- Bit p of string i, low bit of each byte first. -/
def Strings.bit (X : Strings) (i p : ℕ) : Bool :=
  if h : i < 64 ∧ p < 7616 then (X ⟨7 * i + p / 8 / 136, by omega⟩ ⟨p / 8 % 136, by omega⟩).val.testBit (p % 8) else false
/-- Sample of the specification, at the variances v1 and v2 as fractions: 3,840 integers close to discrete Gaussians, with
no rejection loop. It gives none if four or more lanes of one string tie with a threshold. -/
def gaussianSample (v1 v2 : ℕ × ℕ) (X : Strings) : Option Pair :=
  let r := Samp.sampleVec (Strings.bit X) (blk v1.1 v1.2) (blk v2.1 v2.2)
  if r.2 then none else some (fun k => r.1.getD k 0, fun k => r.1.getD (1792 + k) 0)
/-- The half-bytes under 15 in blocks 4m to 4m + 3, low half of each byte first. These are the ones that CoeffFromHalfByte
accepts at η = 2. -/
def Strings.kept (X : Strings) (m : ℕ) : List ℕ :=
  ((List.range 4).flatMap fun b => List.ofFn (X (.ofNat _ (4 * m + b)))).flatMap (fun x => [x.val % 16, x.val / 16]) |>.filter (· < 15)
/-- The draw of a stock piece: polynomial m of the fifteen takes 2 - (b mod 5) for the first 256 kept half-bytes b of its
four blocks. It gives none if some polynomial keeps fewer. -/
def stockPiece (X : Strings) : Option Pair :=
  if ∀ m < 15, 256 ≤ (X.kept m).length then
    some (fun k => 2 - ((X.kept (k.val / 256)).getD (k.val % 256) 0 % 5 : ℕ),
      fun k => 2 - ((X.kept (7 + k.val / 256)).getD (k.val % 256) 0 % 5 : ℕ))
  else none
/-- The law of a piece: a discrete Gaussian with the squared widths v₁/256 and v₂/256 in its two parts, or stock, with
coefficients uniform in [-2, 2] as in a secret key of ML-DSA-87. -/
inductive PieceDist | gauss (v₁ v₂ : ℕ) | uniform deriving DecidableEq
/-- One draw of a piece from blocks of F, by the sampler or by the stock rule. -/
def PieceDist.draw : PieceDist → Strings → Option Pair
  | gauss v₁ v₂ => gaussianSample (v₁, 256) (v₂, 256) | uniform => stockPiece
/-- Mask of the specification, with 1,792 values: value p is the 10-byte integer at offset 10 (p mod 13) of block p / 13,
reduced mod q. -/
def maskOf (X : Fin 138 → Block) : Vec 7 Fq := fun p => (le (B.slice (10 * (p.val % 13)) 10 (X ⟨p / 13, by omega⟩)) : ℕ)

/-- Scale of the specification: (x, 4x'). -/
def scaled (E : Pair) : Pair := (E.1, fun i => 4 * E.2 i)
/-- gram of the key check: the sum of p p* over the polynomials p of the first part, plus twice that sum over the second
part. -/
def gram (N : Pair) (m : Fin 256) : ℤ :=
  ∑ l, times (part N.1 l) (conj (part N.1 l)) m + 2 * ∑ l, times (part N.2 l) (conj (part N.2 l)) m
/-- |W₁|² + 2|W₂|² for W = c ŝ, where N is the integer share ŝ. -/
def energy (c : Challenge) (N : Pair) : ℤ := ∑ i, scale c N.1 i ^ 2 + 2 * ∑ i, scale c N.2 i ^ 2
/-- ⟨y, W₁⟩ + 8⟨y', W₂⟩ for the nonce x = (y, y') and W = c ŝ. -/
def cross (c : Challenge) (N x : Pair) : ℤ := dot x.1 (scale c N.1) + 8 * dot x.2 (scale c N.2)
/-- The accept test of the specification. The argument D is the specification's L, and the argument L is its lnMZ. With e
= 2L(⟨y, W₁⟩ + 8⟨y', W₂⟩) + |W₁|² + 2|W₂|² + lnMZ for W = c ŝ, the test accepts if e ≤ 0, or if coin m is below P[m]
for every set bit m < 64 of e. It reads the 64 low bits of e, which is all of e whenever e < 2^64. -/
def accept (Z D L : ℕ) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : Bool :=
  let E := 2 * D * cross c N x + energy c N + L
  let T := powers Z 64 192
  decide (E ≤ 0) || decide (∀ j : Fin 64, E.toNat.testBit j → le (u j) < T.getD j 0)

/-- Sixteen bits for each of the 2,048 coefficients of an image. -/
abbrev Phase := Vec 8 (ZMod (2 ^ 16))
/-- phase of the specification: a value mod q scaled to 16 bits. -/
def phase (w : Vec 8 Fq) : Phase := fun p => (((w p).val * 2 ^ 16 + q / 2) / q : ℕ)
/-- rot of the specification: each polynomial times X^e, for 0 ≤ e < 512. -/
def turn (P : Phase) (e : ℕ) : Phase := fun p =>
  let x := P (finProdFinEquiv (p.divNat, p.modNat - .ofNat 256 e))
  if (p.modNat.val < e % 256) != (256 ≤ e) then -x else x
/-- The phases of the opened sum and of the first two columns of A. -/
structure Phases where (w a0 a1 : Vector (ZMod (2 ^ 16)) (8 * 256))
def phases (A : Mat) (W : Vec 8 Fq) : Phases :=
  ⟨.ofFn (phase W), .ofFn (phase fun p => A p.divNat 0 p.modNat), .ofFn (phase fun p => A p.divNat 1 p.modNat)⟩
/-- The phase of the opened sum plus the second column turned by κ / 512. -/
def Phases.a (P : Phases) (κ : Fin 4096) : Phase := fun p => P.w[p] + turn (P.a1[·]) (κ / 512) p
/-- The first column turned by κ mod 512. -/
def Phases.b (P : Phases) (κ : Fin 4096) : Phase := turn (P.a0[·]) (κ % 512)
/-- Lines 1 to 4 of Steer: the first of the 4,096 offsets with the least score. hidden is the row's hid. -/
def Phases.best (P : Phases) (hidden : ℕ) : Fin 4096 :=
  let r1 : ℤ := (((hidden ^ 2 + 60 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q : ℕ)
  let score := Vector.ofFn fun κ => ∑ p, let g : ℤ := (((co (P.a κ p) ^^^ 128) + co (P.b κ p)) % 256 : ℕ)
    max (r1 - |if g < 128 then g else g - 256|) 0 ^ 2
  (least (List.finRange 4096) (score[·])).getD 0
/-- What the stamped form's Steer gives: the offset and one string w₁. -/
structure Cells where (shift : Fin 4096) (w1 : Vec 8 (ZMod 16))
/-- Steer of the stamped form: the best offset and the high bits after it, with no further choice. It reads the sum W and
the first two columns of A alone. -/
def cells (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) : Cells :=
  let P := phases A W
  let κ := P.best hidden
  ⟨κ, fun p => ((P.a κ p + P.b κ p + 2048).val / 4096 : ℕ)⟩
/-- The filter with the bound filt, and the shape of an output of SampleInBall: coefficients in {-1, 0, 1}, 60 of them
nonzero, and the squares of coefficients 1 to 127 of c c* sum to at most filt. The test of the weight refuses a
challenge whose 256 bytes ran out. -/
def admissible (filt : ℕ) (c : Challenge) : Bool :=
  decide (∀ k, |c k| ≤ 1) && decide (#{k | c k ≠ 0} = 60) &&
    decide (∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times c (conj c) m ^ 2 ≤ filt)
/-- The offset u = (X^(κ mod 512), X^(κ / 512), 0, 0, 0, 0, 0) of the specification. -/
def shiftOf (κ : Fin 4096) : Vec 7 Fq := fun p =>
  let mono (e : ℕ) : Fq := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (κ % 512) else if p.divNat = 1 then mono (κ / 512) else 0
/-- Combine of the specification, for the key t: the hint from the high bits of A z - 2^13 c t₁, and a signature if the
norm of z, the check of the hint and its weight of at most 75 pass. -/
def combine (A : Mat) (t : Vec 8 Fq) (w1 : Vec 8 (ZMod 16)) (ct : Bytes) (c : Challenge) (z : Vec 7 Fq) : Option Sig :=
  let r := Vector.ofFn (A.app z - scale c fun i => ((high t i).val * 2 ^ 13 : Fq))
  let h : Vec 8 Bool := fun p => useHint false r[p] ≠ w1 p
  if size (centred z) < 524288 - 120 ∧ (∀ p, useHint (h p) r[p] = w1 p) ∧ #{p | h p} ≤ 75 then some ⟨ct, z, h⟩ else none
end Rime.Mldsa87
