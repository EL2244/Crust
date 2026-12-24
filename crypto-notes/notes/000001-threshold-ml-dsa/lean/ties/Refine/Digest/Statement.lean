import Digest.Statement
import Rust.Digest.Funs
import Rust.Std.Bytes

/-!
# The crate aggregate-digest refines the model

The first part reads Rust values as values of Digest.Statement. KeyMatrix::entries has its claim in Statement.Entry, and the derived clone of a matrix has none.
The claims here say that each other public
function returns, with no panic and no overflow, the value that the model defines; unpack does so on digits in range under a key of 1,952 bytes, and refuses all
other inputs. In f x ⦃ r => P r ⦄
the call f x returns some r for which P r holds.
-/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest
open Fips204 (real)

/-! ## Rust values as model values -/

abbrev Words256 := Array U64 256#usize
/-- Each word is a residue below P. -/
def Reduced (a : Words256) : Prop := ∀ x ∈ a.val, x.val < P
def poly (a : Words256) : RP := .of fun u => (a.val[u.val]!.val : ℕ)

/-- The roots of X^256 + 1 modulo P, in the order of the transform. -/
def root (i : Fin 256) : ZMod P := 45853124780990 ^ (2 * Fips204.bitRev8 i + 1)
/-- The words a hold the values of f at the roots. -/
def IsTransform (a : Words256) (f : RP) : Prop :=
  Reduced a ∧ ∀ i, poly a i = ∑ u, f u * root i ^ u.val

/-- The Rust matrix m holds G. -/
def HoldsMatrix (m : matrix.KeyMatrix) (G : KeyMatrix) : Prop :=
  ∀ t c, Reduced m.entries.val[2 * t.number + c.val]! ∧ poly m.entries.val[2 * t.number + c.val]! = G t c
/-- The Rust sum s holds the 107 entries of V. -/
def HoldsSum (s : digest.Sum) (V : Value) : Prop :=
  ∀ t g, Used t g → IsTransform s.transforms.val[entry t g]! (V t g)
/-- The Rust trapdoor k holds K. -/
def HoldsTrapdoor (k : trapdoor.Trapdoor) (K : Trapdoor) : Prop :=
  ∀ r t, IsTransform k.transforms.val[16 * r.val + t.val]! (red K r t)

abbrev RustDigits := Array (Array U16 256#usize) 11#usize
def digits (x : RustDigits) : Digits := .of fun c g => .of fun u =>
  if 6 * c.val + g.val < 11 then (x.val[6 * c.val + g.val]!.val[u.val]!.val : ℕ) else 0
def words (d : digest.Digest) : Words := fun i => d.words.val[i.val]!.bv
/-- The number that bytes give, low end first. -/
def number (l : List U8) : ℕ := l.foldr (fun b n => b.val + 256 * n) 0
def draws (x : Array U8 57936#usize) : Stream := fun i => .ofNat _ (number ((x.val.drop (6 * i.val)).take 6))
/-- The bytes with the given values. -/
def bytesOf {N : Usize} (b : Fin N.val → Fin 256) : Array U8 N :=
  Array.make N (List.ofFn fun i => (⟨BitVec.ofNat 8 (b i)⟩ : U8)) (by simp)
/-- Polynomial number n reads η pairs of bits for each coefficient, in order. -/
def coins (η : ℕ) (l : List U8) (n : ℕ) : Coins η := fun u i =>
  let bit (j : ℕ) := l[j / 8]!.val.testBit (j % 8)
  let pair := η * (256 * n + u.val) + i.val
  (bit (2 * pair), bit (2 * pair + 1))
/-- Λ on the diagonal, if the key is marked. -/
def mark (marked : Bool) : Matrix (Fin 2) (Fin 2) RP := if marked then Λ • 1 else 0

/-! ## The claims -/

/-- The public constants are the model's. -/
def Constants : Prop :=
  ring.P ⦃ r => r.val = P ⦄ ∧ trapdoor.LAMBDA ⦃ r => r.val = Λ ⦄ ∧ digest.REMAINDER.val = ρ ∧
  trapdoor.MAX_SIGNATURES.val = 4096 ∧ digest.DIGEST_BYTES ⦃ r => r.val = 82176 ⦄ ∧ matrix.STREAM_BYTES.val = 57936 ∧
  ∀ i < 11, digits.BOUND.val[i]!.val = bound (.ofNat _ (i / 6)) (.ofNat _ i)

/-- Matrices: the zero matrix, sums, reading a stream and planting. -/
def Matrices : Prop :=
  matrix.KeyMatrix.zero ⦃ m => HoldsMatrix m 0 ⦄ ∧
  (∀ m m' G G', HoldsMatrix m G → HoldsMatrix m' G' →
    matrix.KeyMatrix.add m m' ⦃ s => HoldsMatrix s (G + G') ⦄) ∧
  (∀ x, matrix.matrix_of x ⦃ r => match r, matrixOf (draws x) with
    | some m, some G => HoldsMatrix m G
    | none, none => True
    | _, _ => False ⦄) ∧
  ∀ x m G, HoldsMatrix m G → matrix.plant x m ⦃ y => draws y = plant (draws x) G ⦄

/-- The digest: exact sums, rounding, the test of an opening, and bytes. -/
def Digests : Prop :=
  digest.Sum.zero ⦃ s => HoldsSum s 0 ⦄ ∧
  (∀ s V m G x, HoldsSum s V → HoldsMatrix m G →
    digest.Sum.add s m x ⦃ s' => HoldsSum s' (V + G * red (digits x)) ⦄) ∧
  (∀ s V, HoldsSum s V → digest.Sum.round s ⦃ d => words d = toWords V ⦄) ∧
  (∀ s V d, HoldsSum s V → digest.Sum.opens s d ⦃ b => b = true ↔ ∃ τ : Matrix Row (Fin 6) RZ,
    ∀ t g, Used t g → Within 0 ρ (τ t g) ∧ ofWords (words d) t g + red τ t g = V t g ⦄) ∧
  (∀ d, digest.Digest.to_bytes d ⦃ y => y.val.length = 82176 ∧
    ∀ i : Fin 10272, number ((y.val.drop (8 * i.val)).take 8) = (words d i).toNat ⦄) ∧
  ∀ y, digest.Digest.from_bytes y ⦃ r => (r.isSome ↔ y.val.length = 82176) ∧
    ∀ d ∈ r, ∀ i : Fin 10272, (words d i).toNat = number ((y.val.drop (8 * i.val)).take 8) ⦄

/-- The trapdoor: its draw, the lower block that it makes, its test and the decoder. -/
def Trapdoors : Prop :=
  (∀ c, trapdoor.Trapdoor.from_coins c ⦃ k =>
    HoldsTrapdoor k (.of fun r t => small (coins 1 c.val (16 * r.val + t.val))) ⦄) ∧
  (∀ k K m G c marked, HoldsTrapdoor k K → HoldsMatrix m G →
    trapdoor.Trapdoor.encrypt k m c marked ⦃ m' => HoldsMatrix m' (.fromRows G.toRows₁ (red K * G.toRows₁ +
      red (.of fun r a => small (coins 6 c.val (2 * r.val + a.val))) + mark marked)) ⦄) ∧
  (∀ k K m G marked, HoldsTrapdoor k K → HoldsMatrix m G →
    trapdoor.Trapdoor.fits k m marked ⦃ b => b = true ↔ ∃ E : Matrix (Fin 2) (Fin 2) RZ,
      (∀ r a, Within (-6) 6 (E r a)) ∧ G.toRows₂ = red K * G.toRows₁ + red E + mark marked ⦄) ∧
  ∀ k K m G d, HoldsTrapdoor k K → HoldsMatrix m G →
    trapdoor.Trapdoor.decode k m d ⦃ x => digits x = decode K G (ofWords (words d)) ⦄

/-- The input of block j of an address's stream. -/
def frame (a : Common.Bytes) (j : ℕ) : Common.Bytes :=
  ("aggregate/matrix".toList.map fun c => .ofNat _ c.toNat) ++ List.replicate 112 0 ++
    Fips204.integerToBytes j 4 ++ Fips204.integerToBytes 1 4 ++ a

/-- The stream of an address, for any function h in the place of SHA-512. -/
def Streams : Prop :=
  ∀ (h : Common.Bytes → Fin 64 → Fin 256) [X : Ext],
    (∀ s, X.ext_sha512 s = .ok (Rust.arr 64#usize (h (Rust.bytes s.val)))) → ∀ a, matrix.stream a ⦃ x =>
      ∀ i < 57936, Rust.byte x.val[i]! = h (frame (Rust.bytes a.val) (i / 64)) (.ofNat _ i) ⦄

/-- The bounds at which the crate mldsa stops its samplers: 256 bytes for SampleInBall, and 336 candidates for an
entry of ExpandA. The other two are not read here. -/
def used : Fips204.Bound := ⟨256, 481, 336, 1000⟩

/-- Addresses and signatures, on SHAKE as Fips204 defines it. The samplers of FIPS 204 stop at
these bounds, in the code and in the model alike. -/
def Signatures : Prop :=
  (∀ pk, matrix.address pk ⦃ a => Rust.bytes a.val = (real.h (Rust.bytes pk.val) 64).take 8 ⦄) ∧
  (∀ x, digits.in_range x ⦃ b => b = true ↔ InRange (digits x) ⦄) ∧
  (∀ sig, digits.pack sig ⦃ r => r.map digits = pack real used (Rust.bytes sig.val) ⦄) ∧
  (∀ (pk M' : Slice U8) x, ¬ (pk.val.length = 1952 ∧ InRange (digits x)) →
    digits.unpack pk M' x ⦃ r => r = none ⦄) ∧
  ∀ (pk M' : Slice U8) x, pk.val.length = 1952 → InRange (digits x) →
    digits.unpack pk M' x ⦃ r => (r.map fun s => Rust.bytes s.val).getD [] =
      unpack real used (Rust.bytes pk.val) (Rust.bytes M'.val) (digits x) ⦄

/-- **Extraction on the code.** Take a trapdoor drawn from any coins, and at most 4,096 matrices that pass
the code's test, with j alone marked. Then the code's decoder, given their sum and any digest, returns the
digits at j of every opening of that digest. -/
def Extraction : Prop :=
  ∀ (n : ℕ) (c : Array U8 2048#usize) (k : trapdoor.Trapdoor) (m : Fin n → matrix.KeyMatrix)
    (G : Fin n → KeyMatrix) (j : Fin n) (sum : matrix.KeyMatrix) (d : digest.Digest) (X : Fin n → Digits),
    n ≤ 4096 → trapdoor.Trapdoor.from_coins c = .ok k → (∀ i, HoldsMatrix (m i) (G i)) →
    (∀ i, trapdoor.Trapdoor.fits k (m i) (i = j) = .ok true) → HoldsMatrix sum (∑ i, G i) →
    Opens G univ (ofWords (words d)) X → trapdoor.Trapdoor.decode k sum d ⦃ x => digits x = X j ⦄

/-- The slice ms holds the matrices G 0, G 1 and so on. -/
def HoldsAll (ms : Slice matrix.KeyMatrix) (G : ℕ → KeyMatrix) : Prop :=
  ∀ i (h : i < ms.val.length), HoldsMatrix ms.val[i] (G i)

/-- The two checked calls: is_opening decides the relation, and extract decides the test of a trapdoor and
then decodes. So whatever extract returns is the marked entry of all digits that is_opening accepts. -/
def Checked : Prop :=
  (∀ ms G (xs : Slice RustDigits) d, HoldsAll ms G → digest.is_opening ms xs d ⦃ b => b = true ↔
    xs.val.length = ms.val.length ∧ Opens G (range ms.val.length) (ofWords (words d)) fun i => digits xs.val[i]! ⦄) ∧
  (∀ k K ms G (j : Usize) d, HoldsTrapdoor k K → (∀ r t, Within (-1) 1 (K r t)) → HoldsAll ms G →
    trapdoor.Trapdoor.extract k ms j d ⦃ r => (r.isSome ↔ IsTrapdoor G (range ms.val.length) j.val K) ∧
      ∀ x ∈ r, digits x = decode K (∑ i ∈ range ms.val.length, G i) (ofWords (words d)) ⦄) ∧
  ∀ c k ms G xs (j : Usize) d x, trapdoor.Trapdoor.from_coins c = .ok k → HoldsAll ms G →
    trapdoor.Trapdoor.extract k ms j d = .ok (some x) → digest.is_opening ms xs d = .ok true →
    digits x = digits xs.val[j.val]!

/-- **Packing on the code.** A signature that the verifier accepts passes pack, and unpack gives it back. -/
def RoundTrip : Prop :=
  ∀ pk M' sig : Slice U8, Fips204.verifyInternal Fips204.ml65 real used (Rust.bytes pk.val) (Rust.bytes M'.val)
    (Rust.bytes sig.val) = some true → digits.pack sig ⦃ r => ∃ x ∈ r, digits.unpack pk M' x ⦃ s =>
      (s.map fun s => Rust.bytes s.val) = some (Rust.bytes sig.val) ⦄ ⦄

/-- The tie as a whole. Statement.Games carries the bounds on aggregates to the code. -/
def Claim : Prop := Constants ∧ Matrices ∧ Digests ∧ Trapdoors ∧ Streams ∧ Signatures ∧ Extraction ∧ Checked ∧
  RoundTrip

end Refine.Digest
