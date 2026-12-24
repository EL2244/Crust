import Common.Seal
import Aggregate.Circuit.Statement.Constants
/-! # FIPS 204 encodings and verification for ML-DSA-65

IntegerToBytes, BytesToBits, pkDecode, sigEncode, sigDecode and w1Encode are those of note 000014 at ML-DSA-65, read on lists
of any length and on functions in place of arrays. ML-DSA.Verify_internal (Algorithm 8) is written over them. The hash, ExpandA,
SampleInBall and the computation of A z - c t1 2^d stay abstract in `Prims`, so `verifyInternal` is defined for any choice of them. Verify_internal is the
base of the predicate in section 4 of specs/moraine-two-layer.md. -/

namespace Aggregate.Circuit

/-- A byte, an integer from 0 to 255. -/
abbrev Octet := Fin 256
/-- An element of the ring R, given by its 256 integer coefficients. Coefficient `i` is the coefficient of X^i. -/
abbrev Poly := Fin 256 → ℤ
/-- A hint, an element of R_2^6. Entry `h i j` is coefficient `j` of polynomial `i`. -/
abbrev Hint := Fin 6 → Fin 256 → Bool

namespace Lib
open Standards.Fips204
/-- An array of bytes as a string. -/
def octets {n : ℕ} (B : 𝔹 n) : List Octet := B.toList.map BitVec.toFin
/-- The first `n` bytes of `s`, where bytes past its end read as 0. -/
def fit (n : ℕ) (s : List Octet) : 𝔹 n := .ofFn fun i => .ofFin (s.getD i 0)
/-- Polynomials as arrays, and back. -/
def table {α : Type} {m : ℕ} (f : Fin m → Fin 256 → α) : Vector (Vector α 256) m := .ofFn fun i => .ofFn (f i)
def rows {α : Type} {m : ℕ} (v : Vector (Vector α 256) m) : Fin m → Fin 256 → α := fun i j => v[i][j]
/-- The inputs that Algorithm 26 admits. -/
abbrev Admits (z : Vector R 5) (h : Vector R₂ 6) : Prop :=
  (∀ i : Fin 5, Within (-(2 ^ 19 - 1 : ℕ)) (2 ^ 19 : ℕ) z[i]) ∧ ones h ≤ 55
theorem admits_zero : Admits (.replicate 5 (.replicate 256 0)) (.replicate 6 (.replicate 256 false)) :=
  ⟨fun i j => by simp, by simp [ones, Vector.map_replicate, Vector.count_replicate]⟩
end Lib
open Lib Standards

/-- Algorithm 11 of FIPS 204, IntegerToBytes(x, α). -/
@[irreducible] def integerToBytes (x α : ℕ) : List Octet := octets (Fips204.IntegerToBytes x α)

/-- Algorithm 13, BytesToBits. -/
@[irreducible] def bytesToBits (z : List Octet) : List Bool := Seal.wrap <| (Fips204.BytesToBits (z.map .ofFin)).toList

/-- The sublist of `s` of length `n` from position `a`. It is shorter when `s` ends before a + n. -/
def slice {α : Type} (s : List α) (a n : ℕ) : List α := (s.drop a).take n

/-- Algorithm 23, pkDecode, which gives ρ and t1. On a string of fewer than 32 bytes ρ is that string. -/
@[irreducible] def pkDecode (pk : List Octet) : List Octet × (Fin 6 → Poly) := Seal.wrap <|
  let k := Fips204.pkDecode (P := Fips204.ML_DSA_65) (fit _ pk)
  ((octets k.1).take pk.length, rows k.2)

/-- Algorithm 26, sigEncode(c̃, z, h). Outside the inputs that the algorithm admits, z and h are taken as zero. -/
@[irreducible] def sigEncode (ct : List Octet) (z : Fin 5 → Poly) (h : Hint) : List Octet := Seal.wrap <|
  let encode z h ok := octets (Fips204.sigEncode (P := Fips204.ML_DSA_65) (fit 48 ct) z h ok)
  if ok : Admits (table z) (table h) then encode _ _ ok else encode _ _ admits_zero

/-- Algorithm 27, sigDecode, which gives c̃, z and the hint, or `none` in its place. On a string of fewer than 48 bytes c̃
is that string. -/
@[irreducible] def sigDecode (σ : List Octet) : List Octet × (Fin 5 → Poly) × Option Hint := Seal.wrap <|
  let s := Fips204.sigDecode (P := Fips204.ML_DSA_65) (fit _ σ)
  ((octets s.1).take σ.length, rows s.2.1, s.2.2.map rows)

/-- Algorithm 28, w1Encode. A coefficient outside [0, 15] is read modulo 16, or as 0 if it is negative. -/
@[irreducible] def w1Encode (w1 : Fin 6 → Poly) : List Octet := Seal.wrap <|
  octets (Fips204.w1Encode (P := Fips204.ML_DSA_65) (table fun i j => ((w1 i j).toNat % 16 : ℕ))
    fun i j => by simp only [table, Fin.getElem_fin, Vector.getElem_ofFn]; show _ ∧ _ ≤ 15; omega)

/-- The number of set coefficients of a hint, over all six polynomials. -/
def weight (h : Hint) : ℕ :=
  (Finset.univ.filter (fun p : Fin 6 × Fin 256 => h p.1 p.2 = true)).card

/-- The primitives that Verify uses and that this module leaves abstract. `Mat` is the type of the matrix Â, `H` is the
hash H(str, ℓ) on bit strings, `expandA` is Algorithm 32, `sampleInBall` is Algorithm 29, and `wApprox` computes line
9 of Algorithm 8, A z - c t1 2^d. -/
structure Prims where
  Mat : Type
  H : List Bool → ℕ → List Octet
  expandA : List Octet → Mat
  sampleInBall : List Octet → Poly
  wApprox : Mat → (Fin 5 → Poly) → Poly → (Fin 6 → Poly) → Fin 6 → Poly

/-- Lines 3 to 13 of Algorithm 8 of FIPS 204 over the primitives `P`, on the decoded key and signature. It rejects when the hint fails to
decode, and otherwise recomputes tr, μ, c, w1 and c̃. It accepts exactly if every coefficient of z has absolute value
below `γ1` - `β` and the recomputed c̃ equals the one in the signature. -/
def verifyDecoded (P : Prims) (pk : List Octet) (M' : List Bool) :
    List Octet × (Fin 6 → Poly) → List Octet × (Fin 5 → Poly) × Option Hint → Bool
  | _, (_, _, none) => false
  | (ρ, t1), (ct, z, some h) =>
    let A := P.expandA ρ
    let tr := P.H (bytesToBits pk) 64
    let μ := P.H (bytesToBits tr ++ M') 64
    let c := P.sampleInBall ct
    let w' := P.wApprox A z c t1
    let w1 : Fin 6 → Poly := fun i j => useHint (h i j) (w' i j)
    let ct' := P.H (bytesToBits (μ ++ w1Encode w1)) 48
    decide (∀ i j, |z i j| < γ1 - β) && decide (ct = ct')

/-- Algorithm 8 of FIPS 204, ML-DSA.Verify_internal(pk, M', σ), over the primitives `P`. -/
def verifyInternal (P : Prims) (pk : List Octet) (M' : List Bool) (σ : List Octet) : Bool :=
  verifyDecoded P pk M' (pkDecode pk) (sigDecode σ)

end Aggregate.Circuit
