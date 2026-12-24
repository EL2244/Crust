import Graupel.Statement.Table
import Graupel.Statement.Sampler
/-! # Graupel: checks on the definitions of the model

The files on the rings, the block in the clear, the sampler, the table and the lock hold definitions and no claims, so a
slip in one of their constants would fail no theorem: it would only leave the evaluator's hypothesis unmet. This file
states facts that tie those definitions to the specification's numbers, and facts that some of their comments rely on.

* The chain of primes, the counts of rows, the plaintext modulus `tp` and its fourth powers, the unit `F` of the read-out,
  the values `C` and `D` at the slots, `γ₀` and the ends of the step maps have the specification's values.
* The payload of the five key rows does not read sk: it is the conjugate of the signing key times public factors. The
  payload of the row of sk² does read sk.
* `roundedHigh` is not the HighBits of FIPS 204 near a boundary.
* The norm in `HoldsConstant` is taken over the 15,360 embeddings of the ring into ℂ. One coefficient `c` has the squared
  norm `15360 c²` there, so an error inside the bound `2 ^ -122.55 Q` on the coefficients can fail the bound
  `2 ^ -118.55 Q` over the embeddings.
* A key passes the key test with positive chance, so a division by `keyTestRate` divides by no junk value.
* The table's layout of a lock secret reads back the secret.
* A lock secret can have a norm above 27, the specification's bound, which these draws do not apply.
* The decoder returns each signer's string from the sum of the encodings plus an error below half a step.
* The sparse ternary draw of sk has the chances that its comment gives. -/
noncomputable section
namespace Graupel.Model
open Classical Finset Function Common

/-- The chain has 34 distinct numbers, each 1 modulo 197,120 (the claim does not say that they are prime). The table has 48 rows in `RingSk`, 42 of them under sk. `tp tpBar`
has all four coordinates 769, which is -769 in `ℤ[ζ₅]`. The fourth powers, `F`, `γ₀` and the step maps' ends are those of
the specification. -/
def Constants : Prop := chainPrimes.Nodup ∧ chainPrimes.length = 34 ∧ (∀ p ∈ chainPrimes, p % 197120 = 1) ∧
  allRows.length = 48 ∧ rowsUnderSk.length = 42 ∧ zeta5Mul tp tpBar = (fun _ => 769) ∧
  fourthPower tp = ![-529061, -806786, -529061, -806786] ∧ fourthPower tpBar = ![-806786, -529061, -806786, -529061] ∧
  keyRowFactor = 117630092161 ∧ 4.2309 < gammaFactor ∧ gammaFactor < 4.231 ∧
  step0 384 = 137 ∧ step0 17 = 14 ∧ step0 16 = 0 ∧ step0 (-17) = -14 ∧ step1 384 = 140 ∧ step1 17 = 27 ∧
  quarter 0 = 0 ∧ quarter 97 = 1 ∧ quarter 384 = 3
/-- The value `C` of `tpBar⁴` at each slot is 1,335,847, and `√-7 = D √7` at each slot for `D = 340837298064`. -/
def SlotConstants : Prop := keyRowCofactor = 1335847 ∧ pairDelta = 340837298064
/-- The payload of a key row is the same for every sk. The payload of the row of sk² is not. -/
def KeyRows : Prop :=
  (∀ (i : Fin 5) (l n : ℕ) (d : List ℕ) (x x' : SkSecret) (s : Pair) (γ : Gamma) (p : ℕ),
    Row.limb ⟨.sbar i, l, n, d⟩ x s γ p = Row.limb ⟨.sbar i, l, n, d⟩ x' s γ p) ∧
  ∃ (l n : ℕ) (d : List ℕ) (x x' : SkSecret) (s : Pair) (γ : Gamma) (p : ℕ),
    Row.limb ⟨.square, l, n, d⟩ x s γ p ≠ Row.limb ⟨.square, l, n, d⟩ x' s γ p
/-- At `w = 261888` the HighBits of FIPS 204 is 0, and `roundedHigh` of the rounding of `w` is 1. -/
def HighBits : Prop := useHint false (261888 : Fq) = 0 ∧ roundedHigh (round14 fun _ => (261888 : Fq)) 0 = 1
/-- The ring has 15,360 embeddings into ℂ. One coefficient `c` has the squared norm `15360 c²` over them, and some error
whose norm over the coefficients is at most `2 ^ -122.55 Q` has a norm above `2 ^ -118.55 Q` over the embeddings. -/
def Embeddings : Prop := Nat.card (RingOk →+* ℂ) = 15360 ∧
  (∀ (k : Fin 15360) (c : ℤ), ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element (Pi.single k c))‖ ^ 2 = 15360 * (c : ℝ) ^ 2) ∧
  ∃ e : Coefficients, ∑ k, (e k : ℝ) ^ 2 ≤ (2 ^ (-122.55 : ℝ) * realQ) ^ 2 ∧
    (2 ^ (-118.55 : ℝ) * realQ) ^ 2 < ∑ᶠ σ : RingOk →+* ℂ, ‖σ (RingOk.element e)‖ ^ 2
/-- A key passes the key test with positive chance. -/
def TestRate : Prop := 0 < keyTestRate ∧ keyTestRate ≤ 1
/-- The lock rows' layout of a secret, read back by `lockColumns`, gives the secret. -/
def Layout : Prop := ∀ (D : LockSecret) (i : Fin (4 * 256)), i.val % 256 < 240 → lockColumns (lockInRows D) i = D i
/-- Some lock secret that `lockSecret` draws has a squared norm above `27 ^ 2`. -/
def SecretNorm : Prop := ∃ g ∈ lockSecret.support, (27 : ℤ) ^ 2 < ∑ i, g i ^ 2
/-- For a signer `j` of `S`, the sum of all signers' encodings plus an error below half a step at each place decodes to
`j`'s string. -/
def Decodes : Prop := ∀ (S : Finset Party) (uk : Party → Key) (e : LockPlace → ℤ) (j : Party), j ∈ S →
  (∀ π, |e π| < 2 ^ (10 - lockBits #S)) →
  decodeString S j (fun π => (((∑ i ∈ S, encodeString S i (uk i) π : ℕ) : ℤ) + e π : ℤ)) = uk j
/-- A control for `Decodes`: with one signer and the string 0, an error of exactly half a step, 64, at every place
turns the first byte into 17. So the bound in `Decodes` cannot be relaxed to `≤`. -/
def DecodeEdge : Prop := decodeString {0} 0 (fun π => ((((∑ i ∈ ({0} : Finset Party), encodeString {0} i 0 π : ℕ) : ℤ) +
    64 : ℤ) : ZMod (2 ^ 11))) 0 = 17 ∧ (64 : ℤ) = 2 ^ (10 - lockBits #({0} : Finset Party))
/-- The sparse ternary draw is 0 with chance 15/16, and 1 or -1 with chance 1/32 each. -/
def Sparse : Prop := sparseTernary 0 = 15 / 16 ∧ sparseTernary 1 = 1 / 32 ∧ sparseTernary (-1) = 1 / 32
/-- The mixing multiplies the sum of squares of its four arrays by 20,480. -/
def MixScales : Prop := ∀ t : Fin 4 → Spot → ℤ, ∑ w, ∑ s, mix t w s ^ 2 = 20480 * ∑ w, ∑ s, t w s ^ 2
/-- The checks. -/
def All : Prop := Constants ∧ SlotConstants ∧ KeyRows ∧ HighBits ∧ Embeddings ∧ TestRate ∧ Layout ∧ SecretNorm ∧ Decodes ∧
  DecodeEdge ∧ Sparse ∧ MixScales
end Graupel.Model
