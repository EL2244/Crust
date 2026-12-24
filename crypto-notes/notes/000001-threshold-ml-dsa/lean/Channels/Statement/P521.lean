import Channels.Statement.Scalar
import Common.Standard
import Standards.Sp80056a
/-! # The handshake of peer links: the exchange on P-521

The parts of the composite KEM on the curve, from the definitions of note 000014: P-521 of SP 800-186, the uncompressed form of
SEC 1, 2.3.3, and the partial validation and the primitive of SP 800-56A, 5.6.2.3.4 and 5.7.1.2. The scalar is that of
`Channels.Curve.scalar`. The claims take no premise on the curve. They concern these definitions, and no library. -/
noncomputable section
namespace Channels.Curve
open Common Consensus Common.Standard
open Standards (natOfBytesBE GF)
open Standards.Sp800186 (P521)
open Standards.Sp80056a (ECC.partialValidation ECC.CDH)

/-- A string of l bytes in the type of such strings. Zeros stand for a string of another length. -/
def fit (l : ℕ) (x : Bytes) : List.Vector (Fin 256) l := if h : x.length = l then ⟨x, h⟩ else .replicate l 0
/-- Scalar(u)·G, uncompressed. -/
def multiple (u : Scalar) : Bytes := toBytes (Standards.Sec1.pointToOctets false (P521.mul (value u) (some P521.G)))
/-- The numbers x and y of 133 bytes 04 ‖ x ‖ y. -/
def coordinates (P : Bytes) : Option (ℕ × ℕ) :=
  if P.length = 133 ∧ P.head? = some 4 then
    some (natOfBytesBE (ofBytes ((P.drop 1).take 66)), natOfBytesBE (ofBytes (P.drop 67))) else none
/-- The point that the bytes give, if they pass the test. -/
def validated (P : Bytes) : Option (GF Standards.Sp800186.P521.p × GF Standards.Sp800186.P521.p) :=
  ECC.partialValidation P521 (coordinates P)
/-- The x-coordinate of Scalar(u)·P, if the scalar lies in the range of the primitive, the bytes pass the test and the
primitive gives no error. -/
def shared (u : Scalar) (P : Bytes) : Option Bytes :=
  if h : 1 ≤ value u ∧ value u ≤ n - 1 then
    (validated P).bind fun Q => (ECC.CDH P521 ⟨value u, h⟩ Q).map fun z => toBytes z.toList else none
/-- The inner KEM and the combiner of X, with the exchange on P-521. A draw of another length, which no game forms, counts as
zeros, and so does the coordinate on bytes that fail the test. -/
def p521 (X : Parts) : Parts :=
  { X with
    point P := (validated P).isSome
    base u := fit 133 (multiple (fit 98 u))
    dh u P := fit 66 ((shared (fit 98 u) P).getD []) }

/-- **No value stands in.** On each draw the public point is the multiple of G as the standard writes it, and on each point
that passes the test the primitive gives the shared coordinate. The bytes that pass are the uncompressed forms of the finite
points of the curve. -/
def Defined : Prop := ∀ (X : Parts) (u : Scalar), ((p521 X).base u.1).1 = multiple u ∧
  (∀ P, (p521 X).point P → shared u P = some ((p521 X).dh u.1 P).1) ∧
  ∀ P Q, validated P = some Q ↔ P521.OnCurve (some Q) ∧ P = toBytes (Standards.Sec1.pointToOctets (K := .prime _) false (some Q))
/-- **The handshake over P-521.** For each inner KEM and combiner: draws are uniform blocks, no key or ciphertext has a
probability above 2^-520, failures are at most those of the inner KEM, honest points pass, and IND-CPA reduces to the inner
KEM and the combiner. -/
def OverP521 : Prop := ∀ (G : Setting) (X : Parts), G.toKem = composite (p521 X) →
  G.Uniform ∧ G.Spread (1 / 2 ^ 520) ∧ G.failure ≤ X.inner.failure ∧
  (∀ ek c, G.opens (G.enc ek c).1) ∧ (∀ seed, G.valid (G.pub seed) ↔ X.inner.valid (X.inner.pub (seed.take 64))) ∧
  ∀ D, |G.cpa D| ≤ |X.inner.cpa (toInner (p521 X) D)| +
    |prf .closed (fun k x => pure (X.combine k x)) (toCombiner (p521 X) D)|

end Channels.Curve
