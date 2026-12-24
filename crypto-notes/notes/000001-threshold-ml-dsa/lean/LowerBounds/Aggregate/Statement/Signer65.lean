import Common.MLDSA
/-! # The ML-DSA-65 signer, one attempt at a time

These are the lines of `Common.Stock.attempt` and `Common.recompute`, cut at the call of the challenge hash.
`Witness/Tie.lean` proves that they agree. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Common

/-- The values `w₁`: 1,536 digits of 4 bits, or 768 bytes. -/
abbrev W1 := Vec 6 (ZMod 16)
/-- A nonce: 1,280 values of 20 bits. -/
abbrev Nonce := Vec 5 (Fin 1048576)
/-- The nonce `y`, with coefficients in `[-γ₁ + 1, γ₁]`. -/
def Nonce.val (y : Nonce) : Vec 5 Fq := modq fun i => -524287 + (y i).val

/-- A key: the matrix, the two secret parts, and the table of the hash that SampleInBall reads. -/
structure Key where (A : Mat) (s1 : Vec 5 (Fin 9)) (s2 : Vec 6 (Fin 9)) (ball : Seed → Out)
/-- `(s₁, s₂)`, with coefficients in `[-4, 4]`. -/
def Key.s (k : Key) : Pair := (fun i => -4 + (k.s1 i).val, fun i => -4 + (k.s2 i).val)
/-- `t = A s₁ + s₂`. -/
def Key.t (k : Key) : Vec 6 Fq := image k.A k.s
/-- What the verifier of FIPS 204 reads. -/
structure Pub where (A : Mat) (t1 : Vec 6 (Fin 1024)) (ball : Seed → Out)
def Key.pub (k : Key) : Pub := ⟨k.A, high k.t, k.ball⟩
/-- A signature `(c~, z, h)`. -/
structure Signature where (ct : Seed) (z : Vec 5 Fq) (h : Vec 6 Bool)

/-- `w₁ = HighBits(A y)`. -/
def commit (k : Key) (y : Nonce) : W1 := highBits (k.A.app y.val)
/-- The rest of an attempt, once the hash has answered `c~` (FIPS 204, Algorithm 7, lines 16 to 30). -/
def respond (k : Key) (y : Nonce) (ct : Seed) : Option Signature :=
  let c := sampleInBall (k.ball ct)
  let z := y.val + scale c (modq k.s.1)
  let r := k.A.app y.val - scale c (modq k.s.2)
  let ct0 := scale c (modq (low k.t))
  let h := makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧ weight h ≤ 55
  then some ⟨ct, z, h⟩ else none
/-- The value `w₁' = UseHint(h, A z - c t₁ 2^d)` that the verifier recomputes (Algorithm 8, lines 8 to 10). -/
def point (p : Pub) (σ : Signature) : W1 :=
  fun i => useHint (σ.h i) ((p.A.app σ.z - scale (sampleInBall (p.ball σ.ct)) (scaleUp p.t1)) i)
end LowerBounds.Aggregate.MLDSA
