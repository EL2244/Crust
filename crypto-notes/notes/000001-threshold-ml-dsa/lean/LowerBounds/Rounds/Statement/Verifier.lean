import Fips204.Statement.Algorithms
import LowerBounds.Rounds.Statement.Search
/-! # A signature moves between messages on the verifier of FIPS 204

The message reaches the verifier through one hash input alone. These claims hold for every parameter set, every pair of
hash functions (SHAKE among them) and every public key. -/
namespace LowerBounds.Rounds
open Common Fips204
variable (p : Params) (X : Xof) (b : Bound)

/-- The message representative `μ` of Algorithms 3 and 8. -/
def digestOf (pk M ctx : Bytes) : Bytes :=
  X.h (X.h pk 64 ++ (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M)) 64

/-- The encoded commitment $\mathbf{w}_1$ that Algorithm 8 recomputes from key and signature, and hashes after `μ`. The
lines are those of `Fips204.verifyMu`. The message plays no part. -/
def commitmentOf (pk sig : Bytes) : Option Bytes := do
  let (rho, t1) := pkDecode p pk
  let (ct, z, h) := sigDecode p sig
  let h ← h
  let A ← expandA p X b rho
  let c ← sampleInBall p X b ct
  let w := (sub (matrixVectorNTT A ((modq z).map ntt))
    (scalarVectorNTT (ntt (toRq c)) ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt
  return w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h w)

/-- **Transfer.** Let `sig` verify on `M`, with the commitment `w`. Hash a second message `M'` with the same commitment. If
that hash value gives the same challenge as the one in `sig`, then `sig` with its hash value replaced verifies on `M'`.
The two hash values need not agree. -/
def Transfer : Prop :=
  ∀ (p : Params) (X : Xof) (b : Bound) (pk M ctx M' ctx' sig w : Bytes), ctx'.length ≤ 255 →
    verify p X b pk M sig ctx = some (some true) → commitmentOf p X b pk sig = some w →
    let ct' := X.h (digestOf X pk M' ctx' ++ w) (p.lambda / 4)
    sampleInBall p X b ct' = sampleInBall p X b (sig.take (p.lambda / 4)) →
    verify p X b pk M' (ct' ++ sig.drop (p.lambda / 4)) ctx' = some (some true)

/-- **The point of a signature.** A signature that verifies has a commitment, and its hash value is the hash of the
message representative with that commitment. -/
def HasPoint : Prop :=
  ∀ (p : Params) (X : Xof) (b : Bound) (pk M ctx sig : Bytes), verify p X b pk M sig ctx = some (some true) →
    ∃ w, commitmentOf p X b pk sig = some w ∧
      sig.take (p.lambda / 4) = X.h (digestOf X pk M ctx ++ w) (p.lambda / 4)

/-- The verifier of FIPS 204 under the key `pk` as a `Format`. A hash value is the string $\tilde{c}$, its challenge is what
SampleInBall makes of it, and a response is the rest of the signature. The commitment is recomputed from challenge and
response by the lines of Algorithm 8, with its checks on lengths, on the hint and on the norm of $\mathbf{z}$. -/
def stock (pk : Bytes) : Format Bytes Bytes (Option R) Bytes where
  chal := sampleInBall p X b
  commit c rest := do
    if pk.length ≠ p.pkLen ∨ p.lambda / 4 + rest.length ≠ p.sigLen then none
    let (rho, t1) := pkDecode p pk
    let (_, z, h) := sigDecode p (List.replicate (p.lambda / 4) 0 ++ rest)
    if ¬norm z < p.gamma1 - p.beta then none
    let h ← h
    let A ← expandA p X b rho
    let c ← c
    let w := (sub (matrixVectorNTT A ((modq z).map ntt))
      (scalarVectorNTT (ntt (toRq c)) ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt
    return w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h w)

/-- **The standard has the format.** Algorithm 8 accepts a signature on `μ` exactly when it is valid in the format `stock`
on the row $\mathbf{w}_1 \mapsto H(\mu \Vert \mathbf{w}_1)$. -/
def HasFormat : Prop :=
  ∀ (p : Params) (X : Xof) (b : Bound) (pk mu ct rest : Bytes), ct.length = p.lambda / 4 →
    (verifyMu p X b pk mu (ct ++ rest) = some true ↔
      (stock p X b pk).Valid (fun w => X.h (mu ++ w) (p.lambda / 4)) (some (ct, rest)))

/-! ## The same on finite types, with the challenge hash as a table of rows

This form can stand for `S.fmt` in `Birthday`. It can do so in `Level` when no hash value runs out of SampleInBall's
bound, since a failure counts as a challenge here, and one of negligible chance breaks the balance. On a random stream
that asks about 256 bytes for ML-DSA-65 and 361 for ML-DSA-87. At 221 bytes about $2^{43}$ hash values of ML-DSA-65 run out. -/

/-- Strings of `n` bytes. -/
abbrev Str (n : ℕ) := List.Vector (Fin 256) n
/-- The length of an encoded commitment: 768 bytes for ML-DSA-44 and -65, and 1,024 for ML-DSA-87. -/
def w1Len : ℕ := p.k * ((256 * bitlen ((q - 1) / (2 * p.gamma2) - 1) + 7) / 8)

/-- The hash functions `X` with `H` in place of SHAKE256 on the inputs $\mu \Vert \mathbf{w}_1$. -/
def patch (H : Str 64 → Str (w1Len p) → Str (p.lambda / 4)) : Xof where
  H x i := if h : x.length = 64 + w1Len p then
      (H ⟨x.take 64, by simp [h]⟩ ⟨x.drop 64, by simp [h]⟩).1.getD i 0 else X.H x i
  G := X.G

/-- The format `stock` on strings of the right lengths. Challenges are the values that SampleInBall takes. -/
def stockFin (pk : Bytes) : Format (Str (w1Len p)) (Str (p.lambda / 4))
    (Set.range fun y : Str (p.lambda / 4) => sampleInBall p X b y.1) Bytes where
  chal y := ⟨_, y, rfl⟩
  commit c rest := ((stock p X b pk).commit c.1 rest).bind fun w => if h : w.length = w1Len p then some ⟨w, h⟩ else none

/-- **The standard has the finite format.** With the table `H` as its challenge hash, Algorithm 8 accepts a signature on `μ`
exactly when it is valid in `stockFin` on the row `H μ`. So a win of the birthday forger is a signature that it accepts. -/
def HasFiniteFormat : Prop :=
  ∀ (p : Params) (X : Xof) (b : Bound) (pk rest : Bytes) (H : Str 64 → Str (w1Len p) → Str (p.lambda / 4))
    (mu : Str 64) (ct : Str (p.lambda / 4)), p.lambda / 4 ≠ 64 + w1Len p →
    (verifyMu p (patch p X H) b pk mu.1 (ct.1 ++ rest) = some true ↔
      (stockFin p X b pk).Valid (H mu) (some (ct, rest)))

end LowerBounds.Rounds
