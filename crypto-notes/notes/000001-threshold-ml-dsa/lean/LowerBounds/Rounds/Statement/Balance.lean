import LowerBounds.Rounds.Statement.Verifier
import Fips204.Statement.Samplers
/-! # SampleInBall is balanced when SHAKE256 is a random oracle

The birthday search of `Statement/Search` asks that a uniform hash value name each challenge with a chance between `lo`
and `hi`. For the verifier of FIPS 204 this is a fact about SHAKE256 on the 48-byte hash values $\tilde{c}$ of ML-DSA-65,
from which SampleInBall reads its stream. Here each hash value's stream is one row of a table `G`, with `n` uniform
bytes in each row, and the fact holds for all tables but a share $2^{-1000}$.

A hash value whose stream runs out before SampleInBall is done gives no challenge, and the standard's verifier rejects
every signature with it. At the least bound of Appendix C, 221 bytes, some $2^{43}$ of the $2^{384}$ hash values run out
on a typical table. Counted as a challenge of its own, this failure would have a negligible chance, and no format that
holds it is balanced. The format `ballFmt` therefore sends such a hash value to a fixed challenge `c₀`. The ties at the
end say that `ballFmt` and the standard's verifier agree wherever the stream suffices, and `RunsOut` bounds the chance
that it does not. -/
noncomputable section
namespace LowerBounds.Rounds
open Common Fips204 LowerBounds.Oracle
attribute [local irreducible] challenges

/-- The hash functions `X`, except that each 48-byte input is answered by its row of the table `G`, and by zeros after
the row's `n` bytes. The 48-byte inputs are the hash values from which SampleInBall reads its stream. -/
def withStream {n : ℕ} (X : Xof) (G : Str 48 → Fin n → Fin 256) : Xof where
  H x i := if h : x.length = 48 then stream (G ⟨x, h⟩) i else X.H x i
  G := X.G

/-- The challenges of ML-DSA-65 as a type: the polynomials with 49 coefficients $\pm 1$ and all others 0. -/
abbrev Chal := {c : Fin 256 → ℤ // c ∈ challenges 49}

/-- The challenge of a hash value, or `c₀` if SampleInBall runs out of its stream. -/
def chalOf (X : Xof) (b : Bound) (c₀ : Chal) (y : Str 48) : Chal :=
  match sampleInBall ml65 X b y.1 with
  | some c => @dite _ (c.get ∈ challenges 49) (Classical.propDecidable _) (fun h => ⟨c.get, h⟩) fun _ => c₀
  | none => c₀

/-- The verifier of ML-DSA-65 under the key `pk` as a `Format` with no failed challenge. A hash value names its challenge
by `chalOf`, and the commitment is recomputed from challenge and response by the lines of Algorithm 8, as in `stock`. -/
def ballFmt (X : Xof) (b : Bound) (c₀ : Chal) (pk : Bytes) : Format (Str (w1Len ml65)) (Str 48) Chal Bytes where
  chal := chalOf X b c₀
  commit c rest := ((stock ml65 X b pk).commit (some (Vector.ofFn c.1)) rest).bind fun w =>
    if h : w.length = w1Len ml65 then some ⟨w, h⟩ else none

/-- **Balance.** Let SampleInBall read at most `b.ball` bytes, with $221 \le$ `b.ball` $\le n$: the least bound of
Appendix C, or more. For all tables `G` but a share $2^{-1000}$, each challenge is named by a share between $0.999/B$
and $1.001/B$ of the hash values, where $B$ is the number of challenges. -/
def Balance : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal) (pk : Bytes), 221 ≤ b.ball → b.ball ≤ n →
    1 - 1 / 2 ^ 1000 ≤ pr fun G : Str 48 → Fin n → Fin 256 =>
      (ballFmt (withStream X G) b c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)

/-- **A stream runs out rarely.** For each hash value, SampleInBall runs out of its row with chance at most
$2^{-340}$ over the table. -/
def RunsOut : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (y : Str 48), 221 ≤ b.ball → b.ball ≤ n →
    pr (fun G : Str 48 → Fin n → Fin 256 => sampleInBall ml65 (withStream X G) b y.1 = none) ≤ 1 / 2 ^ 340

/-- **The formats agree where the stream suffices.** Take the hash functions with the table `H` on the points
$\mu \Vert \mathbf{w}_1$ and the table `G` on the streams. If Algorithm 8 accepts a signature on `μ`, it is valid in
`ballFmt` on the row `H μ`. If it is valid in `ballFmt`, and SampleInBall does not run out of the stream of its hash
value, Algorithm 8 accepts it. -/
def BallTies : Prop :=
  ∀ (X : Xof) (b : Bound) (n : ℕ) (G : Str 48 → Fin n → Fin 256) (c₀ : Chal) (pk rest : Bytes)
    (H : Str 64 → Str (w1Len ml65) → Str 48) (mu : Str 64) (ct : Str 48),
    (verifyMu ml65 (patch ml65 (withStream X G) H) b pk mu.1 (ct.1 ++ rest) = some true →
      (ballFmt (withStream X G) b c₀ pk).Valid (H mu) (some (ct, rest))) ∧
    ((ballFmt (withStream X G) b c₀ pk).Valid (H mu) (some (ct, rest)) →
      sampleInBall ml65 (withStream X G) b ct.1 ≠ none →
      verifyMu ml65 (patch ml65 (withStream X G) H) b pk mu.1 (ct.1 ++ rest) = some true)

/-- The same for an output that lands at a point, between `stockFin`, the format of `HasFiniteFormat`, and `ballFmt`,
on any hash functions. -/
def LandsTies : Prop :=
  ∀ (X : Xof) (b : Bound) (c₀ : Chal) (pk : Bytes) (R : Str (w1Len ml65) → Str 48) (o : Option (Str 48 × Bytes))
    (w : Str (w1Len ml65)),
    ((stockFin ml65 X b pk).Lands R o w → (ballFmt X b c₀ pk).Lands R o w) ∧
    ((ballFmt X b c₀ pk).Lands R o w → sampleInBall ml65 X b (R w).1 ≠ none → (stockFin ml65 X b pk).Lands R o w)

end LowerBounds.Rounds
