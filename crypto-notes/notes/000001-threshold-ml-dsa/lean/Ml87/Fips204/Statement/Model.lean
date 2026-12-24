import Ml87.Common.MLDSA
import Fips204.Statement.Interface
-- A copy of `Fips204.Statement.Model` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-!
# The standard on bytes beside the algebraic model of the games

The games (Common.MLDSA) read ML-DSA-87 in algebraic form: a public key holds its matrix, a signature is decoded, and an
answer of H holds its first 256 bytes. This file says how bytes of the standard map to those values, and states that the two
verifiers agree.
-/
namespace Fips204

/-- The first 256 bytes of H on y: an answer of the hash in the games. -/
def Xof.out (X : Xof) (y : Bytes) : Common.Out := fun i => X.H y i
/-- A vector of ring elements, held flat as the games hold it: coefficient k of element i at place 256 i + k. -/
def toVec {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) : Common.Vec n α := fun i => v[i.divNat][i.modNat]
/-- The matrix of the games, out of the transform that ExpandA gives. -/
def toMat (A : Vector (Vector Rq 7) 8) : Common.Mat := fun r s k => (intt A[r][s])[k]
/-- The public key of the games that the bytes pk and the expanded matrix A stand for. -/
def toPK (pk : Bytes) (A : Vector (Vector Rq 7) 8) : Common.PK :=
  ⟨fun i => pk.getD i 0, toMat A, fun i => .ofNat 1024 (toVec (pkDecode ml87 pk).2 i).toNat⟩
/-- The decoded signature of the games. -/
def toSig (ct : Bytes) (z : Vector R 7) (h : Vector R2 8) : Common.Sig := ⟨ct, Common.modq (toVec z), toVec h⟩

/-- At ML-DSA-87, where ExpandA and SampleInBall end within their bounds and SampleInBall reads at most 256 bytes, Verify on
bytes accepts exactly when the games' verifier accepts the decoded key and signature with the limit of 75 hints, the hash
answering each call with the first 256 bytes of H. -/
def Agrees : Prop := ∀ X b pk M sig A, b.ball ≤ 256 → pk.length = 2592 → A ∈ expandA ml87 X b (pkDecode ml87 pk).1 →
  (sampleInBall ml87 X b (sigDecode ml87 sig).1).isSome →
  (verifyInternal ml87 X b pk M sig = some true ↔ sig.length = 4627 ∧ ∃ ct z h, sigDecode ml87 sig = (ct, z, some h) ∧
    Common.fixed X.out (Common.accepts (Common.call : Bytes → Common.P Common.Out) 75 (toPK pk A) M (toSig ct z h)) =
      PMF.pure True)

end Fips204
