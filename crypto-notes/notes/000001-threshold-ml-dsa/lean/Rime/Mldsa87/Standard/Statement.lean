import Rime.Mldsa87.Model.Protocol
import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Fips204.Statement.Model
import Fips204.Witness.Vectors
/-! # Rime at ML-DSA-87: the games' verifier beside FIPS 204 on bytes, and Combine

The games of Rime at ML-DSA-87 judge a signature by pointOf, which decodes the bytes, runs the verifier of
Rime.Mldsa87.Model.Verifier and returns the challenge input μ ‖ w1Encode(w₁). This file compares pointOf with the model
of FIPS 204 on bytes (Fips204.Statement.Algorithms), on one pair of hash functions at a time. Agrees does so for
Verify_internal and the key that given bytes stand for. Matrix, Full and Back tie this key to a key of the games on both
hashes (Wide.both), whose matrix comes from their own ExpandA on streams of 448 triples of bytes. Verifies joins these
for the outer Verify, the case that the games use, and Sound is its direction from the standard to the games. Combines,
Complete and Accepted say that Combine returns exactly the signatures that the games' verifier accepts with at most 75
hints, and that the standard accepts them.

*Where the claims are silent.* Agrees, Verifies and Accepted are silent where SampleInBall reads more than 256 bytes.
There the games keep a challenge with fewer than 60 nonzero coefficients, and the standard reads on or stops. So on some
tables Combine returns a signature that verifies in the games alone (Light). Fips204.BallExact and Fips204.Rare bound the
chance of this case by 2^-331 for one commitment hash on uniform bytes. The tie of the matrices holds at a bound of at
most 448 turns of RejNTTPoly. On a stream with fewer than 256 usable triples the games fill in zeros, the standard stops
at such a bound (Full), and it may give another matrix at a larger bound (Apart). Wide.Facts bounds the chance of such a
stream by 2^-1400. In these two cases a verifier with a bound above 256 bytes or 448 turns may accept a string that the
games refuse, and no claim excludes it. Elsewhere it gives the same answer, by Fips204.Checks and Fips204.Monotone. In
the games on typed oracles the matrix is one uniform answer, and no claim here speaks of it.

*Not claimed.* No game on the standard's verifier is stated, so no claim carries a bound on forgery over to it. No game
or signer at this parameter set calls Combine, and no claim here ties μ, w₁ and z to the values of a session. So no claim
here says that an honest session reaches a signature, or how often Combine returns one. HashML-DSA and an external μ are
not covered. -/
noncomputable section
namespace Rime.Mldsa87.Standard
open Classical Finset Common
open Fips204 (Xof Bound Rq ml87 toVec intt pkDecode verifyInternal sigEncode integerToBytes)

/-! ## The verifier -/

/-- The games' form of the public key with the bytes pk, where B is the transform of its matrix. -/
def keyOf (pk : Bytes) (B : Vector (Vector Rq 7) 8) : PK :=
  ⟨fun i => pk.getD i 0, fun r s k => (intt B[r][s])[k], fun i => .ofNat 1024 (toVec (pkDecode ml87 pk).2 i).toNat⟩
/-- The key has 2,592 bytes, ExpandA gives the transform B within its bound, and SampleInBall on ct ends within 256
bytes. -/
def Ends (X : Xof) (b : Bound) (pk : Bytes) (B : Vector (Vector Rq 7) 8) (ct : Bytes) : Prop :=
  b.ball ≤ 256 ∧ pk.length = 2592 ∧ B ∈ Fips204.expandA ml87 X b (pkDecode ml87 pk).1 ∧
    (Fips204.sampleInBall ml87 X b ct).isSome
/-- pointOf returns the challenge input x, where the hash answers each call with the first 256 bytes of H. -/
def Returns (X : Xof) (k : PK) (msg sig x : Bytes) : Prop :=
  fixed X.out (pointOf (call : Bytes → P Out) k msg sig) = PMF.pure (some x)
/-- Verify_internal accepts the bytes sig exactly when pointOf returns a challenge input. This input begins with the
standard's μ, and its hash is the commitment hash of sig. -/
def Agrees : Prop := ∀ X b pk B msg sig, Ends X b pk B (Fips204.sigDecode ml87 sig).1 →
  (verifyInternal ml87 X b pk msg sig = some true ↔ ∃ x, Returns X (keyOf pk B) msg sig x) ∧
  ∀ x, Returns X (keyOf pk B) msg sig x → x.take 64 = X.h (X.h pk 64 ++ msg) 64 ∧ X.h x 64 = sig.take 64
/-- Each signature that Verify_internal accepts, at a bound of at most 256 bytes on SampleInBall, meets the premise of
Agrees. -/
def Covers : Prop := ∀ X (b : Bound) pk msg sig, b.ball ≤ 256 → verifyInternal ml87 X b pk msg sig = some true →
  ∃ B, Ends X b pk B (Fips204.sigDecode ml87 sig).1

/-! ## The key -/

/-- The first 1,344 bytes of G at the input of ExpandA for the seed, row and column p. -/
def streamAt (X : Xof) (p : Wide.Spot) : Wide.Stream :=
  fun i => X.G (List.ofFn p.1 ++ integerToBytes p.2.2 1 ++ integerToBytes p.2.1 1) i
/-- The matrix of k is the one that the games on both hashes compute from the seed of k. -/
def Expanded (X : Xof) (k : PK) : Prop :=
  fixed (V := fun _ => Wide.Stream) (streamAt X) (Wide.expandA call k.rho) = PMF.pure k.A
/-- At a bound of at most 448 turns, the matrix that ExpandA of the standard gives is the games' matrix. -/
def Matrix : Prop := ∀ X (b : Bound) pk B, b.ntt ≤ 448 → pk.length = 2592 →
  B ∈ Fips204.expandA ml87 X b (pkDecode ml87 pk).1 → Expanded X (keyOf pk B)
/-- At 448 turns, ExpandA of the standard ends exactly when each of the 56 streams has 256 usable triples. -/
def Full : Prop := ∀ X (b : Bound) (rho : Key), b.ntt = 448 →
  ((Fips204.expandA ml87 X b (List.ofFn rho)).isSome ↔ ∀ r s, 256 ≤ (Wide.taken (streamAt X (rho, r, s))).length)
/-- The bytes of a key of the games have the standard's length and stand for this key. -/
def Back : Prop := ∀ X (b : Bound) k B, Expanded X k → b.ntt ≤ 448 → B ∈ Fips204.expandA ml87 X b (List.ofFn k.rho) →
  k.encode.length = 2592 ∧ keyOf k.encode B = k
/-- Under the bytes of a key k of the games, the outer Verify accepts sig on the message M and the context ctx exactly
when ctx has under 256 bytes and pointOf returns a challenge input on the formatted message. These are the first two
tests of verdict. -/
def Verifies : Prop := ∀ X (b : Bound) k B ctx M sig, Expanded X k → b.ntt ≤ 448 →
  Ends X b k.encode B (Fips204.sigDecode ml87 sig).1 →
  (Fips204.verify ml87 X b k.encode M sig ctx = some (some true) ↔ ctx.length < 256 ∧ ∃ x, Returns X k (format ctx M) sig x)
/-- Each signature that the outer Verify accepts at bounds of at most 256 bytes and 448 turns passes these two tests. No
premise says that the samplers end. -/
def Sound : Prop := ∀ X (b : Bound) k ctx M sig, Expanded X k → b.ntt ≤ 448 → b.ball ≤ 256 →
  Fips204.verify ml87 X b k.encode M sig ctx = some (some true) → ctx.length < 256 ∧ ∃ x, Returns X k (format ctx M) sig x

/-! ## Combine -/

/-- A flat vector as a vector of polynomials. -/
def ofVec {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n :=
  .ofFn fun i => .ofFn fun j => v (finProdFinEquiv (i, j))
/-- The bytes of a signature, by sigEncode of FIPS 204. -/
def encode (s : Sig) : Bytes := sigEncode ml87 s.ct (ofVec (centred s.z)) (ofVec s.h)
/-- Combine returns s for the response z under the matrix A and the key t, at the commitment hash and the challenge that
the table g of the hash gives for the formatted message msg and the high bits w1. The challenge may have fewer than 60
nonzero coefficients here. -/
def Combined (g : Bytes → Out) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 8 Fq) (msg : Bytes) (w1 : Vec 8 (ZMod 16))
    (z : Vec 7 Fq) (mu : Bytes) (s : Sig) : Prop :=
  mu = take 64 (g (take 64 (g (PK.encode ⟨rho, A, high t⟩)) ++ msg)) ∧
    let ct := take 64 (g (mu ++ w1Encode w1)); combine A t w1 ct (sampleInBall (g ct)) z = some s
/-- On each table of the hash, a signature that Combine returns verifies in the games with at most 75 hints. Its bytes
decode to it, and their challenge input is μ ‖ w1Encode(w₁). -/
def Combines : Prop := ∀ g rho A t msg w1 z mu s, Combined g rho A t msg w1 z mu s →
  fixed g (verify (call : Bytes → P Out) ⟨rho, A, high t⟩ msg s) = PMF.pure True ∧ #{p | s.h p} ≤ 75 ∧
  Strong.sigDecode (encode s) = some s ∧
  fixed g (pointOf (call : Bytes → P Out) ⟨rho, A, high t⟩ msg (encode s)) = PMF.pure (some (mu ++ w1Encode w1))
/-- Combine drops no valid signature. If s verifies in the games with at most 75 hints, Combine returns s on its own
response and on the high bits that the verifier recomputes. -/
def Complete : Prop := ∀ g rho A t msg (s : Sig) mu w1 c,
  fixed g (recompute (call : Bytes → P Out) ⟨rho, A, high t⟩ msg s) = PMF.pure (mu, w1, c) →
  fixed g (verify (call : Bytes → P Out) ⟨rho, A, high t⟩ msg s) = PMF.pure True → #{p | s.h p} ≤ 75 →
  Combined g rho A t msg w1 s.z mu s
/-- Verify_internal accepts the bytes of a signature that Combine returns, under the bytes pk of the key. -/
def Accepted : Prop := ∀ (X : Xof) b pk B rho A t msg w1 z mu s, Combined X.out rho A t msg w1 z mu s →
  keyOf pk B = ⟨rho, A, high t⟩ → Ends X b pk B s.ct → verifyInternal ml87 X b pk msg (encode s) = some true

/-! ## A witness and two controls -/

/-- At SHAKE256 and SHAKE128 and the least bounds of the standard, take the key, context, message and signature of a case
that NIST published. The key is one of the games, Combine returns this signature on its own response, the premises of
Accepted and Verifies hold, and the outer Verify accepts. -/
def Met : Prop := let v := Fips204.Witness.verify87
  ∃ B rho A t w1 z mu s, Combined Fips204.real.out rho A t (format v.ctx v.msg) w1 z mu s ∧ encode s = v.sig ∧
    keyOf v.pk B = ⟨rho, A, high t⟩ ∧ PK.encode ⟨rho, A, high t⟩ = v.pk ∧ Expanded Fips204.real ⟨rho, A, high t⟩ ∧
    Ends Fips204.real .least v.pk B s.ct ∧ (Fips204.sigDecode ml87 v.sig).1 = s.ct ∧
    Fips204.verify ml87 Fips204.real .least v.pk v.msg v.sig v.ctx = some (some true)
/-- On some table, Combine returns a signature that Verify_internal accepts at no bound and under no key. -/
def Light : Prop := ∃ (X : Xof) (rho : Fin 32 → Fin 256) (msg mu : Bytes) (s : Sig), Combined X.out rho 0 0 msg 0 0 mu s ∧
  ∀ b pk, verifyInternal ml87 X b pk msg (encode s) ≠ some true
/-- At some bound above 448 turns, Ends holds and the two matrices differ. -/
def Apart : Prop := ∃ X b pk B ct, Ends X b pk B ct ∧ ¬ Expanded X (keyOf pk B)
def Claim : Prop := (Agrees ∧ Covers) ∧ (Matrix ∧ Full ∧ Back ∧ Verifies ∧ Sound) ∧ (Combines ∧ Complete ∧ Accepted) ∧
  Met ∧ Light ∧ Apart
end Rime.Mldsa87.Standard
