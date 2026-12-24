import Graupel.Statement.Table
import Graupel.Statement.Sampler
/-! # Graupel: the random oracles, the dealer and the homomorphic evaluator

The dealer makes the key, the public table of ciphertexts and the parties' shares. The evaluator is the code that each
party runs on the table. The statement takes it as a black box that meets one hypothesis, Evaluator.Correct.

The hypothesis speaks of blocks that pass, and it does not ask that any block passes. An evaluator that passes no block
meets it with ε = 0, and the scheme then never signs. The claims on delivery bound the rate of signing from below under
two more hypotheses: the evaluator seldom refuses a block, and all builds form the same ciphertexts, with the
specification's products (Evaluator.Alike). An evaluator may be any function, and no claim counts its time.

The dealer draws once from exact distributions, in which the key test and the cut on Γ are conditions. The reference
dealer of the specification derives all its values from one seed (ρ and s through H, the others through G), draws from
table samplers, and draws again when sk, ok, a lock secret or an error fails its bound. These steps are not modelled
here, and the bound has no term for them. Graupel/KeySeed prices the seed of ρ and s. -/
noncomputable section
namespace Graupel
open Classical Finset Common

/-- A digest of 64 bytes. -/
abbrev Digest := Dig
/-- A batch has at most eight blocks of seven attempts. Attempt a lies in block a / 7 at position a mod 7. -/
abbrev Attempt := Fin 56
def Attempt.position (a : Attempt) : Fin 7 := .ofNat 7 a
/-- A list with an entry for some parties or attempts. -/
abbrev ByParty (β : Type) := Party → Option β
abbrev ByAttempt (β : Type) := Attempt → Option β
/-- The 48 random bytes that open a commitment. -/
abbrev Opener := Seed
/-- The moduli in which v, the lock and z are opened. -/
abbrev ValueShare := ZMod (2 ^ 8 * P4)
abbrev LockShare := LockPlace → ZMod (2 ^ 11)
abbrev ResponseShare := Vec 5 (ZMod (2 ^ 8 * q))

/-! ## Random oracles -/
/-- The inputs of the random oracles. H is the hash of FIPS 204, and each other line is a separate domain. -/
inductive Oracle
  | H (x : Bytes)
  | expandA (ρ : Key)
  | halvesSk (seed : Key)
  | halvesOk (seed : Key)
  | coinCommit (tid : Digest) (i : Party) (r : Opener)
  | coin (tid : Digest) (commitments : ByParty Digest) (pieces : List Digest)
  | blockId (coin : Digest) (b : Fin 8)
  | streams (id : Seed)
  | wCommit (rid : Digest) (a : Attempt) (i : Party) (r : Opener)
  | gate (view : Digest) (i : Party) (κ : Key) (a : Attempt)
  | lockMatrix (rid : Digest) (a : Attempt) (ctilde : Seed) (tag : LockTag)
  | zMask (rid : Digest) (a : Attempt) (i : Party) (uk : Key)
/-- A commitment oracle gives the commitment and a stream. -/
abbrev Oracle.Ans : Oracle → Type
  | H _ => Out | expandA _ => Mat | halvesSk _ => rowsSk.R | halvesOk _ => rowsOk.R
  | coinCommit .. => Digest × Digest | coin .. => Digest | blockId .. => Seed | streams _ => Streams
  | wCommit .. => Digest × Rounded | gate .. => Opener | lockMatrix .. => LockMatrix | zMask .. => ResponseShare
/-- Each answer is uniform. -/
def Oracle.dist : (z : Oracle) → PMF z.Ans
  | H _ | expandA _ | halvesSk _ | halvesOk _ | coinCommit .. | coin .. | blockId .. | streams _ | wCommit ..
  | gate .. | lockMatrix .. | zMask .. => unif _

/-! ## The dealer -/
/-- What the dealer publishes: the seed of A, the whole vector t, the seed of the table and the halves c0 of all rows. -/
structure Published where
  (ρ : Key) (t : Vec 6 Fq) (seed : Key) (bodiesSk : rowsSk.R) (bodiesOk : rowsOk.R)
/-- The public data, with A and the uniform halves c1 that the oracles expand from the seeds. -/
structure Table extends Published where
  (A : Mat) (halvesSk : rowsSk.R) (halvesOk : rowsOk.R)
def Table.pk (T : Table) : PK := ⟨T.ρ, T.A, high T.t⟩
/-- The table with all secrets: the signing key s, the rounded autocorrelation, the five lock secrets, the evaluation
key sk (with the noise of the seed rows) and the opening key ok. -/
structure Keys where
  (table : Table) (s : Pair) (Γ : Gamma) (g : Fin 5 → LockSecret) (sk : rowsSk.Sec) (ok : rowsOk.Sec)
def keyGen : Prog Oracle Oracle.Ans Keys := do
  let ρ ← sample (unif Key); let seed ← sample (unif Key)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩
/-- The distribution of the dealer's output. -/
def keyGenDist : PMF Keys := lazy Oracle.dist keyGen fun _ => none

/-! ## Ciphertexts under the opening key -/
/-- A pair (c0, c1), whose phase is c0 + c1 ok. A phase is read as a vector of fractions of Q. -/
abbrev Ciphertext := RQ × RQ
def phase (ok : rowsOk.Sec) (ct : Ciphertext) : RQ := ct.1 + ct.2 * ringElement ok
/-- The encryption of c s1 / q: the challenge times the table's row on s1. -/
def Table.ctResponse (T : Table) (c : Challenge) : Ciphertext :=
  (challengeElement c * T.bodiesOk.2.1, challengeElement c * T.halvesOk.2.1)
/-- Subtracts v' / P ^ 4 from the phase. -/
def minusValue (ct : Ciphertext) (v' : Fin P4) : Ciphertext := (ct.1 + ((2 * Q * ((P4 - v') % P4) + P4) / (2 * P4) : ℕ), ct.2)
/-- Multiplies the phase by lock secret k, with the table's four GSW rows for it. -/
def Table.timesLockSecret (T : Table) (k : Fin 5) (ct : Ciphertext) : Ciphertext :=
  let y := gswProduct T.bodiesOk T.halvesOk k (coefficients ct.1, coefficients ct.2)
  (coefficients.symm y.1, coefficients.symm y.2)

/-! ## The evaluator -/
/-- The public code that a party runs. eval makes a block of ciphertexts and noise bounds from the table and the block's
streams, and passes tests the bounds. ctNonce gives the eight ciphertexts that hold the nonces, ctValue the encryption
of v for a position and a challenge, and ctReject the encryption of 1 - b for a position and a range of v.

Builds may differ in three functions. valueAt i and rejectAt i are these two encryptions as the build of party i forms
them, and switch i is its product with a lock secret. The parties run these three. The defaults are ctValue, ctReject and
the specification's product, and the first two bind the parties through Alike alone. Each of the three is
one fixed function, so a build that is updated or draws coins lies outside the model. The premise leaves the products two
to three bits of room for another rounding. Its caps on the errors that the last stage of the circuit adds to the two
encryptions lie within about 1% of their worst case under rounding to the nearest value. scaled k m x is the integer that the sampler reads for 2 ^ k m x / Q, which may be off by 2 and
by multiples of 2 ^ k m. -/
structure Evaluator where
  Block : Type
  eval : Table → Streams → Block
  passes : Block → Prop
  ctNonce : Block → Fin 8 → Ciphertext
  ctValue : Table → Block → Fin 7 → Challenge → Ciphertext
  ctReject : Table → Block → Fin 7 → Fin 32 → Ciphertext
  valueAt : Party → Table → Block → Fin 7 → Challenge → Ciphertext := fun _ => ctValue
  rejectAt : Party → Table → Block → Fin 7 → Fin 32 → Ciphertext := fun _ => ctReject
  switch : Party → Table → Fin 5 → Ciphertext → Ciphertext := fun _ => Table.timesLockSecret
  scaled : ℕ → ℕ → ZQ → ℤ
  scaled_near : ∀ k m x, ∃ j : ℤ, |(scaled k m x : ℝ) - 2 ^ k * (m * (x.val / Q + j))| ≤ 2
/-- What lock secret j multiplies at party i, for the reported value v': the encryption of v - v' for j < 4, and that of
1 - b. -/
def Evaluator.lockInput (E : Evaluator) (i : Party) (T : Table) (b : E.Block) (k : Fin 7) (c : Challenge) (v' : Fin P4)
    (j : Fin 5) : Ciphertext := if j = 4 then E.rejectAt i T b k (rangeOf v') else minusValue (E.valueAt i T b k c) v'
/-- On each block that passes, the phases hold the plaintexts that the generator and the rejection test give in the
clear, up to small errors, in each party's build. The phase of each party's product with a lock secret lies within 2 ^ (-107) of that of the
specification's product, in Euclidean norm as a fraction of Q. The ciphertexts themselves need not be near. On keys whose
lock rows have short errors, the specification's product is itself within 2 ^ (-110.09) of the true one. -/
structure Evaluator.Right (E : Evaluator) (κ : Keys) : Prop where
  nonce : ∀ α k, E.passes (E.eval κ.table α) → let x := scaledNonce (nonce (generate (seedOf κ.sk) α) k)
    Within (readNonce k fun j => phase κ.ok (E.ctNonce (E.eval κ.table α) j)) (Fin.append x.1 x.2 · / q) (2 ^ (-121.5 : ℝ))
  test : ∀ α k c i, E.passes (E.eval κ.table α) → GoodChallenge c →
    let r := rejectionTest (generate (seedOf κ.sk) α) k c κ.s κ.Γ
    HoldsConstant (phase κ.ok (E.valueAt i κ.table (E.eval κ.table α) k c)) (r.1.val / P4)
      (2 ^ (-101.49 : ℝ) - 1 / Q) (2 ^ (-118.55 : ℝ)) ∧
    ∀ j, HoldsConstant (phase κ.ok (E.rejectAt i κ.table (E.eval κ.table α) k j)) ((if r.2 j then 0 else 1) / P)
      (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ))
  product : ∀ α k c v' i j, E.passes (E.eval κ.table α) → GoodChallenge c →
    let ct := E.lockInput i κ.table (E.eval κ.table α) k c v' j
    Within (coefficients (phase κ.ok (E.switch i κ.table j ct) - phase κ.ok (κ.table.timesLockSecret j ct))) 0 (2 ^ (-107 : ℝ))
/-- The evaluator is right for all keys but a set of chance ε. This is the one premise of the claims on forgery that
names no problem. An evaluator that passes no block meets it at ε = 0. -/
def Evaluator.Correct (E : Evaluator) (ε : ℝ) : Prop :=
  keyGenDist.toOuterMeasure {κ | ¬ E.Right κ} ≤ .ofReal ε
/-- The builds of all 128 machines form ctValue, ctReject and the specification's products, on each input.
The claims on delivery ask for this, and those on forgery do not. Builds that agree on another product do not meet it. -/
structure Evaluator.Alike (E : Evaluator) : Prop where
  (value : ∀ i, E.valueAt i = E.ctValue) (reject : ∀ i, E.rejectAt i = E.ctReject) (switch : ∀ i, E.switch i = Table.timesLockSecret)
end Graupel
