import Graupel.Acyclic.Statement.Table
import Graupel.Statement.Setup
/-! # Graupel with no key cycle: the random oracles, the dealer and the evaluator

This file is Graupel/Statement/Setup on the table of the list. The oracles for the halves c1 give values in the rings
of the list's rows, the dealer draws 39 large keys and 48 seed values, and the condition on the evaluator (Evaluator.Right) reads the block in the clear on 48
seeds. Its table of phases and errors is that of Graupel. It is the form for the list of what Hypothesis E of proofs/graupel.md asks outside the bad keys.

The dealer draws each value once from its exact distribution, and no claim on this form treats a signing key from a seed. Its tests and redraws other than
the key test on the signing key, its streams
and samplers, and the digest of the list at the end of the table are not modelled. One call of an oracle gives the halves
of all rows under the large keys, and one those of all rows under ok, so names of rows are distinct by construction. The condition speaks of blocks that pass,
and an evaluator that passes no block meets it on each key. An evaluator may be any
function, and no claim counts its time. The file holds definitions, and no theorem takes or shows this condition. -/
noncomputable section
namespace Graupel.Acyclic
open Classical Finset Common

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
/-- The table with all secrets: the signing key s, the rounded autocorrelation, the five lock secrets, the large keys
with the values of the seed rows (sk) and the opening key ok. -/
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
/-- Multiplies the phase by lock secret k, with the table's four GSW rows for it. -/
def Table.timesLockSecret (T : Table) (k : Fin 5) (ct : Ciphertext) : Ciphertext :=
  let y := gswProduct T.bodiesOk T.halvesOk k (coefficients ct.1, coefficients ct.2)
  (coefficients.symm y.1, coefficients.symm y.2)

/-! ## The evaluator -/
/-- The public code that a party runs, with the fields of Graupel.Evaluator. eval makes a block from the table and the
block's streams, and passes tests its noise bounds. The builds of two parties may differ in valueAt, rejectAt and switch. -/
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
/-- On each block that passes, the phases hold the plaintexts that the generator on 48 seeds and the rejection test give
in the clear, up to the errors of Graupel.Evaluator.Right, in each party's build. -/
structure Evaluator.Right (E : Evaluator) (κ : Keys) : Prop where
  nonce : ∀ α k, E.passes (E.eval κ.table α) → let x := scaledNonce (nonce (generate (seedOf κ.sk.2) α) k)
    Within (readNonce k fun j => phase κ.ok (E.ctNonce (E.eval κ.table α) j)) (Fin.append x.1 x.2 · / q) (2 ^ (-121.5 : ℝ))
  test : ∀ α k c i, E.passes (E.eval κ.table α) → GoodChallenge c →
    let r := rejectionTest (generate (seedOf κ.sk.2) α) k c κ.s κ.Γ
    HoldsConstant (phase κ.ok (E.valueAt i κ.table (E.eval κ.table α) k c)) (r.1.val / P4)
      (2 ^ (-101.49 : ℝ) - 1 / Q) (2 ^ (-118.55 : ℝ)) ∧
    ∀ j, HoldsConstant (phase κ.ok (E.rejectAt i κ.table (E.eval κ.table α) k j)) ((if r.2 j then 0 else 1) / P)
      (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ))
  product : ∀ α k c v' i j, E.passes (E.eval κ.table α) → GoodChallenge c →
    let ct := E.lockInput i κ.table (E.eval κ.table α) k c v' j
    Within (coefficients (phase κ.ok (E.switch i κ.table j ct) - phase κ.ok (κ.table.timesLockSecret j ct))) 0 (2 ^ (-107 : ℝ))
end Graupel.Acyclic
