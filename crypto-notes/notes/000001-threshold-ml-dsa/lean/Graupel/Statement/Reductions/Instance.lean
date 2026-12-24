import Graupel.Statement.Reductions.LockRows
import Graupel.Statement.Reductions.PhaseShares
/-! # Graupel's reductions: the interfaces at the real parameters

The file fills the interface `Engine` with the functions of the scheme in the clear, states the evaluator in the terms
of the layers (`Host`), and gives the parties' setting on the ring of the opening key (`setup`).
`Graupel.Statement.Reductions.Thin` makes these from the evaluator and the committee of the claim. -/
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Two.Actual
open Classical Finset Function
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up (Table modulus)
open Graupel.Proof.Two.Up (Setup)
open Graupel (RQ)

/-- The interface filled with the real generator, nonce, rejection test and rows of the table. The band `Z` and its
damping `dS` give the simulator's distribution of v and its rate of acceptance, and the claims put `lowBand` and
`bandDamping` there, which gives `valueDistribution` and `acceptRate`. -/
def engine {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) : Engine where
  Val := ℤ × ℤ
  maps := stepMaps
  inputs := residues
  nonce := nonce
  gate := rejectionTest
  centre := gammaCentre
  P0 := bandDistribution Z dS
  g l := TestPlan.acceptedMass signingPlan noiseChance l / bandDensity signingPlan Z dS l
  main := rowsSk
  sub := rowsOk
  key := seedOf
  pay := payloadSk
  feed := payloadOkKey
  plain := payloadOkLock
  moved := payloadOkMoved
  locks := Rows.locks
  switch := gswProduct
/-- The evaluator as the layers read it. `eval` makes a block of ciphertexts and `passes` tests it. `xs` gives the eight
ciphertexts that hold the nonces, `ctL` the encryption of v and `ctB` that of 1 - b. `cut d m x` gives a real centre
with the integer that the sampler `d` reads for it, and `aims` says that, for the modulus m of each step, the centre
divided by m is x / Q modulo 1. `ownL j`, `ownB j` and `mul j` are the two encryptions and the product with a lock secret
as party `j` forms them. -/
structure Host (E : Engine) where
  (Block : Type) (eval : Table E → Streams → Block) (passes : Block → Prop) (xs : Block → Fin 8 → RQ × RQ)
  (ctL : Table E → Block → Fin 7 → Challenge → RQ × RQ) (ctB : Table E → Block → Fin 7 → Fin 32 → RQ × RQ)
  (cut : (d : NoiseDraw) → ℕ → ZQ → tableSampler.W d) (aims : ∀ d k x, EqModOne x ((cut d (modulus k) x).1.1 / modulus k))
  (ownL : Party → Table E → Block → Fin 7 → Challenge → RQ × RQ) (ownB : Party → Table E → Block → Fin 7 → Fin 32 → RQ × RQ)
  (mul : Party → Table E → Fin 5 → RQ × RQ → RQ × RQ)
variable {K : ℕ} {Z : Band K} {dS : Fin K → ℂ}
/-- The halves (c0, c1) of the row that encrypts s₁ under ok. -/
def keyRow (T : Table (engine Z dS)) : RQ × RQ := (T.sub.2.1, T.a'.2.1)
/-- The halves (c0, c1) of the encryption of zero number `r`. -/
def zeroRow (T : Table (engine Z dS)) (r : Fin 3) : RQ × RQ := (zeroRows T.sub r, zeroRows T.a' r)
/-- The parties' setting: the threshold `t`, `n` parties, the corrupt set `bad`, the ring of ok modulo Q with its
coefficients, the evaluator `H`, the read-out of the nonce, and the encryption of c s₁ / q as the challenge times the
key row. -/
def setup (H : Host (engine Z dS)) (t n : ℕ) (bad : Finset Party) : Setup (engine Z dS) where
  t := t
  n := n
  bad := bad
  R := RQ
  Block := H.Block
  coef := coefficients
  secret := ringElement
  eval := H.eval
  passes := H.passes
  xs := H.xs
  readOut := readNonce
  ctL := H.ownL
  ctB := H.ownB
  ctZ T c := (challengeElement c * (keyRow T).1, challengeElement c * (keyRow T).2)
  cut := H.cut
  mul := H.mul
end Graupel.Proof.Two.Actual
