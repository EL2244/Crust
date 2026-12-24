import Rime.Statement
import Rime.Estimates.Repair.Statement.ForgeryHedged
import Rime.Estimates.Repair.Statement.SolverRows
import Rime.Estimates.Repair.Statement.LateKeys
import Rime.Estimates.Repair.Statement.Slip
import Rime.Estimates.Repair.Proof.Stock.Purpose
import Rime.Estimates.Repair.Proof.Costs.AskSpec
import Rime.Estimates.Proof.GridWit
/-! # Rime with keys from seeds, repair and estimates: the statement

This file states the unforgeability of suites 7 and 11 of specs/rime-variants.md at ML-DSA-65. Both send accept bits
first. All keys of F follow from the seeds of the pieces, so any T other parties can restore a party's seeds on a new
device. In suite 7 a signer also subtracts a noisy estimate from its share, and its checks read the residual. The rows
are those of Model/Rows.lean: the seven of suite 7, up to 7 of 10, and the six of suite 11 with N ≤ 5. The proof on paper
is Theorems V3 (c) and V4 of proofs/rime-variants.md.

The adversary is the network, every coordinator and a set of fewer than T parties that is fixed before the game
starts. Its chance of a forgery is bounded by advantages of named reductions. Read in this order: the game
(Repair/Model/Forgery.lean), the premises, the problems (Statement/Grid.lean, and Rime/Statement/Problems.lean), the
reductions (Repair/Statement/Reductions.lean), and the bounds. The bytes that the game hashes are in
Repair/Proof/HashBytes/Code.lean, and the layers of the reductions lie under Repair/Proof and Proof.

What the bounds assume.
* At the rows of suite 7 the lattice term is grid MLWE, which shows the fractions of a Gaussian secret on the grid 1/64.
  Its deviations are 7.17 and 1.470, and 7.26 and 1.480 at 6 of 9. It is not ML-DSA-65's instance and stands in no
  standard. Its link to MLWE with continuous errors (Lemma E4) is in Lean for Glaze's definition of the problem (Glaze.Game.Decision.Main.link), and no claim carries it to Grid.gm. At the rows of suite 11 the term is
  ML-DSA-65's own MLWE.
* An honest helper serves an honest place only under a key that Request showed for this group and place. This stands
  for check (V19), which no party can test and which carries the whole security of a repair.
* A party is honest only if all its devices are. So a lost seed must be a destroyed seed: if someone reads it, its party
  counts among the corrupt ones from the start, and a repair revokes nothing.
* A flag counts as a release. An attempt is released once each honest signer has set its flag, whether or not a
  response followed. A lone honest signer flags about K/M attempts of a session, in suite 7 from 6 of 10 at 3 of 5 to
  212 of 480 at 7 of 10 (computed), and responds to four at most. No bound uses the cap of four.

Limits of the model.
* SHAKE256 and SHAKE128 are random oracles. ML-DSA-87, ML-KEM-1024 and F are arbitrary fixed functions, whose own hashes
  stay apart from the two oracles. No theorem bounds δ, the failure rate or the spread γ below for the real schemes.
  Fips204.Main.correct shows that a returned signature verifies, but no theorem here takes that code as the identity
  scheme, so this stays a premise.
* Corruption is static. An honest seed serves one group description, fresh bytes are uniform and unseen, and no state
  is copied. Each step runs whole, on typed values, and a failed step gives no reason. Request runs Check, so a Request
  on data that are not yet certified has no move. The option bits of the suite byte have no step.
* No running time is counted, only calls. The reductions draw from exact laws with no sampler, among them 2,816 values
  from the weights of Grid.step, so the term 2^-304 of Theorem V4 in proofs/rime-variants.md is absent. They sort byte strings into uses of
  the hash, and pick a least cover of hidden seeds, by choice on public data.
* Adaptive corruption, bound sessions, wanted or fewer attempts, refusals with reasons, the identity scheme as code,
  other descriptions, the eight rows of suite 11 above five parties, the success of a repair and the rate at which
  honest sessions sign have no claim. Main.lean proves Claim, and Rime/TOPS.txt lists the further theorems. -/
noncomputable section
namespace Rime.Estimates
open Classical Finset Function Common
open Repair.Model (Counts Face Player setting signer both code chance counting)
export Repair.Reductions (Inner direct keyStage repairDistinguisher kemDistinguisher prfDistinguisher mlweDistinguisher
  selfTargetSolver keyOnlyForger msisSolver)
variable {ρ : Row} {W : World ρ.n}

/-! ## The game -/
/-- SHAKE256 on byte strings, and SHAKE128 at the inputs that ExpandA reads, as two random oracles. A call of SHAKE256
shows the adversary the bytes of the model's answer at that input, then zeros. -/
abbrev shakes (w : Encoding.Wire (setting ρ W)) : Face (signer ρ W) := both (code w)
/-- An adversary gets the honest parties' identity keys, calls the two oracles and makes moves. -/
abbrev Adversary (w : Encoding.Wire (setting ρ W)) := Player (shakes w)
/-- The probability that A forges. It hands in recovery data that Check accepts, a context of under 256 bytes, a message,
and a signature that the verifier accepts under their key. This verifier is FIPS 204's where SampleInBall ends within
256 bytes and ExpandA within 8 blocks (Fips204.Main.agrees, and Fips204.Streams.agrees for a copy of the game's ExpandA), and no clause here carries a bound to the standard's. The
weak win asks that no honest party of this group ran Reveal, the approval, on this context and message. The released
win asks that the challenge input is not the pick of a released attempt. The strong win also counts two different signatures on one
challenge input. A win asks that the run kept the counts k. If fewest holds, some honest party made at most Q_g runs of
key generation, and otherwise the party h did. -/
def forgeChance (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (c : Win) (A : Adversary w) : ℝ :=
  chance (shakes w) k fewest c A

/-! ## The premises -/
/-- What each claim takes of the world, the wire and the counts. U is a set of T - 1 parties, and i is the dealer of the
piece that U misses. The bounds hold for each such U. -/
structure Premises (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (w : Encoding.Wire (setting ρ W)) (k : Counts) : Prop where
  /-- The party h is honest. -/
  honest : W.h ∉ W.C
  /-- All corrupt parties lie in U, so there are fewer than T of them. -/
  covers : W.C ⊆ U.1
  /-- The party i is the least party outside U. -/
  deals : dealer U = some i
  /-- A signature that the identity scheme returns verifies. -/
  sound : ∀ seed ctx m rnd s, W.identity.sign (W.identity.gen seed).2 ctx m rnd = some s → W.identity.verify (W.identity.gen seed).1 ctx m s
  /-- Public values have one encoding each, with the lengths of ML-DSA-87 and ML-KEM-1024, under the prefix of accept bits
  first. The suite byte is free. -/
  encodes : Repair.Model.Wired w
  /-- The counts in the world, which the reductions and the bounds read, cover those of the win, with two offers for one. -/
  counts : k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
  /-- There are at most 2^256 runs. -/
  runs : W.qRun ≤ 2 ^ 256
/-- For each key, context and message, the identity signer gives up with a probability of at most δ over rnd. No count reads
acknowledgements, so each forger may ask for up to 2 Q_m + 6 signatures. -/
def GivesUp (W : World ρ.n) (δ : ℝ) : Prop := 0 ≤ δ ∧ Identity.GivesUp W.identity δ
/-- A makes at most qM moves on each path, refused ones too. The hash calls of honest code are paid for by this count. -/
def Moves {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qM : ℕ) : Prop := Sends Sum.isLeft A qM
/-- A makes at most qH calls of the two oracles on each path. -/
def Calls {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qH : ℕ) : Prop := ∀ keys, Law.Calls Sum.isLeft (A keys) qH

/-! ## The problems that Rime/Statement/Problems.lean lacks -/
/-- **The problem that hides the piece.** With Gaussian pieces it is grid MLWE, at the variances that the piece keeps given
the row's estimates, less the variance that the map from the grid adds (Grid.gap). With stock pieces it is ML-DSA-65's own MLWE, and the distinguisher gets the residue 0. -/
def pieceAdv (ρ : Row) (D : Grid.Instance → Closed Bool) : ℝ := match ρ.dist with
  | .gauss v₁ v₂ => Grid.gm (Grid.widths v₁ v₂ ρ.family) D
  | .uniform => mlweAdv Common.Stock.key fun x => D (x.1, 0, x.2)
/-- **MSIS** at the bounds that strong unforgeability of ML-DSA-65 needs (Common.World.msis65). -/
def msisAdv (B : Mat → Prog Bytes (fun _ => Out) (Vec 5 Fq × Vec 6 Fq)) : ℝ := Common.World.rom.msis65 fun a => B a.2

/-! ## The bound with numbers, for classical adversaries

Let ε = ((T + 1) Q_h + 2^e (2 Q_m + 4) + 2^87) / 2^256 for Q_h hash calls and Q_m moves, where e is 37 for N ≤ 5, and 40,
46 and 49 for N = 7, 9 and 10. Within the caps below,

  Pr ≤ Σ_h [ (59 + Q_run / 2^15 + 2.001 D + 1.001 G) ε + ID + REP + Σ_r Run_r ],

  Run_r = (1.001 κ Q_run + 16) ε + Σ CCA + Σ PRF + a MLWE^p + c End + MSIS.

The outer sum is over the honest parties h, each taken in turn as the party with at most Q_g runs, and r ranges over
these runs. D counts new devices and G the messages of helpers. ID is two terms of EUF-CMA for each honest identity key,
plus 2 N ((4 Q_m + 8) δ + (1 + Q_run / 2^22) ε). REP is keys × perKey terms of IND-CCA, where perKey counts the messages
under one key of repair and neither count has a cap. Each stands at up to N decapsulations for each restore, and comes
with the failure rate of the KEM and a multiple of its spread. κ is 1 if T - 1 parties are corrupt, and
N (N + 1) / 2 + 1 otherwise. The exponent p is above 0.9996. The factor a is 1.49 in suite 7 and 1.2 in suite 11, and c is a
for the weak win and 3.8 or 2.94 for the others. End is the smaller of ST^p and NMA^p + MLWE65^p + ε. MSIS counts for the
strong win alone.

The bound passes 1 once ε does, so Q_h and Q_m need no cap. It grows with Q_g Q_run, since guesses of run secrets and
IND-CCA (N² Q_run terms) stand inside the sum over runs, where proofs/rime.md pays them once. At Q_h = 2^128 it
passes 1 within the caps, at Q_g = Q_run = 2^64. The values of its hash terms are no security level. At Q_h = 2^128, Q_m = 2^92 and all counts of runs and
repairs at 2^24 the sum is 2^-76 to 2^-64 with T - 1 corrupt
parties and 2^-73 to 2^-57 with none (computed), where Theorem 1 of proofs/rime.md has 2^-101, with no repair. -/

/-- The unit ε of the terms that count hash calls. -/
def unit (ρ : Row) (qH qM : ℕ) : ℝ :=
  (((ρ.t + 1) * qH + 2 ^ Repair.Closed.honestCalls ρ * (2 * qM + 4) + 2 ^ 87 : ℕ) : ℝ) / 2 ^ 256
/-- The caps: 2^64 sessions and 2^68 commitments under a key, 2^64 runs, fewer than 2^93 offers, and 2^64 new devices,
messages of helpers and restores. -/
structure Capped (W : World ρ.n) (k : Counts) : Prop where
  (sessions : W.qS ≤ 2 ^ 64) (commits : W.qC ≤ 2 ^ 68) (offers : W.qOff ≤ 2 ^ 94) (runs : W.qRun ≤ 2 ^ 64)
  (devices : k.devices ≤ 2 ^ 64) (messages : k.messages ≤ 2 ^ 64) (restores : k.restores ≤ 2 ^ 64)

section
variable (k : Counts) (c : Win) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
/-- End, for run r. The simulator makes at most 512 tries for one attempt. -/
def endTerm (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ := letI := k.caps
  min (stmsisAdv (selfTargetSolver 512 U i r B) ^ power)
    (nmaAdv (keyOnlyForger 512 U i r B) ^ power + stockMlweAdv (keyOnlyForger 512 U i r B) ^ power + ε)
/-- The terms of run r: N² Q_run terms of ML-KEM, one term of F for each honest party, each honest pair and the piece
that U misses, and the lattice terms. -/
def runTerms (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ := letI := k.caps
  (1001 / 1000 * Repair.Closed.hiddenSeeds ρ W * W.qRun + 16) * ε
    + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher c U i r j l B)
    + ∑ κ, prfAdv W.prf (prfDistinguisher c U i r κ B)
    + Repair.Closed.mlweFactor ρ * pieceAdv ρ (mlweDistinguisher 512 c U i r B) ^ power
    + Repair.Closed.endFactor ρ c * endTerm k U i r B ε
    + if c = .strong then msisAdv (msisSolver U i r B) else 0
/-- REP. The KEM fails to decapsulate an honest ciphertext with the probability Slip.fails, and no ciphertext has a
probability above γ under any generated key (Repair/Statement/Slip.lean). -/
def repairTerms (γ : ℝ) (B : Inner ρ W) : ℝ := letI := k.caps
  ∑ l ∈ range k.keys, ∑ j ∈ range k.perKey, (ccaAdv W.kem (repairDistinguisher c l j B) +
    (Repair.Slip.fails W.kem + (ρ.n * k.restores + k.perKey : ℕ) * γ))
/-- The terms for the party h of the world, with id for the identity keys. -/
def partyTerms (γ : ℝ) (B : Inner ρ W) (ε id : ℝ) : ℝ :=
  (59 + W.qRun / 2 ^ 15 + 2001 / 1000 * k.devices + 1001 / 1000 * k.messages) * ε + id + repairTerms k c γ B +
    ∑ r ∈ range W.qG, runTerms k c U i r B ε
/-- ID. The two forgers of each key are in Repair/Statement/IdentityClosed.lean. A forger with no forgery returns the
signature d on a string that is no formatted message. -/
def identityTerms (δ : ℝ) (d : W.identity.Sig) (B : Inner ρ W) (ε : ℝ) (qM : ℕ) : ℝ := letI := k.caps
  ∑ l, (identityAdv W.identity (Repair.Identity.hedgedForger l d B) +
    identityAdv W.identity (Repair.Identity.hedgedForgerHeads l d B)) + 2 * ρ.n * ((4 * qM + 8) * δ + (1 + W.qRun / 2 ^ 22) * ε)
end
/-- The adversary as an adversary of the proof's inner game, in its own world. -/
def own {w : Encoding.Wire (setting ρ W)} (A : Adversary w) : Inner ρ W := direct (Repair.Model.inBoth A)

/-- **Unforgeability with numbers, for classical adversaries**, for the three wins. The first bound is the sum over the
honest parties. The second counts the runs of the fixed honest party h and has no such sum. -/
def Numbers : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) U i w k δ d γ, Premises (W := W) U i w k → Capped W k → GivesUp W δ →
  Repair.Slip.Spread W.kem γ → ∀ c (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True c A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) k c U i γ (Repair.Model.inner h A) ε
      (identityTerms (W := counting W h) k δ d (Repair.Model.inner h A) ε qM) ∧
    forgeChance w k False c A ≤ partyTerms k c U i γ (own A) ε (identityTerms k δ d (own A) ε qM)

/-- The range of p, and the deviations of grid MLWE at the rows of suite 7. -/
def Figures : Prop := (9996 / 10000 ≤ power ∧ power ≤ 1) ∧ Grid.Priced

/-! ## The bound for any gains, and quantum adversaries

As in Rime/Statement.lean, one right side serves classical adversaries, with the gains of Q_h calls, and quantum ones,
with the gains of q calls in superposition, in d layers, beside h classical calls. It nests the terms of repair, of key
generation, of the sessions, of ideal rejection and of the end (Repair/Statement/IdentityTerms.lean). It holds the term
slip in place of the failure rate and the spread, and a distinguisher of ML-KEM-1024 that draws a seed for each run up
to the cap in its first step. Ties joins these terms to the advantages above. -/

/-- The right side at the gains v, for the proof's free choices y: two Rényi orders and the cap on tries. -/
def exactBound {w : Encoding.Wire (setting ρ W)} (k : Counts) (δ : ℝ) (d : W.identity.Sig) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
    (y : Bound.Choice) (c : Win) (A : Adversary w) (v : Gains) (qM : ℕ) : ℝ := letI := k.caps
  Repair.Model.Hedged.onFewest Repair.Wide.tested δ d U i y c A v qM

/-- **Unforgeability for classical adversaries**, at all counts up to 2^256 runs. -/
def ClassicalBound : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ c (A : Adversary w) qH qM, Calls A qH → Moves A qM →
    forgeChance w k True c A ≤ exactBound k δ s U i y c A (Gains.counted qH) qM

/-- **Unforgeability for quantum adversaries.** The adversary calls both oracles in superposition and sends classical
moves. Its chance in the game is that of its shadow (Quantum/Statement/Model.lean). -/
def QuantumBound : Prop := ∀ ρ ∈ rows, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ c (F : Repair.Model.QuantumAdversary (shakes w)) q d h qM, F.Caps Sum.isLeft 1 q d h →
    Moves F.shadow qM → forgeChance w k True c F.shadow ≤ exactBound k δ s U i y c F.shadow (Gains.quantum q d h) qM

/-- **A number against quantum adversaries, on typed oracles alone.** Take the premises above but the wire, and at most g ≥ 1 runs
of the fixed party h. Here δ bounds the lattice advantages, or on the key-only end their sum, and is at least 2^-73.
Each win has a probability of at most (17 + 22 g) δ, if the advantages against ML-KEM-1024 and F and the term slip are at
most δ / 2^29, and those in EUF-CMA at most δ / 2^30 with a signer that gives up at most at δ / 2^126. At δ = 2^-73
these are 2^-102, 2^-103 and 2^-199. The caps are 2^24 runs, fewer than 2^91 offers, 2^68 commitments, 2^64 sessions, 2^24 devices, keys, messages and
restores, 2^8 messages to one key, q ≤ 2^120 calls in d layers with d q ≤ 2^150 (so 2^75 calls in sequence), 2^90 classical
calls and 2^92 moves. At δ = 2^-73 this is under 2^-67 at g = 1 and under 2^-44 at g = 2^24. It is no margin: the caps
count no work on lattices, so δ is to be chosen for the work on all three lattice schemes, the key, ML-KEM-1024 and
the identity keys, at up to 2^145 calls of a solver and 2^93 + 6 signatures. The solvers hold private random functions in superposition, and no
term pays for them. Against
one bound on all advantages the loss is 35 bits at g = 1 and 58 at g = 2^24 (computed). g counts aborted runs too, and at
most 2^23 keys exist within the caps. -/
def QuantumNumber : Prop := Repair.Model.Hedged.Sized Repair.Wide.tested

/-- The terms of the exact bound against the advantages above. Ties of Rime/Statement.lean gives those of SelfTargetMSIS,
key-only forgery, IND-CCA, the PRF and EUF-CMA. Here are the problem that hides the piece, MSIS, the distinguisher of
ML-KEM-1024 that draws keys late, slip, and the purpose of estimates: the game reads their noise at purpose 9 of F, and
each claim holds for all F, so also for the one that reads purpose 10 there, as the specification does. Its PRF terms are then read
at purpose 10. -/
def Ties : Prop := Rime.Ties ∧ (∀ ρ D, Piece.problem ρ.dist ρ.family D = pieceAdv ρ D) ∧
  (∀ B, Shared.Games.Strong.msis B = msisAdv B) ∧ (∀ [Repair.Caps], Repair.LateKeys.Tie ∧ Repair.Slip.Named) ∧ Purposes

/-- The layers down to the inner games send at most two messages for a move. So do those below them, to the adversary that the
rows on both hashes read and on to typed oracles, for an adversary that some gains bound, in its own world and moved to each
party h. The private streams of the layers under SHAKE128 are uniform. -/
def Below : Prop := ∀ (ρ : Row) (W : World ρ.n),
  (∀ A N, Sends Sum.isLeft A N → Sends Repair.Call.isOra (Repair.Model.inTyped (W := W) A) (2 * N)) ∧
  (∀ w (A : Adversary (W := W) w) N, Moves A N → Sends (Wide.Ask.isOra Repair.Whole.Ask.isOra) (Repair.Model.inBoth A) (2 * N)) ∧
  (∀ (w : Encoding.Wire (setting ρ W)) whole (A : Player (Repair.Model.bytes (code w) whole)) N, Sends Sum.isLeft A N →
    Sends Repair.Whole.Ask.isOra (Repair.Model.inBytes A) (2 * N)) ∧
  Bound.Flat (Repair.Wide.toMat (signer ρ W)).ν ∧ ∀ [Repair.Caps],
    (∀ (p : Repair.Wide.Route) U i r,
      Bound.Flat (p.S.toDealt (signer ρ W) U i r).ν → Bound.Flat (Repair.Wide.planted p (signer ρ W) U i r).ν) ∧
    (∀ w (A : Adversary (W := W) w) N (v : Gains), Moves A N →
      v.Bounds (Wide.Ask.isOra Repair.Whole.Ask.isOra) (Repair.Model.inBoth A) → Sends Repair.Call.isOra (keyStage (own A)) (2 * N)) ∧
    ∀ w (A : Adversary (W := W) w) N (v : Gains), Moves A N → v.Bounds Sum.isLeft A → Sends Repair.Wide.mark (own A) (2 * N) ∧ ∀ h,
      Sends (Wide.Ask.isOra Repair.Whole.Ask.isOra) (Repair.Model.inBoth (Repair.Model.moved h A)) (2 * N) ∧
      Sends Repair.Wide.mark (Repair.Model.inner h A) (2 * N) ∧ Sends Repair.Call.isOra (keyStage (Repair.Model.inner h A)) (2 * N)

/-- What gives the quantum bounds their meaning, as in Rime/Statement.lean. The game answers an oracle call by one call
(Host). The layers down to the inner game make a quantum adversary with a named tree (the two clauses Lifts). Each
reduction is then a quantum program around that adversary, with its slots and layers. Closed.Rows says so by name for
those of Numbers, at most max(2, |C| + 1) calls a slot and 2^(e + 9) classical calls of their own a move of the inner game,
and leaves their layers and data unnamed, so it is no measure of cost by itself. For identity keys it names the forgers with named rnd, and Identity.Rows gives
the hedged ones with their requests. The other rows name layers and data, with caps on what a slot reads in
superposition, up to 8 Q_s K written points (2^76 at the caps), Q_c cells and Q_run (N + choose(N, T - 1)) shown seeds of pieces (2^72 at 2^64 runs): the two
clauses Solvers, on both hashes and
on typed oracles, End.Rows for the key-only forger, and LateKeys for ML-KEM-1024. The rows have the weaker form of
Common.Hop.Solver, which asks nothing of private functions. Where a row also gives a program with one call a slot, this
program is said to exist and is not named, and its premise on codes of answers can fail, so that the clause is empty. That these are uniform is said apart (Sides, Identity.Rows,
Below and the clauses Flats). Calls of a signer and of decapsulation, and uses of F (each up to 320 calls of F), are counted apart too (Sides, Identity.Rows,
Decaps and Asked), but for the signatures of identityForgerHeads, which no bound here names. That the
rows cover every term of exactBound is read, and not proved. Gates, time and memory are not counted, the two wrappers of
the step to UF-NMA have no row, and slip needs none, since Ties bounds it. -/
def Solvers : Prop := Repair.Model.Host ∧ Repair.Model.Lifts ∧ Below ∧ ∀ [Repair.Caps], Repair.Costs.Asked ∧
  Repair.Closed.Rows ∧ Repair.Identity.Rows ∧ Repair.Plain.Bytes.Solvers Repair.Wide.tested ∧
  Repair.Plain.Solvers Repair.Bound.tested ∧ (Repair.End.Rows Repair.Wide.tested ∧ Repair.End.Flats) ∧
  Repair.LateKeys.Rows ∧ Repair.LateKeys.Decaps ∧ Repair.LateKeys.Flats

/-! ## The claim -/
/-- Rime's claim for suites 7 and 11 under static corruption. -/
def Claim : Prop := Numbers ∧ Figures ∧ ClassicalBound ∧ QuantumBound ∧ QuantumNumber ∧ Ties ∧ Solvers
end Rime.Estimates
