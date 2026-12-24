import Rime.Statement.Problems
import Rime.Statement.Reductions
import Rime.Statement.LateKeys
import Rime.Proof.IdentityClaims
import Rime.Proof.ExpandA.Spec
import Rime.Proof.End.Faces.WideSpec
/-! # Rime: the statement

Rime is a threshold signer for small groups: any T of N parties sign, and the signature passes the unmodified ML-DSA-65
verifier. Each party keeps one 32-byte seed. Key generation takes four rounds and a certification. A signing session
takes Commit before the message, then Reveal and Sign. The specification is specs/rime.md, and the proof on paper is
proofs/rime.md.

This file states the unforgeability of the masked form (suite 1 of the specification, and its variant with Gaussian
pieces), at the 30 rows of Rime/Model/Rows.lean, for 2 ≤ T ≤ N ≤ 5. Each row stands with its own number K of attempts,
and with each K' from T + 1 to K under the option of fewer attempts (Rime/Model/FewerAttempts.lean). The adversary is the network, every coordinator and a
set of fewer than T parties that is fixed before the game starts. Its Reveal request counts as the approval of a
message. Its chance of a forgery is bounded by advantages of named reductions against MLWE, SelfTargetMSIS or key-only
forgery of ML-DSA-65, the scheme of the identity keys, the key encapsulation and the keyed function F.

Read in this order: the game (Rime/Model/Game.lean holds it in full), the premises, the problems
(Rime/Statement/Problems.lean), the reductions (Rime/Statement/Reductions.lean), and the bounds.

Limits of the model.
* SHAKE256 and SHAKE128 are random oracles. ML-DSA-87, ML-KEM-1024 and F are arbitrary fixed functions, whose own
  hashes stay apart from the two oracles. The claims hold for any such functions, and their security enters by terms.
* Corruption is static, and the row is fixed before the game starts, with T, N and the number of attempts. An honest seed serves one group description, and Recover reads that description alone. Fresh bytes are uniform and unseen, no state is
  copied or resumed, and each step runs whole. A step that fails returns nothing, with no reason and no name of a party.
  Rime/Reasons/Statement.lean gives the same numbers, and exact bounds at larger gains, for the game in which it says why.
* No running time is counted, only calls. A term has content through its written reduction alone. That each reduction
  costs about one run of the adversary and of the honest parties is read from its code. Reductions keep private random
  functions and draw from exact laws: discrete Gaussians, biased coins, and laws given an event (a piece, a nonce or a
  stream that does not run out, and a vector with given high bits). The bounds carry no term for samplers of these.
  The game and the reductions sort byte strings into uses of the hash by choice, on public data.
* The weak and the released win are covered. The strong win, accept bits first, adaptive corruption and the open form
  have claims of their own in Rime/Statement/Further.lean, as has the option of bound sessions. Suites 7 and 11 have
  theirs in Rime/Estimates/Statement.lean. Rime/Correctness/Statement.lean has the claims on honest
  sessions, on typed oracles and with no rate of success. Rime/Main.lean names the theorems. -/
noncomputable section
namespace Rime
open Classical Finset Function Common
open Model (Tests Face Counts Player Output setting signer both code chance)

/-! ## The game -/
variable {ρ : Row} {W : World ρ.n}

/-- The specification's checks. The check at reply 1 of key generation, that each empty deal has the digest of the
empty string, is on (V2). The checks that fail only at a zero output of the hash are not in the specification and are
off. -/
def checks : Tests := ⟨false, true⟩

/-- SHAKE256 on byte strings, and SHAKE128 at the 34-byte inputs that ExpandA reads, as two random oracles. A call of
SHAKE256 shows the adversary the bytes that the specification reads at that input, and a call of SHAKE128 shows 8 blocks.
The wire w gives the suite's byte, the prefix of the form, the encodings of identity keys, ML-KEM keys and ciphertexts, and
the number of attempts if the description carries it. -/
abbrev shakes (w : Encoding.Wire (setting ρ W)) : Face (signer ρ W) := both (code w)

/-- An adversary gets the honest parties' identity keys, calls the two oracles and makes moves. -/
abbrev Adversary (w : Encoding.Wire (setting ρ W)) := Player (shakes w) (Output ρ W)

/-- The probability that A forges, at the row ρ of the table, in the world W, which fixes the corrupt set C, one honest
party h and the three primitives.

A hands in recovery data that Check accepts for the description that it named, and a signature on a context and a
message that the verifier accepts under the key of these data. This verifier is FIPS 204's where SampleInBall ends within 256 bytes and ExpandA within 8 blocks
(Fips204.Main.agrees), and no clause here carries a bound to the standard's. The weak win asks that no honest party bound a session on
this pair under this group. The released win (weak is false) asks only that the challenge input μ ‖ w₁ is not the pick of
a released attempt, that is one that each honest signer of its session accepted and answered with a response.

A win also asks that the run kept the counts k: Q_run runs of key generation in all, Q_off offers, and Q_c commitments
and Q_s sessions under each key. If fewest holds, some honest party made at most Q_g runs, as in proofs/rime.md.
Otherwise the party h did. The count of hash calls in k is not read here, since the claims bound calls by a premise. -/
def forgeChance (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (weak : Bool) (A : Adversary w) : ℝ :=
  chance checks (shakes w) k fewest weak A

/-! ## The premises -/
/-- What each claim takes of the world, the wire and the counts. U is a set of T - 1 parties, and i is the dealer of the
piece that U misses. The proof simulates signing from that piece's image alone, and the bounds hold for each such U. -/
structure Premises (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (w : Encoding.Wire (setting ρ W)) (k : Counts) : Prop where
  /-- The party h is honest. -/
  honest : W.h ∉ W.C
  /-- All corrupt parties lie in U, so there are fewer than T of them. -/
  covers : W.C ⊆ U.1
  /-- The party i is the least party outside U. -/
  deals : dealer U = some i
  /-- A signature that the identity scheme returns verifies. -/
  sound : ∀ seed ctx m rnd s, W.identity.sign (W.identity.gen seed).2 ctx m rnd = some s → W.identity.verify (W.identity.gen seed).1 ctx m s
  /-- Public values have one encoding each, with the lengths of ML-DSA-87 and ML-KEM-1024. -/
  encodes : (Injective w.vk ∧ Injective w.ek ∧ Injective w.ct) ∧
    (∀ x, (w.vk x).length = 2592) ∧ (∀ x, (w.ek x).length = 1568) ∧ ∀ x, (w.ct x).length = 1568
  /-- The prefix is that of suite 1, or that of suite 2, whose proof plays this game under its own prefix. -/
  form : w.pre = "rime/masked-65/" ∨ w.pre = "rime/flags-65/"
  /-- The world also holds the counts that the reductions and the bounds read. The game does not read them. They must
  cover the counts of the win, with two offers for one, and a reader may take them equal. -/
  counts : k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
  /-- There are at most 2^256 runs. -/
  runs : W.qRun ≤ 2 ^ 256

/-- For each key, context and message, the identity signer gives up with a probability of at most δ over rnd. No claim
bounds δ for ML-DSA-87, and each forger may ask for up to 2 Q_m + 6 signatures. -/
def GivesUp (W : World ρ.n) (δ : ℝ) : Prop := 0 ≤ δ ∧ Identity.GivesUp W.identity δ

/-- A makes at most qM moves on each path. Every move counts: naming the group, starting a run, delivering a reply,
Recover, an acknowledgement and a session request, refused ones too. The hash calls of honest code are paid for by this
count, so qH below counts the adversary's own calls alone. -/
def Moves {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qM : ℕ) : Prop := Sends Sum.isLeft A qM
/-- A makes at most qH calls of the two oracles on each path. -/
def Calls {w : Encoding.Wire (setting ρ W)} (A : Adversary w) (qH : ℕ) : Prop := ∀ keys, Law.Calls Sum.isLeft (A keys) qH

/-! ## The bound with numbers, for classical adversaries

Let ε = ((T + 1) Q_h + 2^35 (Q_m + 1) + 2^86) / 2^256 for Q_h hash calls and Q_m moves. Within the caps below,

  Pr ≤ Σ_h [ (85 + Q_run / 2^15) ε + ID     + Σ_r ( (1.001 Q_run + 10) ε + Σ CCA + Σ PRF
                                                  + (1.51 MLWE^p + c End + ε) / p_pass ) ].

The outer sum is over the honest parties h, each taken in turn as the party with at most Q_g runs, and r ranges over
these runs. ID is the sum of two terms of EUF-CMA for each honest identity key, plus
2 N ((2 Q_m + 4) δ + (1 + Q_run / 2^22) ε), where δ bounds the chance that the identity signer gives up. The exponent p is above 0.9996. The factor c is 1.51 for the weak win, and 4.1 (stock pieces) or 5.3
(Gaussian pieces) for the released win. End is the smaller of ST^p and NMA^p + MLWE65^p + ε. The rate p_pass at which
a piece is kept is 1 at all stock rows, and whenever T < N. At the four Gaussian rows with T = N the claim gives no lower
bound on it. Collisions of the hash are inside the multiples of ε. The
bound passes 1 once ε does, so no cap on Q_h or Q_m is needed. It grows with Q_g Q_run, and at Q_h = 2^128 it passes 1
near Q_g = Q_run = 2^62, within the caps.

This form is for static corruption, classical adversaries and the oracles shakes alone. Guesses of run secrets and
IND-CCA stand inside the sum over runs, where proofs/rime.md pays them once. In the terms of one party IND-CCA counts
Q_g N² Q_run times, against Q_run (N - 1) there. The outer sum multiplies every term, the lattice terms too, by the
number of honest parties. With all advantages and δ at 0, at 5 of 5 with no corrupt party, Q_h = 2^128 and Q_m = 2^93,
the bound is 2^-116.1 at Q_g = 1 and Q_run = 5. At Q_g = Q_run = 2^24 both readings of Q_g give one event, so the terms of
one party bound it: 2^-77.2, against 2^-101 in that file, where Q_h also counts honest calls. -/

/-- The exponent p that three steps by Rényi divergence leave, at the orders 2^12, 2^14 and 2^18. -/
def power : ℝ := (1 - 1 / 2 ^ 12) * (1 - 1 / 2 ^ 14) * (1 - 1 / 2 ^ 18)
/-- The unit ε of the terms that count hash calls. -/
def unit (ρ : Row) (qH qM : ℕ) : ℝ := (((ρ.t + 1) * qH + 2 ^ 35 * (qM + 1) + 2 ^ 86 : ℕ) : ℝ) / 2 ^ 256
/-- The factor c. A signer accepts an attempt with probability near 1/M. For the released win c holds
M/(M - 1), the cost of an accept bit that was never shown. -/
def endFactor (ρ : Row) (weak : Bool) : ℝ := if weak then 151 / 100 else if ρ.dist = .uniform then 41 / 10 else 53 / 10
/-- The caps: 2^64 sessions and 2^68 commitments under a key, 2^64 runs, and fewer than 2^93 offers. -/
structure Capped (W : World ρ.n) : Prop where
  (sessions : W.qS ≤ 2 ^ 64) (commits : W.qC ≤ 2 ^ 68) (offers : W.qOff ≤ 2 ^ 94) (runs : W.qRun ≤ 2 ^ 64)

section
variable (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n)
/-- End, for run r. The simulator makes at most 480 tries for one attempt. -/
def endTerm (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  min (stmsisAdv (selfTargetSolver 480 U i r B) ^ power)
    (nmaAdv (keyOnlyForger 480 U i r B) ^ power + stockMlweAdv (keyOnlyForger 480 U i r B) ^ power + ε)
/-- The terms of run r: N² Q_run terms of ML-KEM, one term of F for each honest party's own key, each pair key of two honest parties and the key of the hidden piece, and the
lattice terms. -/
def runTerms (r : ℕ) (B : Inner ρ W) (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + 10) * ε
    + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisherLate weak U i r j l B)
    + ∑ κ : Keygen.HiddenKey (setting ρ W), prfAdv W.prf (prfDistinguisher weak U i r κ B)
    + (151 / 100 * mlweAdv ρ.dist.exact (mlweDistinguisher 480 weak U i r B) ^ power
        + endFactor ρ weak * endTerm U i r B ε + ε) / Core.passRate (setting ρ W)
/-- The terms for the party h of the world, with id for the identity keys. -/
def partyTerms (B : Inner ρ W) (ε id : ℝ) : ℝ :=
  (85 + W.qRun / 2 ^ 15) * ε + id + ∑ r ∈ range W.qG, runTerms weak U i r B ε
end
/-- ID. The two forgers of each key are in Rime/Proof/IdentityClaims.lean. They run as identityForger and
identityForgerHeads do, but draw rnd afresh, read the other draws under a run value from a private table and send each message alone. A forger with no forgery returns the signature d
on a string that is no formatted message. -/
def identityTerms (δ : ℝ) (d : W.identity.Sig) (B : Inner ρ W) (ε : ℝ) (qM : ℕ) : ℝ :=
  ∑ l : Keygen.HonestParty (setting ρ W), (identityAdv W.identity (Model.Identity.hedgedForger l d B) +
    identityAdv W.identity (Model.Identity.hedgedForgerHeads l d B)) + 2 * ρ.n * ((2 * qM + 4) * δ + (1 + W.qRun / 2 ^ 22) * ε)
/-- The terms for the identity keys in the game with named rnd, which need no δ. -/
def namedRndTerms (B : Inner ρ W) : ℝ := ∑ l : Keygen.HonestParty (setting ρ W),
  (namedRndAdv W.identity (identityForger l B) + namedRndAdv W.identity (identityForgerHeads l B))

/-- The adversary as an adversary of the proof's inner game, in its own world. -/
def direct {w : Encoding.Wire (setting ρ W)} (A : Adversary w) : Inner ρ W :=
  (Wide.toWide (code w)).run ((Model.toBoth (code w)).run ((Model.down ρ W _).run A))

/-- **Unforgeability with numbers, for classical adversaries.** The first bound is the sum over the honest parties. The
second counts the runs of the fixed honest party h and has no such sum. -/
def Numbers : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ d, Premises (W := W) U i w k → Capped W → GivesUp W δ →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A) ε
      (identityTerms (W := Model.counting W h) δ d (inner h A) ε qM) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (identityTerms δ d (direct A) ε qM)

/-- The same bounds, with the identity keys in the game with named rnd. -/
def NumbersNamedRnd : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → Capped W →
  ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance w k True weak A ≤ ∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A) ε
      (namedRndTerms (W := Model.counting W h) (inner h A)) ∧
    forgeChance w k False weak A ≤ partyTerms weak U i (direct A) ε (namedRndTerms (direct A))

/-- The range of p, the key law at stock rows, where the MLWE term is ML-DSA-65's own instance, and the cases p_pass = 1.
The powers of two in the text above are computed from the formula and are not clauses. -/
def Figures : Prop := (9996 / 10000 ≤ power ∧ power ≤ 1) ∧ PieceDist.uniform.exact = Common.Stock.key ∧
  ∀ (ρ : Row) (W : World ρ.n), ρ.dist = .uniform ∨ ρ.t < ρ.n → Core.passRate (setting ρ W) = 1

/-! ## The bound for any gains, and quantum adversaries

The proof reads the adversary's hash calls through five bounds alone (Common.Gains): on hiding a set of points, on a
search, on a collision, on reprogramming fresh points, and on a function of small range. So one right side serves
classical adversaries, with the gains of Q_h calls, and quantum ones, with the gains of q calls in superposition, in d
layers, beside c classical calls. The right side nests the terms of key generation, of the sessions, of ideal rejection
and of the end, with the same reductions. It writes the lattice problems, IND-CCA and the PRF as Rime/Proof/Problems.lean
and EndProblems.lean do, and its end is the smaller of SelfTargetMSIS and key-only forgery under a uniform key. Ties
below joins these terms to the advantages above. Its distinguisher of ML-KEM-1024 draws a seed for each run up to the
cap Q_run in its first step. The one above draws each seed when a call first needs it, and has the same advantage. The
bound with numbers lies above this right side at classical gains, the orders 2^12 and 2^18 and 480 tries, while ε is at most 1 and within the
caps. -/

/-- The right side at the gains v, for the proof's free choices y: two Rényi orders and the cap on tries. -/
def exactBound {w : Encoding.Wire (setting ρ W)} (δ : ℝ) (d : W.identity.Sig) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (y : Bound.Choice) (weak : Bool)
    (A : Adversary w) (v : Gains) (qM : ℕ) : ℝ := Model.Identity.onFewest δ d U i y weak A v qM

/-- **Unforgeability for classical adversaries**, at all counts up to 2^256 runs. -/
def ClassicalBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ weak (A : Adversary w) qH qM, Calls A qH → Moves A qM →
    forgeChance w k True weak A ≤ exactBound δ s U i y weak A (Gains.counted qH) qM

/-- **Unforgeability for quantum adversaries.** The adversary calls both oracles in superposition and sends classical
moves. Its chance in the game is that of its shadow (Quantum/Statement/Model.lean). The advantages on the right are
those of the reductions run around it, so SelfTargetMSIS and key-only forgery are read with the hash in superposition.
This bound has no form with numbers. -/
def QuantumBound : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k δ s, Premises (W := W) U i w k → GivesUp W δ →
  ∀ y : Bound.Choice, y.Ok → ∀ weak (F : Model.QuantumAdversary (shakes w)) q d c qM, F.Caps Sum.isLeft 1 q d c →
    Moves F.shadow qM → forgeChance w k True weak F.shadow ≤
      exactBound δ s U i y weak F.shadow (Gains.quantum q d c) qM

/-- The terms of the exact bound against the advantages of Rime/Statement/Problems.lean. The last clause says that the
distinguisher of ML-KEM-1024 that draws keys late has the advantage of the one in the exact bound. -/
def Ties : Prop := (∀ χ D, mlweAt χ D = mlweAdv χ D) ∧ (∀ B, selfTarget B = stmsisAdv B) ∧
  (∀ D, forge (fun _ => unif _) D ≤ nmaAdv D + stockMlweAdv D) ∧ (∀ K D, Rime.cca K D = ccaAdv K D) ∧
  (∀ F D, Rime.prf F D = prfAdv F D) ∧ (∀ L B, Identity.hedged L B = identityAdv L B) ∧
  ∀ (ρ : Row) (W : World ρ.n) weak U i r j l (B : Inner ρ W),
    Rime.cca W.kem (kemDistinguisher weak U i r j l B) = ccaAdv W.kem (kemDistinguisherLate weak U i r j l B)

/-- What gives the quantum bound its meaning, and the reductions their count of hash calls. The game answers an oracle
call by one call of a random oracle, with no draw and no change of state (Host). The layers down to the inner game make a
quantum adversary with the same registers and counts (the two clauses Lifts, which name its tree and its host). Each reduction below
is then a named layer. Around that adversary it is a quantum program with the same slots and layers, where a slot makes
up to k calls (2, or max(2, |C| + 1) at the lattice problems) of the problem's hash and of private random functions, and
with counted classical calls, up to about 2^40 of its own for each move at 480 tries. A slot also reads, in superposition, the points
that the reduction has written. Gates, time and memory are not counted. For the lattice problems alone a program with one call a slot, at 2 k - 1 times the
calls and layers, is said to exist. It is tied to the named program's skeleton and law, and its classical calls are counted only under a cap on messages on all
branches, which no clause carries to the inner game. It is
not named. These are Rows, EndRows for the key-only forger, Identity.Rows for the forgers of identity keys,
and LateRows for the distinguisher of ML-KEM-1024. They use the weaker form Common.Hop.Solver, which asks nothing of the
private functions. That the rows cover every term of the right side is read, and not proved, and the two wrappers of the step to
UF-NMA in Ties have no row. Calls of the signer, of
decapsulation and of F (by uses, each up to 320 calls) are counted outside this claim (IdentityStep and CallCounts of Rime/Statement/Further.lean). -/
def Solvers : Prop := Model.Host ∧ Model.Lifts ∧ Wide.Lifts ∧ Wide.Rows ∧ Wide.EndRows ∧ Model.Identity.Rows ∧ LateRows

/-! ## The claim -/
/-- Rime's claim for the masked form under static corruption. -/
def Claim : Prop := Numbers ∧ NumbersNamedRnd ∧ Figures ∧ ClassicalBound ∧ QuantumBound ∧ Ties ∧ Solvers
end Rime
