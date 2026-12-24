import Rime.Proof.FlagsClaims
import Rime.Proof.WantedClaims
import Rime.Proof.AdaptiveClaims
import Rime.Proof.Adaptive.LiftSpec
import Rime.Proof.Flags.Closed
import Rime.Proof.ExpandA.Spec
import Rime.Proof.Bound.Statement.Small
import Rime.Proof.End.Faces.All
import Rime.Proof.Shake.AllMore
import Rime.Proof.OpenForm.Top
import Rime.Proof.Figures.Top
import Rime.Proof.Costs.All
import Rime.Proof.LateKeys.Count
import Rime.Witness.IdentityStatement
import Rime.BoundSessions.Statement
import Rime.BoundSessions.Proof.Game.All
import Rime.BoundSessions.Proof.Game.FlagsAll
import Rime.BoundSessions.Proof.Top
import Rime.BoundSessions.Proof.Identity.Game.All
import Rime.BoundSessions.Proof.Identity.Game.Flags
import Rime.Proof.OtherGroups.Claims
import Rime.Proof.FewerAttempts.Spec
import Rime.Proof.Identity.MoreClaims
import Rime.Proof.Identity.Game.ShakeSpec
import Rime.Proof.Identity.Game.ShakeRowSpec
import Rime.Proof.Identity.Game.AwaySpec
import Rime.OpenForm.Statement
import Rime.Reasons.Statement
import Rime.Reasons.Statement.FlagsClaims
import Rime.Reasons.Statement.WantedClaims
import Rime.Reasons.Statement.AdaptiveClaims
import Rime.Reasons.Statement.Shake.Claims
import Rime.Reasons.Statement.Streams
/-! # Rime: further claims

Each claim below names propositions that stand beside their proofs, with the file of its game and the limits of its
model. All take the random oracles, the fixed primitives and the verifier of Rime/Statement.lean, unless they say otherwise. The
bounds on forgery have the terms of exactBound there, with the problems as Rime/Proof/Problems.lean writes them, and the
open form adds terms for session keys and for streams of F. Their terms for identity keys are in the game with
named rnd, and HedgedIdentity says which are carried to EUF-CMA.

A bound on a quantum adversary ends at quantum instances of the problems only where clauses make its reductions quantum
programs. Such clauses stand for Rime.unforgeable, Strong, the open form, accept bits first, wanted attempts, bound sessions and
adaptive corruption on typed oracles. They stand in part for faces that show whole streams, and for the identity scheme
as code, where they serve a named party alone and the rows under the lattice problems claim no program with one call a
slot. They are missing for other descriptions, and for adaptive corruption on
both functions except in the games with reasons. -/
namespace Rime

/-- **The forgery game on all faces.** The bounds for typed oracles, for SHAKE256 on bytes and for both functions, for
any gains, and for the win that counts the adversary's hash calls itself (Printed). The reading with some
honest party and Printed hold on both functions alone. Game: Rime/Model/Game.lean. -/
def AllFaces : Prop := Model.Claims

/-- **The strong win.** The bounds for the weak, the released and the strong win in the proof's inner game, for the masked
and the open form, on typed oracles, on bytes and with SHAKE128 under ExpandA, for classical and quantum adversaries. The strong
win adds one term of MSIS for each run. In the open form released means opened, whether or not a response was sent, and in both forms one new signature on a
released attempt is no win, so the strong win is not SUF-CMA. Game: Rime.game of Rime/Model/Protocol.lean, which keeps one session on each link, refuses steps past its caps
and runs four checks on zero outputs. The strong win is not carried to the forgery game of Rime/Model/Game.lean, and OpenFormForgery carries it for the
open form. -/
def Strong : Prop := Bound.Claims ∧ Wide.Claims ∧ Whole.Claims

/-- **A number against quantum adversaries.** In the inner game on typed oracles, with one run of the party h, at most
2^24 runs, 2^92 offers, 2^68 commitments and 2^64 sessions, take an adversary with q ≤ 2^120 calls in superposition in d
layers (d q ≤ 2^150), 2^90 classical calls and 2^93 messages. It wins with probability at most 32 δ, if the lattice
advantages under the key are at most δ for a δ of at least 2^-73, the others at most δ / 2^29, and p_pass is at least 1/2.
At δ = 2^-73 these are 2^-68 and 2^-102. Against one bound on all advantages the number loses 34 bits. All three wins are covered, and SizedEnd ends at key-only forgery in place of SelfTargetMSIS. Searched
shows that a generic search within the caps, priced by the rule on searches, stays under both premises at the least δ: 2^-102 for a
32-byte secret and 2^-73 for a challenge. It reads each trial as one call, with no work done in advance, while the
lattice solvers may make max(2, |C| + 1) calls a slot. So 2^-68 is the floor at one call a slot. The caps count
queries and no work on lattices, so δ is to be chosen for the work of the reductions on three lattice schemes, the key,
ML-KEM-1024 and the identity keys. Game: Rime.game of
Rime/Model/Protocol.lean. -/
def QuantumNumber : Prop := Bound.Sized ∧ Bound.SizedEnd ∧ Bound.Searched

/-- **The key-only forgers as quantum programs**, on each face, with their counts of calls, and SizedEnd. The step from a
uniform key to UF-NMA of stock ML-DSA-65 and one term of its MLWE is proved in Rime/Proof/KeyOnlyEnd.lean. It is a part
of Numbers and Ties in Rime/Statement.lean, and no clause here. The rows with the identity scheme as code take the
premise Shows of IdentityAsCode. -/
def KeyOnlyEnd : Prop := End.Faces

/-- **Accept bits first (suite 2).** Its game equals the masked game under a layer, so the bounds for any gains and the
bound with numbers carry over, for both wins, with a flag counted as a release. Game: Rime/Model/FlagsGame.lean. The
rows are those of the table, with their own K or fewer attempts. The strong win and adaptive corruption are not carried to this game. -/
def AcceptBitsFirst : Prop := Model.Flags.Claims ∧ Model.Flags.Closed

/-- **Wanted attempts.** The same for a Sign request that names the attempts it wants, for the weak win alone. Game:
Rime/Model/WantedGame.lean. -/
def WantedAttempts : Prop := Model.Wanted.Claims ∧ Model.Wanted.Closed

/-- **Fewer attempts.** The bounds on forgery in the masked form, in Rime/Statement.lean and here, stand at each listed row
with any K' from T + 1 to K in place of K. This claim says which rows these are, gives the bytes of the description with
K', and shows that one attempt more than K fails the certificate of the Rényi term at 2 of 3. K' is fixed before the game
starts, where the game of proofs/rime.md lets the adversary name it, and a late choice would cost a sum over K - T values. The
constants and the cap of 2^64 sessions are those of the listed K, and sessions that fail count. The bound over counted
steps and the forms with estimates or repair stand at listed rows alone, and the open form has no such
option. Statement: Rime/Proof/FewerAttempts/Spec.lean. -/
def FewerAttempts : Prop := Fewer.Claims

/-- **Adaptive corruption, with no erasure.** A corruption shows the party's seed, its drawn bytes and its state. The
weak win here asks that fewer than T parties are corrupt at the end or bound a session on the message. The released win
reads honest with the final corrupt set, of fewer than T parties. The party with at most Q_g runs lies outside these
sets. The weak win costs a sum over the sets of T - 1 parties, and the released win a sum over all sets of fewer than T parties.
The bounds also sum over the party whose runs are counted. Game: Rime/Model/AdaptiveGame.lean. There is no strong win
here. The form with numbers, for classical adversaries, is in Rime/AdaptiveNumbers/Statement.lean. -/
def Adaptive : Prop := Model.Adaptive.Claims ∧ Model.Adaptive.Lifting.Claims

/-- **Identity keys under EUF-CMA.** The claims on all faces, on accept bits first, on wanted attempts, on adaptive
corruption and on other descriptions, with EUF-CMA of the hedged identity signer and a bound δ on the chance that it gives
up. With the identity scheme as code on both functions no δ is needed, and the game has streams at ExpandA's inputs that
do not run out, under the premise Shows of IdentityAsCode. Strong is carried on typed oracles and for Hedged adversaries alone, and QuantumNumber is not carried. -/
def HedgedIdentity : Prop := Model.Identity.Claims ∧ Model.Identity.More ∧ Model.OtherGroups.Identity.Claims ∧
  Shake.Identity.Claims ∧ Shake.Identity.Row

/-- **The step to EUF-CMA of the hedged signer**, for one key, with the forger as a quantum program, its count of requests
for signatures, and a control: on a toy scheme, one forger wins surely with named rnd and with chance at most 2^-256 once the signer
draws rnd. The toy's public key alone forges in both games (Rime/Witness/IdentityBlindStatement.lean). Statement: Rime/Statement/Identity.lean. -/
def IdentityStep : Prop := Identity.Hop ∧ Identity.Row ∧ Witness.Identity.Claims

/-- **ML-DSA-87 as code on both functions.** The identity scheme calls the same SHAKE256 and SHAKE128 as the protocol,
and ML-DSA-87 with a cap on the rounds of signing and streams of fixed length for SampleInBall, ExpandS and ExpandA meets the premises. ML-KEM-1024 stays a fixed function, and there is
no strong win. The term for identity keys is first a game in which the streams at ExpandA's inputs do not run out, and
Plain carries it to uniform streams. Rows gives the solvers as quantum programs, with no form at one call a slot. The
reductions rename keys by at most N exchanges, and sort byte strings into uses of the hash by choice on public data.
They label seeds by byte strings in the format of keys, and the premise Shows asks that such a label begins with its
seed. A seed followed by zeros meets it for ML-DSA-87. Game: Rime/Proof/Shake/Game.lean. -/
def IdentityAsCode : Prop := Shake.Claims ∧ Shake.Stock.Claims ∧ Shake.Least.Claims ∧
  Shake.Plain.Claims ∧ Shake.Rows.Claims

/-- **Recovery data of other descriptions.** Honest parties also run Recover, and then sign, on recovery data of other
descriptions of the same row. They run no key generation there, so such data pass Check only on a forged certification
or a collision, and a seed that serves two groups is not covered. The premise Returns asks that one of a given list of
values rnd yields a signature for each seed and digest. Typed oracles alone, with the runs of the party h counted. Game:
Rime/Proof/OtherGroups/Claims.lean. -/
def OtherGroups : Prop := Model.OtherGroups.Claims

/-- **Calls of the problems' own oracles.** Counts of the reductions' own calls by kinds of moves, of decapsulations under
one key and of uses of F, each up to 320 calls of F. DecapsLate gives the count 2 (N - 1) for the distinguisher that draws keys late. -/
def CallCounts : Prop := ((Costs.Claims ∧ Costs.Asked) ∧ Costs.OneClaims) ∧ Costs.DecapsLate

/-- **The option of bound sessions**, with tags and gates in signing and locks in key generation. Its own claim, in the
form of Rime/Statement.lean, is in Rime/BoundSessions/Statement.lean. The other parts give the bounds on all faces, the
inner bounds with their solvers as quantum programs, and accept bits first, with numbers in FlagsClosed. The inner bounds
on bytes and with SHAKE128 keep the identity keys in the game with named rnd. A Commit or Reveal that fails on its signer
set or handles keeps its state, and that this only adds to the adversary's power in the forgery games is proved in proofs/rime-carried.md (Lemma 2), not in Lean. Fresh bytes are
uniform and no state is copied. Of the first sentence of Theorem 4 of proofs/rime.md, this gives Theorem 1, Corollary 1, Theorem 1
with accept bits first, and fewer attempts with K' fixed before the game, under static corruption. The strong win stands in the inner game alone. Adaptive corruption, wanted
attempts, the identity scheme as code, other descriptions and counts by kinds of move are not carried to this option.
Game: Rime/BoundSessions/Model/Game.lean. -/
def WithBoundSessions : Prop := BoundSessions.Claim ∧ BoundSessions.Model.Claims ∧ BoundSessions.Model.Flags.Claims ∧
  (BoundSessions.Model.Identity.Claims ∧ BoundSessions.Model.Identity.FlagsClosed) ∧
  BoundSessions.Bound.Claims ∧ BoundSessions.Whole.Claims ∧ BoundSessions.Wide.Claims ∧ BoundSessions.ForgeRows

/-- **Refusals that say why.** Each refusal of an honest party also shows its reason, which may name another party and
depends on secrets at replies 3 and 4 of key generation and at Load. The reasons are modelled on the code.
Rime.Tie.withReasons carries some of these bounds to games on the code, under the limits that ties/Refine/Rime/TOPS.txt
lists, and not those for other rules, for the counted win or with the identity scheme as code. The first part is the claim of Rime/Statement.lean in this game, with the same
unit ε (Rime/Reasons/Statement.lean). Its numbers also hold for other rules that compute a reason from public data and
the values that a refused step shows, with at most 2^19 calls that the adversary can repeat. The others carry the bounds on all faces, accept bits first,
wanted attempts, adaptive corruption and the identity scheme as code, each with rnd named by the forger and under EUF-CMA
of the hedged signer. Wanted attempts cover the weak win alone. Under adaptive corruption and with the identity scheme
as code there is no number. A quantum bound ends at named solvers when it is read at the adversary whose branches of
chance 0 are cut at the cap on moves (Trims). The last part names these solvers on whole streams, which adaptive
corruption on bytes and on both hashes needs, and for the party with the fewest runs with the identity scheme as code,
in rows that claim no program with one call a slot (Rime/Reasons/Statement/Streams.lean). Bound sessions, other
descriptions, the other forms and the bound over counted steps have no game with reasons, and no claim says that a named
party cheated. Game: Rime/Reasons/Model/Game.lean. -/
def WithReasons : Prop := Reasons.Claim ∧ Reasons.Claims ∧ Reasons.Flags.Claims ∧ Reasons.Wanted.Claims ∧
  Reasons.Adaptive.Claims ∧ Shake.Reasons.Claims ∧ Reasons.FurtherSolvers

/-- **Smoothing and the figures of rejection.** Few matrices A fail to smooth, commitments are spread over cells, and
each row meets the bounds that ideal rejection reads. -/
def Smoothing : Prop := Constants.Shared ∧ Constants.HoldsMasked ∧ Constants.HoldsOpen

/-- **Forgery in the open form (suite 9).** The weak, the released and a strong win in the forgery game of this form, on
both functions, under static corruption, at its ten rows with Gaussian pieces. The exact bounds hold for classical and
quantum adversaries, and the bound with numbers for classical ones. Released means opened, whether or not a response
was sent, so the strong win is not strong unforgeability. Rime/OpenForm/Statement.lean gives the wins, the problems and
the limits. Game: Rime/OpenForm/Model/Game.lean. -/
def OpenFormForgery : Prop := OpenForm.Claim

/-- **No framing in the open form.** An honest coordinator's judge convicts no honest party, but for a collision of the hash,
repeated fresh bytes, or a collision of F under a key that the adversary picked, which is left as a probability. It
takes that returned signatures verify. The adversary picks all keys and recovery data, and links authenticate whole
frames. The oracles are typed, with one more for frames. The open form has rows with Gaussian pieces alone. Game: Rime/Proof/OpenForm/Spec.lean. -/
def NoFraming : Prop := OpenForm.Blame.Claims
end Rime
