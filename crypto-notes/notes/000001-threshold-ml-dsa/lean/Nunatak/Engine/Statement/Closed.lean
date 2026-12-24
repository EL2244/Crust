import Nunatak.Engine.Statement.Labels
import Nunatak.Statement.Widened
import Common.Channels.Statement.Prf
/-! # The engine's bound in one claim

The claims of the other files end at terms that a further claim bounds: the chance of a slip (`Statement.Bound`), a PRF term on whole
records (`Statement.Labels`), terms of MLWE at the masks' distribution (`Statement.Widened`). This file joins them. It bounds a
forger of the byte game of `Statement.Wire`, with the design's records under KMACXOF256, by standard problems, a premise on
ExpandA and counts, with the engine's hashes as random oracles.

**The setting.** Key generation is ideal and makes one key. At most one party is corrupt from the start, and the claims hold also
if none is: the forger then runs the network and still names two pieces of the key, which only helps it. `Whole` puts real key
generation in front, and there one party is always corrupt. The digests, the MACs, the coins, the weights and the names of batches
and pads are random oracles, while FIPS 204's hash, ExpandA and KMAC are fixed functions.

**The terms.**

* A forger of stock ML-DSA-65 on ideal draws: the seed, the key and the nonces are drawn and not derived, and `t` is shown whole.
  The claims hold for `P ≥ 6` passes of the stock signer, and `P = 814` is the instance to quote. Hiding `t₀` costs about `2^38` more
  signatures and a term for atypical keys (`Common.LowBits`), a step that is not composed here.
* `3N` or `4N` terms of ML-DSA-65's own MLWE instance, each on the matrices of ExpandA. `N` counts signing requests, which are steps 1
  and 2 of single attempts: one an attempt if a signer is corrupt, two if both are honest, and one more for each request whose message no signer takes. It does not count signatures.
* For each request, a term for the matrix, the chance `M.forgery` of a false value under a tag, and the other statistical terms of
  signing. The term for the matrix is a premise on ExpandA. It is small in the mean for a random function, and nobody can check
  it for a given matrix.
* Three terms for KMAC as a PRF under one key (`kmacTerm`), one for each pair key in the order of first use, with `2^-304` for each
  ask that reads seeds. With a corrupt party the game reads one unknown key, and the three terms are one (`OneTerm`).
* The bound on slips and the loss of the link, by the forger's counts. The *requests* of the budget `b` are the asks to join, adopt or
  deal a batch, answered or not, and not the `N` signing requests.

**Sizes**, by hand but for the point named. The slips lead the statistical terms: `2^-65.6` at `2^58` runs, `2^59` requests for batches
and `2^128` calls, where at most `2^63` attempts are prepared, or `2^64` beside a corrupt signer (`Statement.Bound`). That figure is not the
size of the bound. The MLWE terms cost 65.6 or 66 bits at `N = 2^64`. Take an estimate of 181 bits for ML-DSA-65's instance (core-SVP), and take the advantage as
linear in the work, which is a heuristic. The terms then leave about 115 bits if a solver works as long as the forger, and 80
with the simulator's factor `2^35`, so they lead the bound and pass 1 before `2^128` calls. Each equals a term at the masks' own
distribution (`Statement.Widened`), an instance estimated 76 bits higher. Priced there, they leave about 192 or 157 bits, and the
stock forger's term, at the same 181 bits, leaves 181 or 146. In the strong game it rests on MSIS at an estimated 176 bits, and leaves
176 or 141. If the advantage grows as the root of the work, the loss on MLWE doubles: 192 and 157 become 126 and 91, and these terms
lead under both prices.

The slips alone pass 1 at `2^61` requests for batches and `2^192` calls of the digest or the MAC, so both claims say nothing there
(`Witness.slips_pass_one`). The cause is the guess of one among many keys of 32 bytes. The proof counts five for each request and
pays the term twice, where a batch uses four keys, and one or two beside a corrupt party. At the design's rate
of about 6.5 attempts a signature, which is not proved, `2^64` signatures take about `2^61` batches of 64 attempts. There the slips
are about `2^-62` at `2^128` calls, and reach 1 near `2^190`, and the MLWE terms cost 68.3 or 68.7 bits.

**Cost.** `Queries` bounds the stock forger's signing queries by `N`. No other claim here counts steps or queries, so the rest is read
from the programs.

* The solvers against KMAC ask for 5,123,456 bytes at each read of a seed, so up to `2^29.9` bytes at one ask, and for `L` bytes at
  each use of a pad (`Statement.Labels`). They keep a table of the bytes under the keys before their own.
* All solvers play the engine's oracles, where one answer of the coin or of the weights holds `2^24` elements of the field
  (`2^32` bits). The stock and MLWE solvers run the simulator, at up to about `2^35` times the forger's calls (`Statement.Sim`).
* Under the keys that a corrupt party names, each solver computes the design's records with samplers that have no cap
  (`Rule.refused`). That they end soon on KMAC's bytes is a heuristic, and no term pays for it.
* The stock forger runs about `P` simulated passes an attempt and at most `208 P (P - 1)`, which is `2^27` at `P = 814`
  (`Statement.Online`). `N` of the MLWE solvers do the same on each earlier attempt, under a key of their own.

**What is not covered.** All that `Statement.Real`, `Statement.Wire` and `Statement.Labels` leave out. Among it: the link of signing
between two honest signers is ideal, the digests and the MACs are random oracles apart from KMAC's streams, calls are
classical, and the forger calls none of the engine's oracles before it names its pieces and pair keys. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- The three terms for KMAC as a PRF under one key. The solver number `m` runs the byte game once on KMAC's streams. It takes the
streams of the pair key that is used as number `m` from its challenge, those of earlier keys from a random function, and those of
later keys from KMAC under keys of its own. -/
def kmacTerm [EarlyRule] {F : Field₂} {M : EtaMac} {L : ℕ} (W : World) (c : Corruption) (C : Wire.Code F M L) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (strong : Bool) (B : Wire.Forger F M W) : ℝ :=
  ∑ m ∈ range 3, Common.prf W.env (fun k x => pure (kmac k x)) (Common.Channels.toOneKey kmac m
    ((toStreams e e' (splitProg W c C (wireDesign e e' L kmac) strong B)).via padReads))

/-- **Unforgeability of batches and signing under KMAC**, ordinary game. For every hash and ExpandA, code, corruption of one party
or none, and forger of the byte game with `N` signing requests and the counts `n`, `q` and `b`, the chance of a win is at most the
sum of the terms above, for `P ≥ 6` passes of the stock signer. -/
def UnforgeableKmac : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Wire.Code F M L) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (c : Corruption) (B : Wire.Forger F M (.plain H expandA))
    (N P n q : ℕ) (b : Budget), B.Counts n q → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := wireDesign e e' L kmac
  let B' := toOnline W c (sim W c (design e e' kmac) (Wire.toLink c C Fw B))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  W.Pr (Wire.game W c C Fw false B) ≤ W.euf65 true P (toStock W P B') +
    ∑ τ ∈ range N, (w (detachTest W false B' τ) - w (detachTest W true B' τ) + w (maskTest W P N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    kmacTerm W c C e e' false B + b.reads / 2 ^ 304 + slipBound F b + Wire.linkLoss n q
/-- **The same for the strong game.** A signature counts as given once its attempt opens and passes, as in
`Protocol.StrongUnforgeable`: already at step 3 where the second signer is the corrupt party, or a fixed honest party if none
is corrupt. -/
def StrongUnforgeableKmac : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (L : ℕ)
    (C : Wire.Code F M L) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (c : Corruption) (B : Wire.Forger F M (.plain H expandA))
    (N P n q : ℕ) (b : Budget), B.Counts n q → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := wireDesign e e' L kmac
  let B' := toOnline W c (sim W c (design e e' kmac) (Wire.toLink c C Fw B))
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  W.Pr (Wire.game W c C Fw true B) ≤ W.suf65 true P (toStock W P B') +
    ∑ τ ∈ range N, (w (strongDetachTest W false B' τ) - w (strongDetachTest W true B' τ) + w (nearTest W N B' τ) +
      w (strongMaskTest W P N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * P / 2 ^ 25600 +
    N * M.forgery + kmacTerm W c C e e' true B + b.reads / 2 ^ 304 + slipBound F b + Wire.linkLoss n q
/-- **One PRF term beside a corrupt party.** If a party is corrupt, the three terms for KMAC equal the term of the first solver,
which takes the streams of the honest pair's key from its challenge. -/
def OneTerm : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Wire.Code F M L) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (c : Corruption) (strong : Bool) (B : Wire.Forger F M W), c.active = true →
  kmacTerm W c C e e' strong B = Common.prf W.env (fun k x => pure (kmac k x)) (Common.Channels.toOneKey kmac 0
    ((toStreams e e' (splitProg W c C (wireDesign e e' L kmac) strong B)).via padReads))
/-- **The stock forger's queries.** For a forger of the byte game with `N` signing requests, the forger of stock ML-DSA-65 in both
bounds asks for at most `N` signatures. Its calls of the hash and its steps are not counted. -/
def Queries : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (L : ℕ) (C : Wire.Code F M L) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (c : Corruption) (B : Wire.Forger F M W) (N P : ℕ), B.Requests N → ∀ pk,
  (toStock W P (toOnline W c (sim W c (design e e' kmac) (Wire.toLink c C (wireDesign e e' L kmac) B))) pk).Calls Sum.isRight N
end Nunatak.Engine.Labels
