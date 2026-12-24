# Soundness

Lean proves, from its three standard axioms, that FAEST v3 and our variant FAEST′ are unforgeable against classical and quantum forgers, with SHAKE as a random oracle and under explicit assumptions about AES. It also proves that forgery against Potluck, the threshold protocol for FAEST′, by fewer than $t$ corrupt holders and with each presignature used once, reduces to forgery against a single signer or an attack on SHAKE or AES. This holds with an ideal MPC for all parameter sets and, for the four 128-bit sets, with the honest-majority MPC protocols themselves.

Three gaps remain.

* The main theorems with the MPC protocols fix the hash, but those for the single signer idealise it. Combining them depends on the random oracle heuristic.
* The values behind the security levels are proved for an ideal cipher or are heuristic, and applying them to AES is a heuristic too.
* The proved claims concern models written in Lean. The single signer in Rust, given its coins, and the verifier are proved equal to their models; the rest of the code is linked to the models by tests only.

The sections below set out each claim of the note's three papers, with its word and what it assumes and trusts. [The proof paper](faest-v3-security/paper.pdf) is about FAEST v3. [The Potluck paper](potluck/paper.pdf) deals with Potluck and with FAEST′, which hashes the message only into the third challenge. [The third paper](schnorr-tricks/paper.pdf) has five constructions modelled on Schnorr signatures.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| tested | Run on some inputs. |
| argued | On paper. |
| assumed | A hypothesis about mathematics or the world. |
| trusted | A tool, model or piece of code whose fault would void a claim. |
| computed, measured | A number that a program produces; timed or counted on one machine. |

A0, A1, … number the [assumptions](#assumptions) and T1, T2, … the [trusted items](#trusted-base). Names of statements omit the prefix `Faest`.

* A *presignature* means whatever a FAEST′ signer computes before it knows the message. Potluck has an MPC make presignatures, each session producing one or a *batch* of them, and the MPC shares either every node of the tree or, in the *compact form*, a short list of linear combinations of nodes. Later a *quorum* of key holders signs in two rounds.
* *Direct signing* runs the unmodified v3 signer in the MPC once the message is known.
* A signer's own application is its *caller*. The caller may store a *record* of which message it approved for a presignature. Potluck's three *rules* against double use of a presignature are (a) an agreed message, (b) a fixed quorum and (c) quorums large enough for any two to have an honest signer in common; the code calls them `external`, `allot` and `overlap`.
* A *helper* takes part in the MPC and holds no share of the key. An *owner* is a party that shared out a key of its own. *Pair keys* are the PRF keys that two signers share for the masks of the first signing round.
* In the MPC a *listing* is a program written as a list of instructions, a *check* verifies the products computed so far, and a *stream* is the randomness that parties expand from a shared seed by AES in counter mode. Products that do not depend on one another form a *layer* and take one round. A *masked* product publishes its result under a random mask, which saves rounds; with masks, two layers of S-boxes can be *paired* in one round. Larger committees multiply with *double sharings* of random values, which are dealt or expanded from seeds, and a *certification* tests new sharings for consistency.
* FAEST derives several hash functions from SHAKE, eleven in FAEST′. A hash is *random* in a theorem that models it as a random oracle, and *fixed* if the theorem holds for any function in its place. $H_5$ hashes the labels of the small garbled gates from which v3 builds its masks, and is the one that the MPC computes. The *tree* is the signer's tree of seeds, its *generator* is AES in counter mode, and $\rho$ is the signer's randomness.
* The security parameter is $\lambda$. *EM* marks the Even–Mansour parameter sets, and *f* and *s* the fast and the small ones.
* *Levels* are the numbers of queries up to which a bound has content, given a *value* for each advantage. *Single-key security* is the PRP security of AES under one key, and $\eta$ is the multiplicative slack of A2, A2\* and A7.

ROM and QROM are the classical and quantum random oracle models. In the ideal-cipher model (ICM) every bound is an average over the cipher, or for A5 holds for almost all ciphers, and says nothing about a fixed one. [Challenge.lean](lean/Challenge.lean) groups the 263 results among the 519 statements into claims that follow the tables below, and [claims.txt](lean/claims.txt) lists the other 256, which check games, models and hypotheses. The [index of statements](lean/README.md#index-of-statements) walks through the files; the papers' sections on Lean compare the constants of the formal bounds with their own.

### FAEST v3

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| FAEST v3 is unforgeable, for all twelve sets | proved | ROM; A0, A2\* or A2, and A3 for EM. From A2\* the forger may choose $\rho$ | `EufCma`, `EufCmaMU`, `ChosenRho` |
| It is strongly unforgeable | proved | the same, A4, and a verifier that rejects every string of the wrong length | `SufCma`, `SufCmaMU`, `Unmodified.SameBoundChosenRho` |
| Both hold for quantum forgers | proved | QROM; A1 in place of A0, and A5; $\rho$ uniform or constant | `QEufCma`, `QSufCma` and variants |
| Values for A0 to A5 and single-key security | proved | ICM; classical calls, quantum ones for all but A0, any number for A5 | `IdealOW`, `IdealPRG`, `IdealMU`, `IdealTree`, `IdealInj`, `IdealSPR`, `IdealPRP`, their forms `QIdeal…`, `IdealUnguessable` |
| Classical level at 128 bits and $2^{64}$ signatures, from A2\*: at most 1/2 up to $2^{121.6}$ calls to each hash and the cipher, at most 0.99 up to $2^{122.6}$, and at most $2^{-44}$ up to $2^{64}$ calls, where simulating the signer dominates | proved, given the values | the ICM values assumed for AES; or an ideal generator and only the value for A0 | `Concrete`; `LevelsIdeal` |
| Quantum levels there: at most 1/2 up to $2^{50}$, $2^{40}$ and $2^{29}$ queries to each hash, classical ones included (distinct messages, repeated messages, deterministic) | proved, given the values | [heuristic values](lean/README.md#the-quantum-figures); or an ideal generator and only the value for A1, which is the main term | `QConcrete`, `QConcreteG`; `QLevelsIdeal` |
| The paper's own quantum levels, $2^{53}$, $2^{42}$ and $2^{32}$ for FAEST-128s | argued, computed | the paper's bounds and values | proof paper, `faest-v3-security/python/bounds` |
| A relativising proof of A2\* from single-key security has a large loss or a large additive term | proved | an oracle separation, stated below | `SeparationOracle`, `SeparationTree`, `SeparationNumbers` |
| The same loss for unforgeability, unless the other terms exceed 0.03 | proved | the same; outside EM, the terms for A0 and A1 are small only by the paper's bound on time | `Separation` |
| Repairs for four steps of the specification's proofs | argued | | proof paper |
| [Three misuses](README.md#recommendations-for-signers) by a signer leak the key or much of it | tested | our signer, and for two of them the reference code | `faest-v3-security/python/misuse` |

An *ideal generator* calls an ideal cipher, while the one-way function remains AES or Rijndael, independent of it, and work on the function is not counted. FAEST and FAEST-EM-128 use the same AES in both places.

The separation counts queries, not time. For each $a\ge20$ there is an oracle relative to which single-key security holds while $n$ trees, with $2^{a+3}/\tau\le n\le2^{64}$ for $\tau$ repetitions, and $2^{\lambda-a}+\tau n$ calls break A2\*. A relativising proof whose distinguishers make $T$ calls when they run this attack therefore loses about $2^\lambda/T$ or has a large additive term. At 128 bits and $2^{64}$ trees the loss is at least $2^{44.8}$, if $T$ is the number of calls of the attack and the signer and the additive term is at most 0.02.

### FAEST′

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| FAEST′ with presignatures is strongly unforgeable, at the classical levels of v3 | proved; the levels given the values | ROM; A0, A2\*, A4, and A3 for EM; the same check of length; the ICM values assumed for AES | `PreUnforgeableClosed`, `PreConcrete` |
| It is strongly unforgeable for quantum forgers, at the lower levels below, for a key used only through presignatures | proved | QROM; A1, A4, A3 for EM, and single-key security or, for forgers with unitary gates, A2\* without multiplicative slack ($\eta=0$) | `QPrePaperForm`, `Tight.Unforgeable` |
| The same with ordinary signatures too, also for $\rho$ chosen by the forger | proved | the same, and a term for colliding leaves that single-key security bounds | `QSignRandomised`, `QSignChosen`, `Tight.WithSigning`, `QLeafClash` |
| Forging with presignatures reduces to ordinary forging | proved | classical; four hashes random and seven fixed; single-key security with a loss linear in the number of signatures | `PreToOrdinary`, `Unpredictable` |
| Strong forgeries made without presignatures transfer to randomised v3 | proved | classical, one key; five hashes random and six fixed; the loss and the hypothesis below | `BlackBox.V3.ForgeryTransfers`, `WidthZeroIsV3` |
| A signature is bound to one message, also under a malicious key | proved | classical; two hashes random | `Binding.MessageBound` |

The transfer to v3 loses about $m/2^{31}$ if the forger tries $m>2^{31}$ pairs of message and counter after one prefix of the input to the third challenge. It takes a bound on the entropy of that prefix as a hypothesis (`StemBound`), which is argued for an ideal cipher if two more hashes are random.

The quantum levels for one signer at 128 bits are proved, given heuristic values. The bound is at most 1/2 up to these numbers of queries to each hash, classical ones included.

| Use of the key | From | Queries | Theorem |
| --- | --- | --- | --- |
| $2^{64}$ presignatures | A2\* | $2^{50}$ | `Tight.Numbers` |
| the same, and up to $2^{28}$ signatures under a chosen $\rho$ | A2\* | $2^{25}$ | `Tight.SignNumbers` |
| $2^{64}$ ordinary signatures, randomised, on distinct messages | A2\* | $2^{50}$ | `QSignNumbers` |
| $2^{64}$ ordinary signatures under a chosen $\rho$ | A2\* | $2^{26}$ | `QSignNumbers` |
| $2^{20}$ or $2^{32}$ presignatures | single-key security | $2^{44}$ or $2^{38}$ | `QPreNumbers` |
| $2^{20}$ or $2^{32}$ presignatures and signatures in all, under a chosen $\rho$ | single-key security | $2^{28}$ or $2^{24}$ | `QSignNumbersPRP` |

The rows from A2\* also hold with the ICM value for it (the forms `…Ideal`), the second with $2^{27}$ signatures in place of $2^{28}$. In Potluck with an ideal MPC, static corruptions and a PRF advantage of at most 1/32, the first row allows only $2^{50}$ sessions and requests (`Tight.ThresholdNumbers`). That game shows the forger the counter in the second round, and an honest coordinator's searches and checks are not counted.

### Potluck

With an ideal MPC:

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| Potluck reduces to the single signer, for any $t$ and $n$ | proved | fixed hash, ideal key generation, fewer than $t$ static corruptions; A6, A8, A9 | `Static.Unforgeable`, `Static.QToPre` |
| The same for adaptive corruptions | proved | A8, A9 and the collision resistance in A6; the PRF is a random oracle with classical queries; no batches or compact form | `ThresholdToPre`, `QThresholdToPre` |
| Their composition with the single-signer bounds | proved | A9, and the PRF of A6 for static corruptions; ROM or QROM, which the ideal MPC also calls; in the QROM no signing outside the protocol | `ThresholdUnforgeable`, `Static.QUnforgeable`, `Tight.Threshold` |
| Direct signing reduces to the unforgeability of v3 | proved | ideal key generation, static, classical; fixed hash and A6, with a loss linear in the number of runs on a PRF keyed by the $\lambda$-bit $\rho$ (at 128 bits, 96 remain after $2^{32}$ runs and none after $2^{64}$) | `Unmodified.DirectUnforgeable` |
| The same without that loss | proved | ideal key generation, static, classical; ROM, which the ideal MPC also calls, and the assumptions of v3 | `Unmodified.DirectClosed` |

Single use of presignatures:

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| Each of the three rules gives single use | proved | all honest signers follow the same rule for a presignature; for two of the rules, (b) and (c), they keep records | `SingleUseDigests`, `Static.RulesGiveSingleUse`, `Rep3.E2E.RulesGiveSingleUse`, `Shamir.E2E.Pins.RulesGiveSingleUse` |
| Callers that all follow the same one of those two for each presignature enforce A9 against every forger | proved | records are never lost; a record is written in one step with the answer, whether or not a request that the signer refuses leaves one; ideal MPC and classical forgers, or the three-party MPC | `CallersSuffice` in each game, `Rep3.E2E.UnforgeableBehindCallers` |

The MPC protocols, and Potluck with them:

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| The three-party MPC realises the ideal one, with error $170/2^{128}$ | proved | A8, uniform streams, one static corruption, valid listings and checks | `Rep3.Three.Secure` |
| The MPC for 3 to 63 parties does, with error $200/2^{128}$ plus the success of a collision finder for its hash | proved | the same, for any static minority | `Shamir.SecureShamir` |
| Honest parties finish, or all stop with probability at most about $2^{-64}$ for each check | proved | no corruption, one identifier, fair delivery, uniform streams | `Finishes`, `RarelyStops` in `Rep3.Three` and `Shamir` |
| Among three parties that is at most about $2^{-53}$ (EM-128f) to $2^{-49}$ (128s) for a batch of 1024 | proved | the same; one product in each gate, [these schedules](lean/TESTS.md#files-checked-in-the-build), and any rule that checks early once $2^{27}$ to $2^{31}$ bits of products are unchecked; the code's rule needs [fewer checks](potluck/rust/docs/protocols/three-party.md#soundness-error) | `PresignRarelyStops`, `Rep3.Implemented.presign` |
| Step 1 of the [chain](#chain) for 2-of-3, and for 2-of-2 with a helper | proved | the four 128-bit sets, fixed hash; A6 to A9; classical or quantum; an adaptive corruption sums four static bounds | `Rep3.E2E.Unforgeable` and variants |
| Step 1 for $t$ of $n\ge2t-1$ | proved | the same; all $n$ run the MPC, in bounded batches; adaptive corruptions sum one bound for each guess of the corrupt set | `Shamir.E2E.Unforgeable` and variants |
| Explicit listings meet the hypotheses of both | proved | $H_5$ is SHAKE128; for the second, $n\le63$, batches up to 1024, unmasked S-boxes and a check after every round or $2^{28}$ products | `Rep3.E2E.TuningsExist`, `Shamir.E2E.DeploymentExists`, `ClosedDeployments` |
| They read short streams, so that for $2^{32}$ presignatures and $\eta=2^{-11}$ the term for A7 is at most the advantage against random permutations in counter mode | proved | the arithmetic of the implemented check, no check larger than the code admits, an injective counter, and the conditions for [three parties](lean/README.md#the-three-party-mpc) or [more](lean/README.md#larger-committees), among them pairs of layers only in the top seven levels of the trees (three parties), no masks (larger committees), and $n\le21$ if double sharings come from seeds (the code allows 15) | `StreamsAreShort`, `DeploymentExists`; `OurStreamsArePriced`, `SlackSuffices` in `Rep3.E2E` and `Shamir.E2E` |
| That advantage is at most $1.001\,(p+1)/2^{128}$ for $p$ calls to the cipher, and key search reaches about a third of that | proved | ICM; classical calls; at most $2^{58}$ blocks in all, as for three parties, and a weaker bound up to $2^{64}$; an injective counter; not composed with the protocols | `Rep3.E2E.IdealStreams`, `StreamKeySearch` |
| Three parties, down to ordinary unforgeability of FAEST′ | proved | the four 128-bit sets; classical, static; four hashes random and seven fixed; A7 to A9, the PRF of A6, single-key security with a loss of $112N$ for $N\le2^{32}$ signatures and $2^{80}$ queries | `Rep3.E2E.FromOrdinary`, `FromOrdinaryNumbers` |
| Universal composability of Potluck, resharing, key import inside the MPC, committees smaller than the group | argued | static corruptions, an honest majority in the MPC; A6 to A8, and A9 for resharing | Potluck paper |

*Adaptive corruptions.* The number of guesses is 16 for 3-of-5 and grows quickly. At the paper's generic values for $2^{32}$ presignatures of EM-128f, the sum exceeds 1 at 23-of-45 or 14-of-63 for classical work $2^{80}$, and at 12-of-23 or 7-of-32 for quantum forgers, with dealt double sharings. At the lengths of our listings, in batches of one, the quantum sum exceeds 1/2 at 11-of-21 (f sets) or 10-of-19 (s sets), and with seeded double sharings at 9-of-17 or 7-of-15.

*Ordinary unforgeability.* FAEST′ is assumed to be unforgeable with seven fixed hashes. No theorem discharges that assumption or gives it a value. With key search as the best attack on AES, the loss of $112N$ leaves a term of $2^{-9.2}$ at $2^{80}$ work and $N=2^{32}$.

*The end-to-end example* is Potluck for 2-of-3 with EM-128f, $2^{32}$ presignatures and classical work $2^{80}$, where key search succeeds with probability $2^{-46.8}$ (computed). Its bounds for EM-128 are proved, given the values.

* With the three-party MPC the bound is $2^{-43.09}$ if the forger divides its calls between hashes and cipher in advance, and $2^{-42.78}$ if it divides them as it runs (`Rep3.E2E.Example`). The listings must read at most $2^{54}$ blocks in all. The value for A7, assumed for AES, lies above the ICM bound and covers twice the calls that it charges. The single signer's term is among the values; for $2^{-42.78}$ it is argued, and `PreLinear` gives a larger one.
* With an ideal MPC, in the ROM and at generic values for AES, the two bounds are $2^{-43.09}$ and $2^{-42.67}$ (`ThresholdLinear`).

### The Rust code

| Claim | Word | Rests on | Theorem or program |
| --- | --- | --- | --- |
| The source of the single signer and verifier gives the keys, signatures and verdicts of the model on all inputs; only a failed search for the counter panics | proved | T6 and the scope below | `FaestRefine.Generates`, `Signs`, `SignsWithCoins`, `Verifies` in [lean/ties](lean/ties/README.md) |
| The code signs correctly and aborts on single deviations | tested | | [testing.md](potluck/rust/docs/testing.md) |
| Its single signer for v3 gives the signatures and verdicts of the reference code, and its AES, GCM, SHAKE and ML-KEM pass the published vectors for the lengths that it supports | tested | 8,192 random and extreme keys, 8,338 vectors | [testing.md](potluck/rust/docs/testing.md#comparison-with-the-reference-code) |
| Its verifier, parsers and protocols survive fuzzing under AddressSanitizer, and 81 of its 91 unsafe blocks run under Miri without a report | tested | few runs of the protocols, which are slow | [testing.md](potluck/rust/docs/testing.md#fuzzing-and-miri) |
| On the paths run, no branch, address or division of the Rust code depends on a secret; on four processors, data with many zero or repeated words shift the time of some operations by less than 0.1%, and on two of them random inputs can differ by up to two cycles | tested | nine processors, down to the stated limits | [testing.md](potluck/rust/docs/testing.md#constant-time), [bench/ct](bench/ct/README.md) |
| The calls that clear their traces, from key generation to the rounds, leave no secret in registers or on the stack | tested | release builds; not values passed or returned by value, nor the padding inside backends or behind the shared pointers of links; freed memory needs the wiping allocator | [testing.md](potluck/rust/docs/testing.md#erasure-and-durability) |
| Its communication and running times | measured | one machine, emulated networks | [results.md](potluck/rust/docs/results.md) |

The proved row covers v3 and FAEST′ for the four 128-bit sets, with SHAKE128 as the hash. It covers signing under valid keys, with $H_3$, which derives the signer's coins, hashing the key without $x$, and with supplied coins, because `generate` and `sign`, which draw them, are not translated. `SignsWithCoins` applies to FAEST′ only.

### Analogues of Schnorr constructions

For EM-128f, the third paper's [five constructions](README.md#analogues-of-schnorr-constructions) are argued and tested in the ROM against classical adversaries, under the AES assumptions with a strengthened A3 and, for the votes and the adaptor signature, an extended A2\*. Extractable votes, the restricted adaptor signature and the joint signature (with a stronger A0) have condensed proofs. Commitments in public keys and in a signature have sketches.

## Chain

1. **From the real protocol to a single signer.** A forger that corrupts fewer than $t$ of the parties, who run the MPC and the two signing rounds, becomes a forger against a single FAEST′ signer that reveals part of each signature before the message is chosen, or an attack on SHAKE or on AES in counter mode. The hash is a fixed function, and presignatures are used once. This is proved for the four 128-bit parameter sets, with three parties and with $t$ of $n$ for $2t-1\le n\le63$.
2. **From the single signer to the ciphers.** With SHAKE as a random oracle, the forger becomes an attack on one of the assumptions on AES below. This is proved for classical and quantum forgers, as is the matching step for FAEST v3.
3. **From bounds to security levels.** Each advantage is given a value. For the main levels of v3, with an ideal cipher in the pseudorandom generator, all values are proved except the one for the public key. Applying ideal-cipher or generic-attack values to AES itself is a heuristic.

No theorem composes steps 1 and 2, since one fixes the hash while the other idealises it. Lean composes step 1, for three parties, only with a different second step, which ends at ordinary unforgeability of FAEST′ (`Rep3.E2E.FromOrdinary`). The chain stops at the models, except that further theorems extend it to the Rust source of the single signer and verifier.

## Assumptions

No assumption is an axiom. Each enters a theorem as the advantage of an explicit program, an oracle of the game or a stated hypothesis, and is meant for adversaries whose cost includes their precomputation. A0 to A5, on AES and Rijndael, keep their names from the proof paper.

* **A0, A1.** The public key is one-way (A0) or pseudorandom (A1).
* **A2, A2\*.** AES is secure under many keys with hashed IVs (A2), or the opening of a tree hides its unopened leaves, over many trees (A2\*). In both, a test counts only by how far its real probability exceeds $1+\eta$ times its ideal one, which absorbs that AES repeats no block under one key. The other terms of a bound are multiplied by $1+\eta$, or under A2 by a power of it. The levels take $\eta=2^{-10}$, except that the statements `Tight…` take $\eta=0$ for the trees of presignatures. Single-key security can take the place of A2 and A2\*, with a loss that grows linearly in the number of signatures (`EufCmaPRP`, for existential forgery); at 128 bits this makes the bound vacuous beyond $2^{51}$ to $2^{53}$ signatures (computed).
* **A3.** For the Even–Mansour (EM) parameter sets, it is hard to name a leaf commitment that has two seeds. This is not efficiently falsifiable.
* **A4.** The generator of the tree is second-preimage resistant. The quantum theorem in the proof paper relies on a weaker form, A4′, which is not stated in Lean.
* **A5.** The first correction vector of a signature, the first published difference between the repetitions' values of $u$, is hard to guess. In Lean only the quantum theorems for v3 assume it, at values too small to test.

The protocol and its MPC add four.

* **A6.** SHAKE is a pseudorandom function under a secret key, and is collision resistant.
* **A7.** AES-128 in counter mode is pseudorandom under many keys, again up to a factor $1+\eta$. The factor absorbs that a stream repeats no block, as long as the streams are short: $\eta=2^{-11}$ does so if the squares of their lengths in blocks add up to at most $2^{116}$ (`DistinctBlocks`, `SlackAbsorbs`). The end-to-end example takes this $\eta$; with $\eta=0$ and batches of 1024 it would gain a birthday term of up to $2^{-45}$. For the advantage that remains, the Potluck paper argues a value with an ideal cipher for classical calls. For quantum calls it has only the reduction to single-key security, which loses the number of streams. At the lengths of our listings and for $2^{32}$ presignatures, its value for static corruptions stays below 1/2 up to $2^{38}$ calls for 15 parties with seeded double sharings or 63 with dealt ones. In the worst case, batches of one with nobody corrupt, it exceeds 1/2 for the s sets from 20 seeded parties on.
* **A8.** The channels for everything but the two signing rounds (the MPC, pair keys, dealt shares) are private and authenticated, and the parties agree on each other's identities.
* **A9.** Single use: no presignature has complete requests for two messages, where a request is complete once every member of its quorum that is never corrupted has answered the first round.

## Trusted base

The proved claims presuppose T1 to T4. T5 concerns only the tests. The claim about the Rust source presupposes T6 and the Lean kernel.

* **T1, the kernel.** Lean 4.34.1, its three standard axioms and its core library. The proofs use no `sorry`, `native_decide` or further axiom; no statement depends on a partial or opaque definition of ours. The check script replays every theorem in Lean's built-in kernel and in two further kernels, con-leche and nanoda, as shipped with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0). Both accept all theorems and refuse planted faults. They read the proofs through Lean's exporter, from the same release, with [a few lines changed](../../tools/lean/README.md#other-kernels).
* **T2, the statements.** The four `Spec` folders must say what the specification and the papers mean. They hold 27,100 lines, tables included, outside the `Laws` subfolders, whose proofs are passed to definitions as arguments and can be skipped. The same holds for three files of [note 000014](../000014-standards/README.md), `Basic`, `Fips197` and `Fips202`, which define AES and SHAKE128. The audit checks that all these files import nothing beyond each other and core Lean; [claims.lock](lean/claims.lock) records a hash of each statement with the definitions under it.
* **T3, the efficiency of reductions and simulators.** The model counts oracle calls and leaves computation unbounded, so efficiency is confirmed by reading. The statements `Resources` bound the oracle calls for v3 and the single FAEST′ signer, and some kinds of call for the protocols. Cipher calls are counted only in the ICM theorems, which cover v3 and the streams of the MPC. The quantum reductions query the oracle free of charge and read tables of up to $2^{79}$ entries in superposition. Runs of the reductions for v3 at 128f and EM-128f show that none searches for the key on the paths taken.
* **T4, the constant tables of v3** (7,700 lines). The specification does not print them; we regenerate them from its Appendix B. They meet the hypotheses of the theorems (`RegenTablesOK`, `RegenTablesInjectiveIrreducible`), and a script compares them with the reference code.
* **T5, the compiler.** Test vectors are signed by compiled code with a faster AES in the generator, and the MPC runs on a copy of the definitions with faster arithmetic and caches.
* **T6, the translation of Rust.** The meaning of the source is given by Charon, Aeneas, its Lean library (edited for our version of Lean, with Mathlib), and our models of the crate tf-core and of `OnceLock`, `black_box` and `trailing_zeros`. The statements have 70 further lines; all three kernels accept their proofs. [lean/ties](lean/ties/README.md#what-is-trusted) lists what is trusted, with its tests.

### Models

AES and SHAKE128 are those of [note 000014](../000014-standards/README.md). The models of probability, quantum computation, Rijndael and the network are defined on core Lean. [Note 000222](../000222-security-games-against-vcvio/Games/N000006/README.md) ties many of the definitions to outside references.

* It equates the programs, probabilities, budgets and random oracle with those of the library VCVio, and existential forgery, one-wayness, the real PRP game and collisions of a fixed hash with its experiments. The terms for a PRF under many keys are sums of VCVio's advantages under one key.
* It proves the ideal cipher and the random permutation equal to Mathlib's uniform laws.
* It proves that the presignature game, the existential threshold games and, with a dealt key and a fixed hash function, the static existential games with the two MPC protocols contain existential forgery.

Its table lists the games without such a proof. Beyond that, trust depends on reading the definitions, on statements that fix what each game, budget and oracle does, and on the tests in [lean/TESTS.md](lean/TESTS.md).

As a random oracle, SHAKE is one oracle with a tag for each hash function. Domain separation holds by construction, and the bounds have no term for the sponge. For $N$ classical calls to the permutation of SHAKE128 that term is about $N^2/2^{257}$, which lowers the levels by less than a tenth of a bit if queries are read as such calls. For quantum forgers the estimate in the proof paper costs about one bit, with a simulator whose time is quadratic in the calls, and at 128 bits and $2^{64}$ signatures it keeps the bound above about $2^{-10}$. Signing queries are classical. [Note 000012](../000012-pq-zcash/notes/quantum-proofs/quantum-oracle-kit.md) has its own Lean proofs of the lemmas on quantum oracles.

In the MPC, the listings for presigning compute $H_5$ if it is the SHAKE128 of FIPS 202 (`PresignListingValid`); the other hashes are arbitrary there. Since the streams are AES in counter mode without an end, they are defined here rather than as the encryption of a message in SP 800-38A.

### Loop bounds

Programs are finite, so each loop has a bound, which matters if reaching it could leave a claim empty. [basis.txt](lean/basis.txt) classes the recursions on a number under the statements; the check fails if it finds one unlisted.

| Loop | Bound | Behaviour at the bound |
| --- | --- | --- |
| The signer's search for a counter | $2^{32}$, the scheme's 32-bit counter | Signing fails and the message counts as signed. This is rare, as shown below. |
| The simulators' copy of it (`sampleUntil`) | $2^{32}$ | The same, so the bounds need no term for it |
| Searches and caps inside reductions (`second`, `collect`, `candidatesCapped`, `overrideCap`) | fixed by the proof | The reduction gives up or stops testing, and the bound includes that loss |
| Multiplication and reduction of polynomials | the bit length of an operand | Not reached, for a non-zero modulus (`PolyProduct`, `PolyRemainder`) |
| Back substitution for paired layers of S-boxes, and the folds by which a check shortens its vectors | seven steps; a list of fold sizes | Enough, since the listings and the plans of their checks are valid (`PresignListingValid`, `ImplementedPlanValid`). The list gives at most five folds, all that the code allows, and the checks of `StreamsAreShort` and `DeploymentExists` need no more (`EarlyChecksAreNeeded`). |
| Lazy sampling of a permutation | $2^{128}$ blocks | Not reached: the reductions request few blocks (`Resources`) |
| Key generation in the MPC | 64 candidates, as in the protocol and the code | No key is generated, with probability $4^{-64}$ (`KeyGenLaw` in `Rep3.E2E` and `Shamir.E2E`). The bounds hold for any number of candidates. |
| Bits read from a stream in the MPC | none in the forgery games; the length of the uniform streams in the other statements | Not reached by a valid listing. Ours are valid at lengths for which $\eta=2^{-11}$ suffices in A7, for $2^{32}$ presignatures and up to 63 parties, or 21 with seeded double sharings (`OurStreamsArePriced`). |

A search for a counter fails only if all $2^{32}$ counters are rejected after some prefix, the part of the hash input before the counter. A hash with no such prefix *has counters*. That SHAKE has counters rests on the random oracle heuristic.

* With a random oracle and any number of queries, classical or quantum, some call fails with probability at most $2^{-3000}$ for v3 and direct signing (`SomeSignFailsUnbounded`, `QSomeSignFails`, `DirectStuck`, `DirectFails`) and $2^{-2600}$ for FAEST′ and the second round of Potluck with an ideal MPC (`PreSomeSignFails`, `QPreSomeSignFails`, `Round2Fails`, `Static.Round2Fails`).
* Under a fixed hash that has counters no call fails, in these games and in those with either MPC protocol (`NoSignFails`, `DirectFails`, `DirectNotStuck`, `QPreSomeSignFails`, both `Round2Fails`, both `E2E.NoCallFails`).
* An event that needs a hash without counters has at most the same probabilities, also if only some hashes are random and the forger is classical (`FewHashesLackCounters`, `FewMixedHashesLackCounters`, `Rep3.E2E.OracleCallFails`).
* In the variants of v3 with a wider counter in `BlackBox.V3.ForgeryTransfers`, the signer still tries $2^{32}$ counters. It obeys the bound for v3 against classical forgers, also with six hashes fixed, and never fails under a fixed hash that has counters (`WideSignFails`).

## Limitations

**Outside the games.** The games do not model several keys, a key used under two parameter sets or two schemes, free precomputation, side channels and faults. A signer uses its own public key and the least admissible counter, and its randomness $\rho$ has $\lambda$ bits, as in Figure 8.2 of the specification; the reference code accepts any length. The honest parties of Potluck draw fresh seeds and keys, never run two sessions under one identifier and are never reset to an earlier state, and the owner of an imported key is never corrupted. The end-to-end theorems do not cover key import inside the MPC, resharing or direct signing with a real MPC.

**Argued only.** This covers every result missing from the papers' sections on Lean, including exclusive ownership, the classical theorems from A1, running times in the separation, the quantum version of the reduction to ordinary unforgeability and direct signing against quantum forgers.

**Listings and code.** The Lean listings follow the Potluck paper and, where the paper says nothing, largely the code. They depart from the code in these ways.

* *Products.* Their circuit for the constraints has roughly a quarter more products (`lean/Rep3/Test/ConstraintCount.lean`). The code sends some masked products in an order that a valid listing does not permit. They share one round, so this only permutes bits of messages and pads (argued).
* *Layers and checks.* In the stream-length bounds, a check records one product per gate; three parties cut a layer after $2^{25}$ products. The code has gates for whole inversions and rows of $\chi$. Rather than cutting any layer, it runs unmasked AES on the keys in turns, with roughly $2^{25}$ S-boxes per layer. With three parties it checks early beyond 256 MiB of records, which hold between $2^{27.4}$ and $2^{30.2}$ bits of products if the lanes are full (computed). Larger committees check beyond 112 MiB, where Lean checks after every round or $2^{28}$ products.
* *Settings.* The code trades traffic for rounds at a [round price](potluck/rust/docs/protocols/fewer-rounds.md). For three parties, stream lengths are bounded at the prices 0, `low` (the default of `tfaest`) and `high`: `SettingsFit` checks the choices of masked and paired layers that a Rust test reads from the code for one presignature, and it is argued that other batches and IVs only widen the layers. Once the price reaches roughly 484,500 bytes, the code can pair layers below the seventh level, and stream lengths there are measured rather than bounded. For larger committees, the price 0 is the only one with bounds.
* *Layout, three parties.* The code orders, pads and splits its messages differently and reads its streams in that order ([replay](lean/TESTS.md#the-three-party-mpc)). Since these changes are injective, uniform streams stay uniform and an adversary can undo them (argued).
* *Layout, larger committees.* The layout of streams, masks, kings, certifications and the hash is a setting of the model. For the programs tried, the code's layout satisfies the theorem's conditions on it ([replay](lean/TESTS.md#the-mpc-for-larger-committees), tested). The code orders, pads and splits its messages differently, and the peers also contribute to the seed of a private stream (argued).
* *Steps without a listing.* Paper arguments cover the rounds in which the parties compare the first two challenges, the session identifier derived from nonces and one empty message. Key shares that enter the MPC with their Lagrange weights have a layout (`Rep3.E2E.WeightedShares`) but no listing.

## Evidence that the statements have content

Each model is described below with the evidence for it and with what neither Lean nor the tests show. The details are in [TESTS.md](lean/TESTS.md).

**Probability and oracles** are finite trees of coin tosses and queries, with exact rationals and lazy sampling. The oracle is a function with uniform, independent answers (`GamesSanity`).

**Quantum programs** act on a finite register with rational amplitudes, by gates that never increase the norm. Classical forgers get the classical game (`QExtends`), one query solves Deutsch's problem, and Grover's search runs on tiny oracles. [Note 000222](../000222-security-games-against-vcvio/Games/N000006/README.md) proves that a forger with complex amplitudes has a rational form within any ε in the forgery, presignature and threshold games, also with orthogonal gates and, in the forgery games of v3, with calls to an ideal cipher in superposition. As a result, the bounds listed in its table hold for such a forger up to ε, under the assumptions on the reductions of the form used. It is not shown that the reductions may be applied to the forger with complex amplitudes itself.

**AES and Rijndael.** Note 000014 gives the evidence for AES. Three vectors from FIPS 197 and one for counter mode test the order of bytes. The faster AES of T5 agrees on 60 inputs. FAEST-EM-192 and FAEST-EM-256 use Rijndael with blocks that FIPS 197 does not define. Rijndael is transcribed from the specification, and its rounds give the witness for all sets. With four columns it is AES (`RijndaelIsAES`). For the larger blocks the evidence is the signature vectors. Without these the proofs would miss a wrong row shift, common to cipher and constraints.

**The ideal cipher** is a uniform permutation for each key, with classical and superposition calls (`IdealCipherUniform`). Key search nearly reaches the classical bounds, and one superposition call beats a classical one (`QCipherGrover`). Quadratic growth of the quantum advantage is not shown.

**FAEST v3** is the specification's pseudocode, on bit strings. 36 vectors equal the reference code's bytes, and so do two in which the counter of the PRG wraps. 60 signatures, five per set, that fail one check each are rejected. `Correctness`, `ConstraintsExact` and `KeyLoop` are proved.

**FAEST′** is v3 with the message moved to the hash of the third challenge. It agrees with 24 vectors from our two Python implementations of v3, edited to FAEST′, 8 from Rust, and the 12 stored with the Rust code. There is no third-party code to compare it with.

**The games for forgery** are the textbook games plus the Potluck paper's games for presignatures and groups. A forger with the key wins, $t$ corrupt parties forge, budgets are counted precisely, superposition queries are answered (`QEmbeds`, `HashingForgers`), and the quantum bounds for FAEST′ fail without their terms for A1, A3 and A4 taken together. For FAEST′ and Potluck, none of this covers superposition mixed with calls to signers.

**The games for the assumptions** define advantages of programs and state A5 as a hypothesis or as a game. Trivial adversaries have the expected advantage. For forgers that give up, the assumed values hold together, in some quantum figures given a value for AES ([witnesses](lean/TESTS.md#files-checked-in-the-build)). Whether the values hold for AES is not shown. No witness for the quantum figures takes both presignatures and ordinary signatures, or has queries that trigger the one-qubit tests inside the reductions. A5 as a hypothesis has no witness below 1 for AES.

**Potluck** is the protocol as the Potluck paper specifies it, with the MPC as an arithmetic black box. Over 33 runs of the Rust code, 13 of them with a deviation, the parties, the black box and the coordinator send the code's bytes and refuse what it refuses. In the adaptive game eleven rules are removed one by one, each with an attack. The reductions are also run. Neither Lean nor the tests cover the code's messages outside the black box and the signing rounds, the values its masked products publish, or import and resharing beyond the key check and the shares that result.

**The three-party MPC** runs listings over queues that the adversary schedules. Seven broken protocols provably fail, bad listings are invalid, and a leaking protocol beats the end-to-end bound. A stream that is too short is invalid, while one that is too long, or has a repeated counter, can be told from a uniform one (`StreamsAreNeeded`, `LongStreamsLose`, `RepeatedCounterShows`). Without early checks a batch of $2^{19}$ exceeds what the code admits to a check (`EarlyChecksAreNeeded`); counting one product per gate, a batch of 1024 already does. The tests run the protocol with 42 deviations, and the end-to-end game over an insecure stand-in. In 176 runs of the Rust code, 168 of them with a deviation, the honest parties send the code's bytes and stop when it does.

**The MPC for larger committees** is modelled in the same way, using Shamir sharings. With two or three members, leaks, wrong outputs and a reused double sharing provably fail, for simulators that output no hash collision. An honest run produces the single signer's valid signature unless the MPC stops, no key is generated or no counter works. Across 218 runs of the Rust code with between 3 and 21 members, 203 of which had a deviation, the replayed honest members send the code's bytes and stop when it stops. Deviations among more than seven members and a refill, within a check, of the stock of certified random values are not run. Neither MPC is compared with the code on the circuits for key generation and presigning.

**Mutants.** Of 1,222 wrong edits of the definitions in the `Spec` folders, 1,187 are refused by a test, a witness or a proof; the other 35 survive, each with a stated reason ([mutants](lean/TESTS.md#mutants)). For most edits, that a statement becomes false was judged from the definitions without proof; the constants and ranges inside the statements are checked by reading only. Of 9,675 mutants of the Rust code that build, 451 pass all tests, and each is listed with its reason ([mutants](potluck/rust/docs/testing.md#mutants)).

## Reading guide

`Wire.lean`, `Games.lean` and `Statement.lean` in `lean/Faest/Spec` contain the main classical games and statements for v3 in about 400 lines, and `Scheme.lean` contains the scheme. [lean/README.md](lean/README.md) points to the files for the other parts.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists what the commands need.

    ./check.sh quick      # the tables of both security papers, the prototypes, generated files, stored records
    ./check.sh one        # the smallest claim, from source: a signature is bound to one message
    ./check.sh full       # all tests, sanitizers, taint tracking, and the proofs in three kernels
    ./check.sh mutants    # wrong edits of the code and of the definitions, which tests or proofs must refuse
    ./check.sh timing     # timing tests on this processor
    python3 faest-v3-security/python/check_reference.py path/to/faest-ref   # tables and vectors against the reference code

Each stage prints a verdict; the last line is `PASS`, `FAIL` or `INCOMPLETE`. `LEAN435` names the folder of the unpacked release, and `FAEST_REF` a build of the reference code. The full check runs for roughly ten hours. [results](results/) holds the stored runs, each with a hash of the files it was made from.
