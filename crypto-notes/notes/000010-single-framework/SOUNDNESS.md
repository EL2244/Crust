# Soundness

Lean proves the realization theorem, the reductions to games of the single-party schemes for 17 of the 22 rows of the paper's table of instances, the MPC layers, the variants and extensions and the test of configurations, each for the cases that the tables below state. The proofs use nothing beyond Lean's three standard axioms, its core library and, for named curves, SHA-2 and signature standards, the Lean package of [note 000014](../000014-standards/).

The claims concern abstract protocols: parties, an adversary controlling the network, and the ideal resources the parties are built on. No implementation accompanies the note. The reader should keep four things in mind throughout.

* Shares, masks, pads and tags are ideal or come from a trusted dealer (A1, A2).
* The hardness of the single-party games is assumed (A4).
* Because the model has no running time, the efficiency of simulators and reductions is trusted (T3).
* Being one-sided, realization is to be read alongside the theorems that systems do not stop and that sessions complete ([evidence](#evidence-that-the-statements-have-content)).

[Claims.lean](lean/Claims.lean) prints the statements of the 383 security results, and [Evidence.lean](lean/Evidence.lean) does the same for 617 results on completeness, witnesses, counterexamples, call counts and game values. The files lean/Frm/Test\* that [claims.txt](lean/claims.txt) names hold 503 tests of definitions on small systems.

## Claims

### Terms

| Word | Meaning |
| --- | --- |
| proved | A named theorem that Lean's kernel accepts from its three standard axioms. |
| argued | The [paper](paper.pdf) gives at most a sketch of the argument. |
| assumed | A hypothesis about mathematics or the world. |
| trusted | A tool, model or piece of code whose fault would void a claim. |
| quoted | Taken from the literature. |

The paper marks proved, argued and quoted claims *Lean*, *sketch* and *cited*, and open questions *open*. A1, A2, … number the [assumptions](#assumptions) and T1, T2, … the [trusted items](#trusted-base). Every proved claim depends on T1 and T2, plus T3 if it has a simulator or a reduction. The column *Rests on* lists the assumptions that the named statements contain; where the MPC layer is a hypothesis with error $\delta$, the layer's row adds its own, and A2 denotes the ideal source of key and presignatures. The [chain](#chain) shows where the assumptions enter. Names belong to the namespace `Frm`, except those that begin with `Comp` or `Skel`.

The [README](README.md) introduces the numbers $N$, $T$, $f$ and $e$, allowed sets, approvals, sources, programs, slots, the resource for openings, the parties' protocol and the ideal execution, MPC layers, tags, pads, sums, variants, extensions and configurations. Sections 2, 3 and 6 to 8 of the paper define them. The tables also use the terms that follow.

| Term | Meaning |
| --- | --- |
| standard source, standard program | In a standard source one record is the key, and each of $n$ others is a presignature, the values prepared for one session. A standard program runs on such a source, each slot names the key and at most one presignature that no other slot names, and it meets the further conditions of Section 3. |
| simulation condition | All opened values can be simulated, within distance $\varepsilon$, from the public data, the input and the output of the single-party scheme. With a public part the bound is required for each presignature, except in the claim that names an average. Two presignatures with the same data and the same law of the output but different opened values then force $\varepsilon\ge1/2$ (`Pre.FinSimOn.floor`). |
| key by key | A realization holds for each fixed key, with the same simulator for all keys. |
| guard | A test on whose failure the program stops. For a scheme that meets the simulation condition only on some inputs, a guard is *sound* if it admits no other input, and its soundness error is the probability that it admits one. |
| resource for shares | It hands each holder its share of a record. |
| ordinary dealer, committee | The ordinary dealer hands out uniform sharings and does not know the corrupt set. A committee is a group of parties that holds one sharing. |
| dealt tag, mask | A dealt tag is a one-time MAC under a key from the dealer, or a uniform value for each message. A mask is a uniform value that hides one opened value or claim. |
| delivery, cap | A delivery is a call in which the adversary gives a party messages to test, echoes included. Some systems with MACs stop at a cap of $q$ deliveries. MACs have $\lambda$ elements of a finite field $\mathbb K$. |
| local program, split | A local program is the steps of one signer that draws its own nonces, as in FROST. A dealing of the key splits if it is an independent secret plus a part that the adversary may know, and corrupt shares depend on that part only. |
| valid | Accepted by the decidable test of configurations. |
| classes | Schemes are grouped by what they open. The *evaluation* class (BLS, ElGamal) applies the key to a public value, with added noise for LWE decryption. In the *inversion* class (ECDSA, BBS, Boneh–Boyen) slots hold inverses or masked products. In the *selection* class (LMS, XMSS) a hidden value is opened first, and its hash with the input selects entries of a stored table. |

### Core theorems

| Claim | Word | Rests on | Theorems |
| --- | --- | --- | --- |
| Realizations compose in series and in parallel, also against one distinguisher | proved | none | `Comp.Realizes.serial`, `Comp.Realizes.parL`, `Comp.RealizesAt.serial`, `Comp.RealizesAt.parL` |
| The protocol realizes the ideal execution, with error 0 over openings and $\delta$ over an MPC layer | proved | A3, A5 | `run_realizes`, `master`, `master_at`, `layer_at` |
| Simulation from the output gives the oracle, or the scheme with presignatures, key by key with error $n\varepsilon$ | proved | A2, A3, A5 | `Std.sim_realizes_key`, `Pre.pre_realizes_key` |
| The same, and the bound on forgery, if the distance is an average over the presignatures with a given public part | proved, also with openings moved to preprocessing; not for guards, variants, other extensions and adaptive corruption | A2 to A5 | `Pre.avg_realizes_key`, `Pre.engine_avg_at`, `Pub.published_avg`, `Pub.published_bbs` |
| A forgery is a forgery in the single-party game, up to $\delta+n\varepsilon$ | proved | A2 to A5 | `Ev.engine_cma_at`, `Pre.engine_pre_at` |
| Guards with a soundness error; schemes that meet the simulation condition only on some inputs, with a term for approving another | proved | A2 to A5 | `Std.forge_guard_at`, `Std.forge_approved_at`, `Pre.forge_guard_at` |
| Games that hide a bit and do not stop transfer up to $2(\delta+n\varepsilon)$ | proved for one challenge, no public presignatures and a layer that realizes its interface key by key, without the terms for guards and restricted approvals; many challenges argued | A2 to A5 | `Sec.engine_secret`, `Sec.engine_secret_at` |
| Levels TS-UF-0, 1 and 4, with signers counted at approval | proved; level 4 counts one session only if inputs carry a session identifier, and this form is proved for presignatures with no public part | A5; A2 to A5 for level 4 with session identifiers | `Ev.levels`, `Ev.level4_requests_at` |
| A re-randomized commitment reduces to key-only forgery | proved | A2 to A5 | `Sig.seeded_ko`, `Con.offs_ko` |
| Local programs on a dealing that splits reduce to one machine, which takes the known part from the adversary or draws and shows it | proved | A1 to A3, A5 | `Con.con_realizes_key`, `Con.drawn_realizes_key`, `Con.shamir_splits`, `Con.pieces_split` |
| Round counts | proved as rounds of deliveries; rounds of messages argued | A3, A5 | `Live.complete`, `Live.rounds_needed` |

### Instances

| Instance | Word | Rests on | Theorems | What Lean leaves out |
| --- | --- | --- | --- | --- |
| BLS, DDH-based PRF, ElGamal | proved | A2 to A5; A1 for the PRF and ElGamal | `Ev.bls_engine`, `Sec.prf_secret`, `Sec.elgamal_secret` | a validity test under which ElGamal is IND-CCA secure, a game in which honestly generated ciphertexts are decrypted |
| RSA-FDH, Paillier | proved | A1 to A5 | `Dl.rsa_dealt`, `Dl.pai_dealt` | Shamir's scheme for groups of unknown order, a game that hides a bit for Paillier |
| Schnorr, EdDSA, BIP 340, ECVRF | proved | A2 to A5 | `Sig.late_engine`, `Sig.eddsa_wide`, `Sig.bip_engine`, `Sig.vrf_engine` | derived nonces, keys with an odd point, cofactors in ECVRF |
| Schnorr with a public $R$ shifted by a stored seed | proved | A2 to A5 | `Sig.seeded_engine`, `Sig.schnorr_seeded` | |
| Schnorr with two nonces | reduction proved, game quoted | A2 to A5 | `Sig.pair_realizes` | a bound on the game |
| FROST2 | reduction to one machine at TS-UF-0 proved; adapting the one-more-DL analyses to an adversarial known part argued; their bound, which rewinds and loses a square root, quoted | A1 to A5 | `Con.twoNonce_forge` | a bound on the game; levels above TS-UF-0 |
| ECDSA with $R$ opened after the message | proved | A2 to A5 | `Inv.ecdsa_std_cma`, `Inv.ecdsa_256` | the group law of the curves |
| ECDSA with public $R$, with or without a seed | reduction proved, game quoted | A2 to A5 | `Inv.ecdsa_pre_engine`, `Inv.ecdsa_rerand_engine` | a bound on the games |
| BBS, BBS+, Boneh–Boyen | proved | A2 to A5 | `Inv.bbs_secure`, `Inv.bbsPlus_secure`, `Inv.bb_weak`, `Inv.bbStar_secure` | a bound for $(x+m)^{-1}P$ on adaptively chosen $m$; a bound on the game with presignatures for BBS with a public exponent; bounds for fixed generators (the cited ones are for generators drawn at random, `Ev.weak_drawn`, `Ev.cma_drawn`) |
| LWE decryption | proved | A2, A3, A5; uniform flooding noise, and a sound guard or a term for it | `Ev.Lat.realizes_key`, `Ev.Gev.guarded`, `Ev.Gev.within` | a concrete bound on the guard term for a specific practical guard, a sound guard that hides the plaintext, a game in which honestly generated ciphertexts are decrypted, noise added by each party |
| UOV, MAYO | proved | A2 to A5 | `Oil.oil_cma`, `Oil.uov_mayo_key`, `Oil.capped_cma`, `Oil.uov_uniform` | derived vinegar values, keys expanded from seeds, the probability of full rank for MAYO, the message digest and the derived salt of MAYO |
| Selection; LMS and XMSS | proved | A2 to A5 | `Pre.sel_realizes_key`, `Pre.Lms.bound` | linear maps other than projections and random oracles between the hidden value and the digest (the selection signatures of note 000008 allow both), several trees, a bound on the game with leaves in adversarial order ([note 000011](../000011-bitcoin-upgrade/appendices/g-many-keys.md) proves one on paper and in Lean, with random oracles, for a family that includes SHRINCS, a hash-based scheme proposed for Bitcoin) |
| Commit and reveal | proved | A1 to A5 | `Con.std_ko`, `Con.std_alg`, `Con.rounds_eddsa` | a realization of the commitments |
| FAEST′ (FAEST with the message hashed last), MQOM, SDitH | argued here; proved for Potluck, the threshold protocol of notes [000006](../000006-faest/SOUNDNESS.md) and [000008](../000008-threshold-mpc-in-the-head/lean/), in their own model | | | |
| TDH2, two forms of ML-DSA | quoted | | | |
| Lattice signers that reject locally | bounds for the protocols quoted; their fit to the machine that draws the known pieces argued | | | the signers as local programs, masked responses, checks that discard keys, key generation among the parties |

### MPC layers, variants and extensions

| Claim | Word | Rests on | Theorems |
| --- | --- | --- | --- |
| A dealer of uniform sharings realizes the resource for shares | proved for dealable sources | A2, A5 | `Dl.dealerN_realizes`, `Dl.dealer_near` |
| Openings on linear sharings by sets; by quorums for Shamir sharings on the ordinary dealer with quorums of at least $2f+1$ | proved | A1, A2, A5 | `Lss.lss_realizes`, `Dl.open_ordinary`, `Dl.quorum_ordinary` |
| Openings with pairwise MACs, error $q\lvert\mathbb K\rvert^{-\lambda}$ for $q$ deliveries | proved; on the dealer for Shamir's scheme in one committee | A1, A2, A5 | `Mac.openings_le`, `Mac.mac_field` |
| Unchecked last opening | proved | A1, A2, A5 | `Lss.last_bare`, `Mac.last_dealer_field`, `Tag.lastMac_ordinary` |
| Plain, verified and conditional sums | proved; conditional sums for values and claims in $\mathbb K^\ell$ over a finite field | A1, A2, A5 | `Sum.sumsPair_ordinary`, `Mac.Vs.vsums_le`, `Sum.vec_gate_ordinary` |
| Pads and tags from dealt values | proved, tags for the layers named in A1; expansion by a PRF argued | A1, A2, A5; A3 and A4 for `Tag.rsa_tags` | `Sum.padPair_realizes_all`, `Sum.quadPair_realizes_all`, `Tag.opens_ordinary`, `Tag.sums_ordinary`, `Tag.opens_whole`, `Tag.rsa_tags` |
| Slots for the inversion class from an ideal arithmetic black box | proved for slots without a public part: those of ECDSA and Boneh–Boyen, those of BBS and BBS+ at depth 2, and the stored inverse of BBS with $x+\theta\ne0$ | A2, A5, the black box; A3 and A4 for `Inv.bbsInv_secure` | `Inv.ecdsa_couples`, `Inv.masked_couple`, `Inv.masked_sources`, `Inv.bbsInv_secure`, `Dl.box_shared` |
| Late signer sets, resets and quorums; the bound on their sizes is exact | proved | A3, A5 | `Late.quorum_engine`, `Late.meets_of_count`, `Late.meets_tested`, `Late.Twice.late_exact`, `Late.Twice.quorum_exact` |
| Sums in place of the echo, also with late sets | proved | A3, A5 | `Ad.W.mix_engine`, `Sum.sum_once`, `Late.Sum.sum_engine` |
| Conditional release, with masked steps down to the scheme | proved | A1, A3, A5; A2 and A4 down to the scheme | `Sum.gated_realizes`, `Sum.masked_cma`, `Sum.schnorr_gated` |
| Openings moved to preprocessing, resharing | proved | A5; A1 for resharing; A2 to A4 for `Pub.published_pre` | `Pub.publish_of`, `Pub.published_pre`, `Key.reshare_any` |
| Derived keys, shared preprocessing | proved, for a pool with a sum of advantages over the keys and, on Shamir or MAC openings, one sharing of each slot; no bound for ECDSA under tweaks or for a pool with public presignatures | A2 to A5; A1 for `Key.pool_dealt` and `Key.pool_mac_dealt` | `Key.derive_slots_engine`, `Key.sigma_derived_ko`, `Key.pool_secure`, `Key.pool_dealt`, `Key.pool_mac_dealt` |
| Adaptive corruption: realization and transfer of bounds on forgery | proved | A3, A5 (state); A4 for `Ad.adaptive_any` | `Ad.engine_adaptive`, `Ad.adaptive_any` |
| Adaptive Shamir openings with a solver for linear systems; in a group, a simulator would compute discrete logarithms | proved, with a solver of cubic time (linear time is argued); the obstacle for a source with one record and any public data | A1, A2, A5 (state) | `Ad.Eng.shamirLe_plain`, `Ad.Eng.plain_field`, `Ad.Eng.All.shamir_wall_plain`, `Ad.Eng.All.nonce_wall` |
| Adaptive sums and verified sums, error $q/\lvert\mathbb K\rvert$ | proved for ideal pairwise pads, $\lambda=1$ and ideal tags; dealt tags add their error | A1, A2, A5 (state); A3 and A4 for `Ad.Pad.schnorr_uncapped` | `Ad.Pad.shares_sums`, `Ad.Pad.shares_vbox`, `Ad.Pad.tagged_vbox`, `Ad.Pad.schnorr_uncapped` |
| Valid configurations realize the ideal execution | proved | A1 to A3, A5 | `Arr.arrangement`, `Dl.arrangement_dealt`, `Arr.gives_key` |
| Valid configurations do not stop, and their sessions complete | proved on the dealer; with claimed steps, up to the first false claim | A1 to A3, A5 | `Arr.live_dealt`, `Arr.complete_dealt`, `Arr.trace_dealt` |

## Chain

A bound for a threshold protocol is a chain of four links.

1. Shares, tags, pads and MACs realize the resource for openings or for sums. This is proved for dealable sources and shares from the ordinary dealer (A1, A2), for Shamir's scheme in one committee if there are MACs. Other cases assume a dealing in which the adversary chooses what corrupt parties see. The error is 0 for values in a finite module, with ideal tags and no MACs. MACs and dealt tags each add $q\lvert\mathbb K\rvert^{-\lambda}$ for $q$ deliveries. Shares over the integers, as for RSA and Paillier, add a statistical distance and, with dealt tags from a set $\mathcal T$, $q/\lvert\mathcal T\rvert$. A protocol that prepares the shares instead enters as a hypothesis with its error $\delta$. This may be an error against the one distinguisher consisting of the adversary, the game and the parties, which is proved for the parties' protocol itself and argued for variants, extensions and adaptive corruption.
2. The parties' protocol, or a variant of it, realizes the ideal execution of the program. This is proved with error zero, for the protocol itself on all programs and sources and for the variants under the stated conditions.
3. The ideal execution realizes the single-party scheme as an oracle, key by key with one simulator, or else reduces to a game of that scheme. The proof covers any standard program that satisfies the simulation condition, and the table of instances records the status of each instance.
4. The single-party game is hard (A4). Each bound has a term for the success probability of an explicit adversary in this game.

A3 and A5 describe the hash function and the corruptions in the first three links. No link ties the chain to code or to a processor.

## Assumptions

These are not axioms. Each shows up as a resource in a statement, as a hypothesis of a theorem, or as a term in a bound.

* **A1.** Tags, pads, masks, commitments and proofs of knowledge:
  * Tags are ideal (a log of what honest parties have sent) or dealt. Shamir openings, MAC openings and verified sums over a finite field have one-time MACs from dealt keys. Openings on any linear scheme, replicated shares of a key among them, can instead have a uniform value for each whole message (too many to hand out in advance), and verified sums under adaptive corruption have one for each request. Tags stay ideal everywhere else: in openings beside plain or verified sums, configurations, resharing, the protocols with locally sampled nonces, the games that hide a bit and Shamir openings under adaptive corruption.
  * Pads are ideal or formed from uniform values dealt to pairs of parties. Masks are uniform. Pads and masks serve one request each.
  * Commitments and proofs of knowledge are ideal.
* **A2.** A trusted dealer deals shares, MAC keys and presignatures, or a resource that realizes the dealing does. In the MPC layers the shares of the corrupt parties hide the value. For Shamir's scheme the points and their differences are invertible, and a committee has at most as many corrupt members as the degree.
* **A3.** In the online phase the hash function is a random oracle with classical queries. The source, the MPC layer, the tags and the commitments never call it, so a scheme that runs the same hash function in both the source and the online phase (LMS, XMSS and FAEST all do) must separate the domains of the two uses. The theorems about re-randomized commitments (a commitment $R$ shifted by a stored seed, or by an offset named before $R$ is sampled) and about commit and reveal assume that the input of the challenge hash is injective in commitment and message. `Key.sigma_derived_ko` also assumes that it is injective in the key, and that no two tweaks produce the same key.
* **A4.** The single-party scheme is secure in the game where the reduction ends: EUF-CMA, key-only forgery, a game that hides a bit, the weak game of Boneh and Boyen, or a game with presignatures, related keys, all keys of a pool or leaves in adversarial order. For FROST2 it is forgery against the one machine that runs the local programs, and for lattice signers that reject locally it is forgery against the form of this machine that draws the known pieces. Nonces, salts, randomizers, vinegar values and the exponents of BBS are uniform and independent of key and input. Groups and pairings are modules and bilinear maps by hypothesis, and byte encodings are not modelled.
* **A5.** Corruption, of at most $f$ of the $N$ parties, is static, except in the rows on adaptive corruption. An honest party keeps its state, except for the session states of the $e$ resettable parties in the variants with late signer sets. *A5 (state)* stands for this second sentence.

## Trusted base

* **T1** is Lean 4.34.1, namely its kernel, the three standard axioms and the core library. The development has no `sorry`, no compiled evaluation and no partial or opaque definition. Primes and test vectors are evaluated by the kernel itself. The statements reach one opaque constant of the core library, which builds an error message ([basis.txt](lean/basis.txt)). `./check.sh full` replays the proofs, with the parts of the library that they use, in two other kernels, con-leche and nanoda, in the versions shipped with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0). They read the proofs through Lean's exporter, from the same release, with [a few lines changed](../../tools/lean/README.md#other-kernels).
* **T2** is the adequacy of the definitions underlying the statements: roughly 390 lines for the realization theorem, 970 for the main results of Section 3 and 8,500 for all of Claims.lean. The [reading guide](#reading-guide) identifies the central ones. Two claims (`Inv.ecdsa_256`, `Inv.curve_numbers`) rely on [note 000014](../000014-standards/) for the sizes of P-256 and secp256k1.
* **T3** is the efficiency of simulators and reductions, which depends on reading their code, as the next section describes.

### Efficiency of simulators and reductions

The requirement is no formality. If the public key determines the key, a simulator that inverts it succeeds for every standard program (`Std.any_realizes_key`, whose premise ECDSA meets, `Std.ecdsa_inverts`; `Std.leak_sim` for the program that opens the key of a deterministic scheme). The security theorems exhibit their simulators and reductions explicitly, and general theorems have the simulators from their hypotheses as parameters.

The code is read as in ML: arguments are evaluated once, before the call, and a definition whose value is a function runs its body once, when its listed arguments are given (Lean's compiler may run it at each use). Any operation of a ring, field or module, inverses and powers among them, counts as one step, as does a power of an integer that is reduced immediately by the modulus (RSA, Paillier). Four kinds of step are not written as algorithms.

* *Choice.* Parties and simulators use it to obtain the value of a consistent list of opening shares (`Lss.Par.value`, `Ad.Eng.Sch.value`; interpolation for Shamir's scheme, `Lss.shamir_parity`), the public weights of sums (`Sum.coOf`, `Sum.coM`) and the inverse of a unit (`Ev.Un.inv`). A forger uses it to solve a public linear system (`Oil.solve`). `Std.inv`, `Ev.Fev.leak` and `Ad.Eng.byChoice` invert maps by choice to show that efficiency must be required. As the solver, the instances use Gaussian elimination on lists of coefficients (`Ad.Eng.solveK`, evaluated in `Ad.Eng.solveK_runs`), which presupposes computable coordinates for the opened values. The remaining definitions that involve choice (`Sum.bump`, `Ad.Sum.hide`, `Mac.Forged`, `Arr.Mut.sessT`, `Arr.Mut.sessQ`) exist for the proofs, and no party or simulator runs them.
* *Classical tests*: equality of requests, linearity of a map, consistency of shares and acceptance of an input.
* *Uniform draws* from a list of all elements of a finite set, which may be a set of tables or a subset. A program draws coordinate by coordinate, or by rejection, whose fixed point is the uniform distribution on the accepted subset (`Ov.retry_iff`).
* *Tables.* Logs, the values of oracles and the state of sessions are lists and functions. A program indexes into them to find an entry, or pass a log on, without a scan. In the layer that combines verified sums with openings, the simulator requests the value of every logged opening each time it reads the log (`Mac.Vs.stepM`); a program stores these values from the first time.

Some partial evidence is mechanical, and none of it bounds running time. Lean counts the oracle calls of the principal simulators and reductions (`simRun_cost`, `Std.simStd_cost`, `Late.sim_cost`, `Ev.engine_budget`, `Pre.engine_budget`, `Con.rounds_ko_budget`, `Ad.reduction_budget`). Where no echo is run, a value may be looked at many times, so the calls of $H$, of Open at the ideal execution and of the signer are counted across an entire run (`Ad.W.mix_budget`, `Late.Sum.sum_budget`, `Ad.W.cma_budget`). Under adaptive corruption the simulators for sums make a bounded number of calls per call of the adversary (`Ad.Pad.layer_calls`). The simulator for commit and reveal names its sessions by numbers roughly double the length of the numbers they encode (`Con.sub_short`). [recursion.py](writeup/recursion.py) searches the text for definitions that call themselves twice in one case or under a function. Apart from calls in branches that exclude each other, it finds the hash tree of LMS and five definitions used only in proofs and examples.

### Models

The model of computation follows the CryptHOL formalization of constructive cryptography by [Lochbihler, Sefidgar, Basin and Maurer](https://doi.org/10.1109/CSF.2019.00018) and the oracle computations of [VCVio](https://eprint.iacr.org/2024/1819). Programs are trees of oracle calls and coin tosses, and resources are stateful probabilistic oracles. Like the one in note [000006](../000006-faest/), the model is built on core Lean and uses finite distributions with rational weights; [lean/README.md](lean/README.md#the-model-of-computation) explains why we wrote a model ourselves and what its tests do not settle. No theorem relates resources, protocols and simulators to CryptHOL.

[Note 000222](../000222-security-games-against-vcvio/Games/N000010/README.md) relates programs, probabilities, budgets and the random oracle to VCVio's.

* Systems are VCVio's stateful handlers, in which a stop is a failure, and the ways to compose protocols, simulators and resources in Base/Res are VCVio's `link`, `parSum` and `shiftLeft`. `Skel.SysClose` and `Comp.Realizes` compare, in one direction, the chances that VCVio's programs output true.
* For an oracle that is uniform on a finite type, the games `cma` and `Sig.ko` are at most VCVio's EUF-CMA and EUF-NMA experiments for explicit adversaries, and equal to them if no coin of the scheme stops the run. Under that condition the advantages in `Sec.cca` and `Sec.cpa` are advantages in VCVio's IND-CCA and one-time IND-CPA experiments. `cma` transfers to the numbers that RSA-FDH uses as hash values, and the game `forge` on the single-party scheme contains EUF-CMA.
* If no coin stops the run, the advantage in `Sec.prf` is a difference of two advantages in the game where all values are real or random, which unlike VCVio's has a public key and the random oracle. If also evaluation tosses no coin, an advantage in that game with $n$ evaluations is a sum of $n$ advantages in `Sec.prf`. For $x\cdot H(m)$ both hold with VCVio's PRF experiments, for the function that also returns the public key and the hash values, the second for a uniform public key.

### Loop bounds

Programs are finite trees, and no statement bounds the adversary's steps, except for numbers of calls that appear in a bound. These bounds are parameters of the modelled systems:

* the number $n$ of presignatures and the depth $d$ of a standard program;
* the number of records (for verified sums, masks and adaptive corruption) and of claims;
* the number of counters tried for an admissible digest in the selection class, both in the program and in the signer, where a failed search reveals only the hidden value;
* in some systems with MACs, including configurations, a cap of $q$ deliveries, which is equivalent to an adversary budget (`Comp.leB_capped`);
* the number $r$ of failed draws of the signer after which the game in `Oil.capped_cma` stops, which the error accounts for.

The list of values that a program opens is defined with a bound on steps, and all bounds from the depth on give the same list (`Std.trace_enough`, `Inv.go_enough`). Sessions of configurations, of late signer sets and under conditional release run a number of steps that the caller names; the theorems hold for each such number, and the sessions give all values once it reaches the depth. [basis.txt](lean/basis.txt) lists every definition under a statement in which the check finds a recursion on a number, and the check fails on one in an unlisted definition.

## Limitations

The tables of claims state the cases in which each result holds, while the [table of instances](#instances) records what Lean omits scheme by scheme. The following limits apply throughout; Section 9 of the paper discusses them.

* **Preprocessing.** No protocol among parties is shown to realize a source. Slots of the inversion class are derived from an ideal arithmetic black box, except slots with a public part ($R$ or $\theta$), slots of depth 1 for BBS+ and stored inverses that admit $x+\theta=0$.
* **Single-party games.** No theorem bounds a game of A4. Among schemes with public presignatures, only re-randomized commitments are reduced to a standard notion.
* **Properties.** The ideal execution gives values only to the adversary and may run an accepted input many times. Nothing follows from it about correctness, output delivery, privacy of a client's input or output, identifiable abort, or strong or one-more unforgeability.
* **Completeness.** It is proved for one network that delivers, for sessions in sequence without resets, and for corrupt members who follow the protocol or, where the honest members suffice, stay silent. With claimed steps it is proved up to the first false claim. The round counts are given for this network.
* **Quantum queries.** All theorems have classical queries. The extension to quantum queries is argued in Sections 3 and 9 of the paper; it covers neither the bounds that end in key-only forgery nor the term for guards.
* **Combinations.** Each statement has one variant on all slots of a source. Pairs of variants and extensions are covered only where Sections 7 and 8 of the paper say so.
* **Hashes of secrets.** A hash or cipher of a secret together with the input (deterministic EdDSA nonces, SLH-DSA, FAEST as specified) enters the model only as a circuit.

## Evidence that the statements have content

Since realization is a one-sided relation, a statement could hold simply because the real system stops or refuses every request. The results below speak against this and other vacuous readings.

### Systems run

*Systems do not stop.* This is proved for the protocol, variants and layers (`scheme_live`, `Late.scheme_live`, `Mac.openings_total`, `Ad.schemeA_runs`) and for the source of the inversion class (`Inv.src_total`). UOV and MAYO slots dealt at the start stop exactly at a key without vinegar values of full rank (`Oil.early_runs`, `Oil.early_keys`). For runs that do not stop, the bound is two-sided (`Ev.two_sided`). Not shown are static layers with dealt tags, the layer with verified sums and openings, the affine maps of derived keys, the commitments of `Con.std_ko`, and UOV and MAYO under a key generation that can give such a key, as a uniform one can.

*Sessions complete* under a network that delivers, with corrupt members that follow the protocol (`Live.schnorr_shamir`, `Late.late_complete`, `Late.schnorr_quorum`, `Late.Sum.schnorr_sum`, `Sum.gated_claims`, `Sum.rejecting_runs`, `Con.std_runs`, `Ad.Eng.scheme_serves`). The programs and sources of the forgery bounds for ECDSA, BBS, BBS+ and Boneh–Boyen give valid signatures (`Inv.Cls.complete`, `Inv.ecdsa_signs`, `Inv.ecdsa_pre_signs`, `Inv.bbs_signs`, `Inv.keys_signs`), on layers that are both secure and complete there (`Inv.cls_shamir`, `Inv.pre_shamir`). Layers that deliver nothing fail (`Arr.idle_fails`, `Mut.mute_fails`). Not shown are interleaved sessions, sessions of a configuration after a false claim, resets, deviating members; sessions on slots from the arithmetic black box; the layer with verified sums and openings; static layers with dealt tags, other than Shamir openings without quorums and openings on replicated shares; and that every session over an extension completes.

### Definitions and games

*Definitions behave as described.* The model, the resource for openings, the protocol, the ideal execution, the sources and the games are run on small systems (`Comp.Tests.resources`, `Test.box_opens`, `Test.run_once`, `Test.exec_once`, `Test.pre_res`, `Test.forge_values`). Clauses of conditions refuse systems that the other clauses admit (`Comp.Tests.liveness`, `Test.shapes`, `Test.simulation`, `Pre.mask_floor`, `Pre.avg_floor`). The same is done for dealers, layers, variants, extensions, configurations, adaptive corruption, the programs of schemes and simulators (for example [TestLayMac](lean/Frm/TestLayMac.lean), [TestVarLate](lean/Frm/TestVarLate.lean), [TestExtReshare](lean/Frm/TestExtReshare.lean), [TestAdPremise](lean/Frm/TestAdPremise.lean)). Not shown is what the [changed definitions](#changed-definitions) leave to proofs.

*Games and budgets* are fixed from both sides by short statements (`Pin.cma_one`, `Pin.preEuf_one`, `Sec.real_pin`, `Pin.budget_calls`). Nothing is accepted without approval (`Ev.not_signed`), and the games are won against programs that leak (`Std.leak_forged`, `Sec.leak_wins`, `Ad.Mut.forgeA_won`). No game is shown to be hard.

### Premises, conditions and errors

*Premises can hold* in these cases:

* every valid configuration over a large enough field and cap (`Arr.witness`), for conditional release above depth 1 also with masked and claimed steps (`Arr.witness_claimed`);
* instances: `Sig.schnorr_fit`, `Con.eddsa_shares`, `Inv.small_curve`, `Oil.uov_full`, and `Oil.uov_numbers` over fields with 256 and 16 elements (`Oil.uov_fields`);
* LWE decryption on a dealer (`Arr.rows_dealt` and, for a ring of polynomials, `Arr.cyc_dealt`), with a guard that reads plaintext and coins (`Ev.regev_numbers`, `Arr.regev_keys`, `Arr.cyc_sound`) and with approvals of encryptions under the public key read at a party (`Arr.regev_dealt`, `Ev.regev_send`, `Ev.Gev.send_opens`);
* guards and a source that does not stop, at ECDSA and at UOV with keys that have vinegar values of full rank (`Inv.ecdsa_guardable`, `Oil.uov_guardable`);
* LMS on a dealer, with the verifier that is tied to RFC 8554 (`Vec.lmsFin_dealt`, `Vec.lmsFin_bytes`);
* quorums, verified sums, dealt tags and resharing, whose lists for uniform draws and whose mask exist at LWE decryption and LMS (`Dl.rows_draws`, `Dl.lms_reshared`), with bounds for LWE decryption under a sound guard on verified sums and after a resharing (`Dl.rows_sums`, `Dl.rows_reshared`);
* conditional release down to EUF-CMA, at ECDSA with $r$ stored in the slot, with and without a masked step (`Inv.ecdsa_masked_std`, `Inv.ecdsa_gated_std`, `Inv.ecdsa_std_setting`), with sessions that complete (`Inv.ecdsa_masked_runs`, `Inv.ecdsa_gated_runs`).

Not shown are standard curves as modules; Schnorr signing with a claim in the group on the layer for conditional sums, whose masks would give a linear map from the group to the scalars (`Sig.split_logs`); a configuration with conditional release down to the game with presignatures, other than ECDSA with a masked step (`Inv.ecdsa_masked`).

*Conditions are needed.* There are counterexamples for steps of the protocol (`Mut.echo_key`), the simulation condition (`Std.leak_fails`), one-time slots (`Sig.many_broken_net`), tests and sizes in layers (`Lss.shamir_few`, `Mut.pads_needed_dealer`), variants (`Late.Forge.forge_exact`, `Late.size_needed`, `Sum.mask_needed_real`), ROS (`Con.rush_schnorr`), drawn pieces under local rejection (`Con.Bad.named_shows` versus `Con.box_drawn`), extensions (`Key.corrupt_set`, `Key.bls_forged`) and clauses of the test (`Arr.Mut.wide_breaks`, `Arr.Mut.tags_breaks` and others, each violating one clause: `Arr.Mut.one_condition`). Each is for one program and source, many use ideal resources, and where a lower bound relies on a leaked secret the distinguisher can check it (one simulator for all secrets, or a source that shows or confirms the secret). There is none for the echo of commit-and-reveal signing.

*Errors are attained* for MACs (`Mac.openings_exact`, `Ad.Pad.guess_error`) and flooding (`Ev.flood_needed`). This is not shown for dealt tags.

### Signers and verifiers

Outputs verify (`Sig.sign_correct`, `Oil.verifies`, `Pre.Lms.correct`); in several schemes the verifier accepts nothing but solutions of the signer's equation (`Inv.ecdsa_ok_iff`, `Inv.verifiers_exact`). Signers give published signatures (`Vec.rfc6979_sample`, `Vec.rfc8032_test1`, `Vec.bip340_vector0`, with the nonce and, in the last two, the hash values as numbers). The curves and hash functions are those of note 000014. On all well-formed inputs the following agree with its texts of the standards:

* ECDSA on P-256 (`Vec.rfc6979_pair` and `Vec.rfc6979_suitable` for a given nonce and hash value, `Vec.sec1_verify` with SHA-256);
* the Ed25519 signer for a given nonce and key encoding (`Vec.rfc8032_sign`);
* RSA-2048 (`Vec.rfc8017_pkcs`);
* the LMS verifier for one parameter set (`Vec.rfc8554_verify`), and the digits of LMS and XMSS (`Vec.rfc8554_digits`, `Vec.rfc8391_digits`).

Verifiers accept valid and refuse invalid published vectors, with SHA-256 or SHA-512 evaluated by the kernel. Because the model has no byte encodings, a short decoding step comes first.

| Theorem | Accepted | Refused by the verifier | Refused in decoding | Not exercised |
| --- | --- | --- | --- | --- |
| `Vec.wycheproof_ecdsa`, `Vec.wycheproof_infinity` | 173 | 24 | 44, with $r$ or $s$ not below the order | the tests that the key, $r$ or $s$ alone is not zero |
| `Vec.bip340_verify` | 8 | 7 | 1, with $s$ equal to the order | keys off the curve; the verifier has no test for infinity of its own, and refuses it as not even |
| `Vec.rfc9381_ell2` | 3 | 3 proofs of an earlier draft | | the hash of key and message to the curve, which is given as a point |
| `Vec.acvp_lms` | 1 | 2 | 1, with a wrong type | the range of the leaf index; XMSS |
| `Vec.wycheproof_rsa` | 1 | 17 | | a full-domain hash: the oracle is the encoding of PKCS #1 v1.5 |

Not shown are the cases in the last column, the EdDSA verifier, the LMS signer, XMSS beyond its digits, and vectors for the other schemes.

### Changed definitions

`./check.sh mutants` makes one small change at a time to a definition or a statement under Claims.lean, 27,140 changes in total, and compiles what depends on it.

| Changes | Not well-formed | A test or a result of Evidence.lean fails | Only a proof under a claim fails | Sealed | Nothing fails |
| --- | --- | --- | --- | --- | --- |
| Definitions: 16,647 | 7,539 | 8,908 | 103 | 9 | 88 |
| Statements: 10,493 | 1,705 | 1,060 | 6,513 | 1,033 | 182 |

*Sealed* means that Lean reaches a limit on an old proof, and that the proof fails once the definitions named by `seal` in claims.txt are kept folded, as far as the unchanged proof allows; a harmless change can also end there. [survivors.txt](lean/survivors.txt) gives a reason for every change in the last column, except four inside proofs that leave the term unchanged, and for every changed definition in the two columns before it.

A failed proof shows only that the proof used the old text, and a test or a result of Evidence.lean can fail for the same reason. A changed statement meets only its own proof and the results that apply it. Of the 103 changed definitions that only a proof refuses, 52 lie in simulators and reductions, where a change can make a bound false but not weaker, 19 break a law that the definition must satisfy, 10 make a statement stronger, and one makes `Inv.Plain.Secure` weaker in form. The other 21 rename or reorder, or change a value that no run under a claim reads or that is equal there. `claims.lock` refuses every change of a statement or of a definition under one.

## Reading guide

Start with the realization theorem, whose statement, `run_realizes`, depends on about 390 lines in [Dist](lean/Base/Dist.lean), [Prog](lean/Base/Prog.lean) and [Res](lean/Base/Res.lean) under lean/Base and in [Box](lean/Frm/Box.lean), [Prog](lean/Frm/Prog.lean) and [RunSim](lean/Frm/RunSim.lean) under lean/Frm. [lean/README.md](lean/README.md#definitions-to-read) continues with the definitions under the main results of Section 3 and relates the names in Lean to those of the paper. Claims.lean follows the order of the paper and describes each statement in words.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists the tools and says how to obtain the release that `LEAN435` names. The development is about 97,000 lines long. Stored runs are in [results/](results/); the stored full run was held to 12 of its machine's cores.

| Command | Checks | Time | Memory |
| --- | --- | --- | --- |
| `./check.sh quick` | links, Lean names cited in the text, the figures that [figures.py](writeup/figures.py) recomputes, repeated calls, stored records | seconds | under 1 GB |
| `./check.sh one` | the realization theorem, from source | 10 seconds | under 1 GB |
| `./check.sh full` | clean build; axioms, imports, unused declarations, types that nothing builds and recursions on a number; `claims.lock`; replay in Lean's kernel, con-leche and nanoda; planted faults, which each of these checks has to refuse | 20 to 45 minutes on 12 cores, by processor | 13 GB |
| `./check.sh mutants` | changes of definitions and statements | about 150 core-hours; `--share` of the [tool](../../tools/lean/) splits it | up to 16 GB a core |

For each statement, `lean/claims.lock` stores a hash over the statement and every definition it depends on.
