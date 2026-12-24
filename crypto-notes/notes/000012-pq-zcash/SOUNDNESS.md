# Soundness

The Lean theorems of this note concern models of codes, oracles, signatures, proof systems and ledgers, and Lean's kernel accepts each one from its three standard axioms. Nothing is proved about the source or the binaries of the prototypes, which are tested.

- **The three results that [stand alone](README.md#some-results-that-stand-alone)** are proved outright, in the forms listed below.
- **The logged design** is the only one of the three main designs with a bound on creating money that does not assume extraction through recursion. The bound stays below 1/2 up to $2^{111}$ queries, with at most as many earlier answers quoted in them, for classical attackers, under ideal oracles, correct circuits and generic collisions.
- **For the recursive and lattice-node designs,** Lean proves that the ledger's rules are safe up to a collision once every accepted proof has a witness. Extraction through the recursion is assumed.
- **The lattice constructions** have their security theorems argued on paper, with lemmas under them proved in Lean.
- **Theorems about circuit files** assume that a mechanical check accepts the files. Most of these checks run as compiled code, which means the theorems' claims about our files largely trust the compilers.
- **No design** has a quantum security level as a whole.

This file covers the main claims of [the README](README.md). [The Lean index](lean-index.md) lists the other main theorems with their hypotheses; the assumptions and trusted items below also apply to them.

## Claims

### Terms

| Word | Meaning |
|-|-|
| proved | A named theorem that Lean's kernel accepts from the three standard axioms, with nothing further under it. |
| proved° | Proved, trusting compiled code (T4) or for programs whose loops have a bound on their steps (T5). The row names which. |
| checked | A trusted program, with no theorem, showed the property for all inputs. |
| tested | Run on some inputs. |
| argued | On paper. The row says whether by a proof or a sketch. |
| assumed | A hypothesis about mathematics or the world, numbered A1 to A8 in [Assumptions](#assumptions). |
| trusted | A tool, model or piece of code whose fault would void a claim, numbered T1 to T7 in [Trusted base](#trusted-base). |

T1 and T2 lie under every theorem and are left out of the tables. Attackers are classical unless a row says otherwise. *Supply integrity* means that no value is created, and *spend authority* that only approved spends pass; its failure is *theft*. A theorem holds *given witnesses* if it takes the hidden data behind each accepted proof as handed over, and *up to a collision* if it concludes that either the property holds or a list of hash calls shows a collision or a preimage of a fixed constant. [The index explains both](lean-index.md#how-to-read-a-theorem).

### Commitments, keys and addresses

| Claim | Word | Rests on | Theorem or program |
|-|-|-|-|
| A commitment that anyone can compute, that adds without limit and that has short unique encodings fails against a quantum attacker | argued (proof) | | Theorem K5 of [this page](notes/recursion/release-then-absorb.md) |
| Lattice commitment: given witnesses, the values of an accepted bundle add up or a short vector solves SIS; the statistical step of hiding | proved | | `balance`, `hiding_parts` in [Lean](lean/commitments/lattice-value-commitment/) |
| Lattice commitment: balance, hiding and atomicity as games, given extraction and zero knowledge for its proof | argued (proofs) | A5, A6, A8 | Theorems 1 to 4 of [its page](notes/commitments/lattice-value-commitment.md), which defines the games |
| Shifted lattice key: list rejection, the simulator's loss and the forking bound, in finite models | proved | | `missing_mass`, `simulator`, `fork17` in [Lean](lean/keys/list-rejection-signature/) |
| Shifted lattice key: unforgeable, and unlinkable for up to two signatures under a key, with quantum queries to a random oracle | argued (proofs) | A1, A2, A5, A6, A8 | Theorems 2 and 3 of [its page](notes/keys/list-rejection-signature.md) |
| One key with unlimited addresses: a ciphertext with small enough noise decrypts and is accepted | proved | | `dec_correct`, `good_accepts` in [Lean](lean/delivery/diversified-kem/) |
| One key with unlimited addresses: IND-CCA security, anonymity and unlinkable addresses with random oracles; a weaker bound for quantum queries | argued (proofs) | A1, A5, A8 | Theorems 3 and 6 and Corollary 4 of [its page](notes/delivery/diversified-kem.md) |

### Results that stand alone

| Claim | Word | Rests on | Theorem or program |
|-|-|-|-|
| Polynomial-multiplier test: if the combination matches a low-degree polynomial on enough points, the rows are almost always fractions there with one small denominator | proved | | `basic_uniform_form`, `basic_powers_form` in [Lean](lean/short-proofs/reed-solomon-polynomial-multipliers/Statements.lean); [`plain_power_bound`](lean/systems/trusting-proximity-bound/PowerBound.lean) |
| The test gives a proof of knowledge around any protocol that is sound for fractions, and a non-interactive one with a random oracle | proved | A1 for the second | `compiler_rbr_knowledge`, `noninteractive_arg`, same file |
| A sponge over a random permutation is indifferentiable from a random function under quantum queries, up to about $2^{c/3}$, on inputs of capped length | proved | A1, to apply it to Keccak | `sponge_simulator`, `shake256_bound` in [Lean](lean/quantum-proofs/sponge-quantum-indifferentiability/SpongeIndiffStatements.lean) |
| Asymptotic lower bounds for stateless signatures from a random oracle alone, for finite oracles and unbounded forgers, and a form of the conjecture of Chayet et al. for deterministic verifiers | proved | | `forger_level_calls`, `polyQueries`, `binomial_floor_joint` in [Lean](lean/signing/plain-signature-floors/) |
| Lemmas on random oracles under parallel quantum queries | proved | | `k1`, `k2`, `k3`, `k4d`, `k5` in [Lean](lean/quantum-proofs/quantum-oracle-kit/) |
| A quantum attacker that exchanges only classical messages acts as one random deterministic strategy | proved | | `one_run_lift`, `chain_lift` in [Lean](lean/quantum-proofs/one-run-lift/) |

### The recursive design

The design has two main variants, 81 kB and 128 kB, named for the size of the proof sent for merging. A *mint* is a note created in public.

| Claim | Word | Rests on | Theorem or program |
|-|-|-|-|
| Given witnesses and up to a collision, the pool creates no value, no note is spent twice and each spend carries enough signatures | proved | A7, T3 | `Fam.Ok.ledger`, `Fam.authority_seats` in [Lean](lean/shared/recursive-ledger/) |
| 81 kB variant, on a test network with constant issuance: those guarantees, up to a collision, from the bytes of one line of blocks | proved° | A3, A7, A8, T3, T4, T6 | `fin`, `finB`, `rec_chainP`; see [Lean](lean/systems/recursive-machine-checks/) |
| 128 kB variant, a validator written in Lean for a test network: the same guarantees, up to a collision, for the shielded pool beyond the mints and deposits that blocks list | proved | A3, T3 | first part of `ReadStatement.mainClaim` in [Lean](lean/systems/recursive-design-theorem/) |
| The same validator, with an ideal cipher, a uniform key in place of the circuit files' digest and well under $2^{118}$ queries: one accepted proof has a witness if the digest of its first commitment was queried | proved | A1, T3 | second part of `mainClaim` |
| One recursive step with true randomness hides which valid witness it used, for every hash, given three hypotheses on circuits and provers | proved | A8 | `wi_node`, `unlink_node` in [Lean](lean/zero-knowledge/proof-cycle-node-hiding/); `built_sized`, `layout_fits`, `claims_fit` in [Lean](lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/) |
| The same for the prototype's twelve masked circuits, with a check of the files for the hypotheses on circuits | proved° | A8, T3 to T6 | `input_wi`, `input_unlink` in [Lean](lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/) |
| Witnesses can be extracted at any depth | assumed | A3 | [its page](notes/systems/recursive-design.md#what-is-proved-and-where-it-stops) |

The two parts of `mainClaim` are not composed. The validator does not check how mints and deposits are funded (`deposit_free`). The first theorem on hiding is for an abstract registry of circuits, which can take the prototype's layout, and toy circuits satisfy its hypotheses. The prototype's prover expands a seed rather than drawing true randomness, which adds PRF and collision terms that have no figure (A6; Theorem 11 of [its page](notes/zero-knowledge/proof-cycle-node-hiding.md)).

### The lattice-node design

| Claim | Word | Rests on | Theorem or program |
|-|-|-|-|
| Given witnesses and up to a collision, in a model that leaves the folding out: value is conserved, no note is spent twice, and an honest signer saw each spend. This assumes that the chain files what its transactions publish (`Filing`) and that validators compute the signed digest | proved | A5 to A8 | `main_supply`, `Accepted.no_double_spend`, `main_authority` in [Lean](lean/systems/lattice-node-design/) |
| One interactive fold has an extractor | argued (proof) | A4, A5, T7 | [Appendix G, Section 3](notes/systems/lattice-node-design.md#3-one-step-of-the-fold) |
| The fold's circuit expresses the verifier's checks | tested | T6, T7 | [`fold-check`](code/systems/lattice-node-design/fold-check/) |
| No prime ideal above the modulus has a nonzero element of norm at most 27, which that proof needs | checked for one ideal; argued (proof) for the other 63, by symmetry | T7 | [`enumerate.cpp`](code/recursion/polynomial-oracle-folding/enumerate.cpp), [output](code/recursion/polynomial-oracle-folding/enumerate.out) |
| Witnesses can be extracted through the recursion | assumed | A3 | [Assumption X](notes/systems/lattice-node-design.md#funds) |

### The logged design

The design has two stages: the first does not merge proofs, and the second does. A figure such as $2^{120}$ is the count of queries or work up to which a bound stays below 1/2. A chain starts from a *genesis record* of parameters, and each upgrade begins a new *branch*. The design's page defines [theft, freezing and lost outputs](notes/systems/logged-design.md#safety), and the validator's game defines [altered payments](notes/systems/lean-validator-trust.md#the-game).

| Claim | Word | Rests on | Theorem or program |
|-|-|-|-|
| In a model of the ledger, a bound on creating money: $2^{120}$ queries in the first stage and $2^{111}$ in the second, with at most as many earlier answers quoted in them (conditions below) | proved | A1, A2, A4, A7 | `stage1_tied`, `both_tied` in [Lean](lean/systems/logged-ledger-theorems/) |
| The same figures for the written design, counted in work; $2^{114}$ and $2^{111}$ for theft and freezing (conditions below) | argued (proof, with parts proved) | A1, A2, A4, A6, A7, A8 | [Theorem A](notes/systems/logged-design.md#safety); [the figures](notes/systems/logged-design.md#how-the-bounds-depend-on-the-assumptions); [what Lean covers](notes/systems/logged-design-premises.md#part-2-theorem-a-in-lean) |
| First stage, from the bytes of blocks, with no witnesses or correct circuits assumed: if a validator written in Lean accepts an inflated chain, rewinding almost always finds a collision of TurboSHAKE256 on 255 or on 480 of its output bits; below 1/2 up to $2^{120}$. One proof type, no upgrades | proved | A1, A2 for the figure, T3 | `ByteValidator.supply` in [Lean](lean/systems/lean-supply-reduction/) |
| The same for inflation and altered payments, on a second validator with a signing device, upgrades and up to two proof types per branch; for theft, $2^{114}$ with further terms (below) | proved | A1, A2 for the figures, A6, A8, T3 | `ByteValidator.joined` in [Lean](lean/systems/lean-validator-trust/); [bits.out](code/systems/lean-validator-trust/bits.out) |
| In simplified models of the logged and recursive designs, [the privacy game](notes/zero-knowledge/privacy-game.md) is safe if certain plays are forbidden, and lost otherwise, for the recursive design at toy sizes | proved | A1; ideal proofs and encryption | `Logged.counted`, `Recursive.counted`, `floor_needed`, `ground_needed` in [Lean](lean/zero-knowledge/privacy-game-proofs/) |

- **The model.** `both_tied` is for at most $2^{46}$ proofs and items of block proofs, and `both_unsized` drops that cap. `stage1_refused`, `both_refused` and `unsized_refused` are the forms for an oracle that answers in bytes, and `stage1_read` and `both_read`, in [a companion folder](lean/systems/logged-design-premises/), those with fixed decoders. A2 is reasonable here if the total work of all parties, devices and validator included, is within the same figure, counting $2^{12}$ hash calls for each note that the attacker opens.
- **The written design.** The figures for theft and freezing are for victims fixed in advance, one genesis record tried, $2^{30}$ keys, and AES and the keyed hash ideal. The bound on lost outputs adds a term for failed decryptions, which can set a lower figure.
- **The second validator.** Proof types differ in how many epochs of history a spend can cover. The bound on theft is for at most $2^{100}$ honest keys, never revealed. It adds four pseudorandomness terms, and the number of genesis records tried times the number of keys over $2^{119}$.

### Figures

All of these trust the programs that print them (T7).

| Figure | Kind | Output |
|-|-|-|
| Lattice commitment, 594 bytes | computed | [params.out](code/commitments/lattice-value-commitment/params.out) |
| Proof that a sum hides zero, 38 kB | measured | [proofs.out](code/commitments/lattice-value-commitment/proofs.out) |
| Shifted key and signature, 2.9 and 3.4 kB | computed | [bytes.out](code/keys/list-rejection-signature/bytes.out) |
| Tachyon's proofs, 6.2 kB, 17.7 kB and 145 MB | quoted | [tachyon-sizes](code/shared/tachyon-sizes/) |
| Hash-based proofs, 81 and 60 kB | computed; measured | [levels.out](code/recursion/self-verifying-proof-format/levels.out); [chain.out](code/systems/recursive-machine-checks/chain.out) |
| Lattice folding, 286 and 84 kB | measured | [block_sizes.out](code/systems/lattice-folding-build/block_sizes.out) |
| Final proofs of 29 and 15 kB | measured | [run.out](code/short-proofs/commit-first-block-proof/block/run.out), [run.out](code/short-proofs/recursive-backend-block-proof/recursive-design/run.out) |
| 13 checks for 24; savings of 13% and 14% | computed | [running_example.out](code/short-proofs/reed-solomon-polynomial-multipliers/running_example.out), [johnson_baseline.out](code/short-proofs/reed-solomon-polynomial-multipliers/johnson_baseline.out) |
| Logged design, by stage: 120 and 111 bits for supply integrity, 114 and 111 for theft from victims fixed in advance, 94 for an unshared account chosen adaptively among $2^{30}$ | computed | [table.out](code/systems/logged-ledger-theorems-stages/bits/table.out) |
| Hardness of the lattice instances | estimated | [`lattice_size.py`](code/shared/lattice_size.py) |

## Chain

Six links lead from a hard problem to a running prototype.

| Link | Recursive design | Lattice-node design | Logged design |
|-|-|-|-|
| Real hashes and lattices are hard | assumed (A2, A6) | assumed (A2, A5, A6) | assumed (A2, A6) |
| One proof has a witness | proved or proved° in ideal models, one level at a time | argued for one interactive fold | proved with ideal oracles (A1, A2) |
| Every proof under a merge has a witness | assumed (A3) | assumed (A3) | proved with ideal oracles (A1, A2, A4), for merges up to 16 levels deep |
| Circuits express the rules | proved° from a mechanical check (T4) | assumed (A4), tested | assumed (A4); in the first stage the validators in Lean test their circuits on loading |
| Rules give supply integrity and spend authority | proved | proved | proved |
| The prototype follows the model | tested against Lean's verifier and validators | by reading | tested against Lean's validators, in the first stage |

There is no link below the last. The note has no processor model and no theorem about C, C++, Rust, Python or assembly.

## Assumptions

In Lean each of these enters as a hypothesis, as an oracle of the game or as a term of the bound, and never as an axiom. [The standing clauses](conventions.md#standing-clauses) also apply.

- **A1. Ideal primitives.** The game draws a hash as a random function, or a permutation or cipher at random. Replacing it by a real hash is a heuristic. For the 128 kB variant the game also draws a uniform key, after the circuit files are chosen, in place of their digest.
- **A2. Collisions are costly.** Collisions of the real hashes, and preimages of zero or of the constant behind the [simulation trapdoor](conventions.md#proofs), take the generic work at the width to which a design reads the hash. For the logged design, the hypothesis is on [explicit programs](notes/systems/logged-design-premises.md#how-to-assume-that-collisions-are-hard-to-find) that rerun a successful attacker and output a collision.
- **A3. Extraction through recursion.** The witnesses under an accepted proof can be extracted at any depth, although circuits compute the challenge hash. We have no reduction for this and no figure for its strength. In the default profile of the lattice-node design, where no public rank limits a proof's depth, it includes that extraction ends.
- **A4. Correct circuits.** The constraints express the stated relation.
- **A5. Lattice problems.** Module-SIS, Ring-SIS, SelfTargetMSIS and Module-LWE are hard at our parameters, Module-LWE with unlimited samples for the key with many addresses. In Lean's model of the lattice-node design, this is the hypothesis that commitments to sets bind.
- **A6. Signatures and keyed primitives.** Signatures are unforgeable, hashes under secret keys are pseudorandom functions, AES-256 is a pseudorandom permutation and the KEM is secure.
- **A7. The chain.** It starts empty, the transparent pool is sound and repeats no coin or mint, and upgrades are trusted or fixed before genesis.
- **A8. Devices, provers and users.** Seeds and randomness are uniform, devices and provers compute as specified and leak only their answers, and users read true screens.

[One page](notes/systems/logged-design-premises.md#part-1-conventions-and-assumptions) numbers the logged design's conditions in full, and the lattice-node design has [a table of its hardness assumptions](notes/systems/lattice-node-design.md#the-hardness-assumptions).

## Trusted base

- **T1. Lean.** The kernel of Lean 4.34.1, the Mathlib definitions that statements use, [`build.py`](lean/build.py) and [the shared checks](../../tools/lean/).
- **T2. Statements and models.** That they say what the pages say depends on reading ([Models](#models)). [`claims.lock`](lean/claims.lock) fixes their text by a hash.
- **T3. Standards.** The definitions of Keccak, SHA-256, BLAKE2b, AES, ML-DSA and SLH-DSA in [note 000014](../000014-standards/), the short adapters that apply them to our words and bytes, and our own definitions of BLAKE3, which that note lacks. Two adapters extend their standard, BLAKE2b with a personal string and SHA-256 beyond its length limit ([what they add](lean/shared/standards/README.md)).
- **T4. Compiled code.** Lean's compiler and runtime, the C compiler, and the programs that read circuit files ([Compiled checks](#compiled-checks)).
- **T5. Loop bounds** in executable definitions ([Loop bounds](#loop-bounds)).
- **T6. Exports.** The programs that write circuit files, matrices, parameters and vectors from the prototypes for Lean to read.
- **T7. Programs behind figures and tests,** with their compilers, interpreters and libraries, the core-SVP formulas, and [the Cortex-M4 emulator](code/shared/cortex-emulator/) with its cycle model.

T1 is narrowed by two checks. The kernels nanoda and con-leche, as shipped with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), accept every theorem and all its dependencies, Mathlib included, from the same three axioms. This check trusts that release's exporter. An audit checks the axioms of every declaration and fails on `sorry`, `native_decide`, `bv_decide` and any axiom beyond the three. It also checks that none of our definitions marked `partial`, `opaque`, `unsafe`, `implemented_by` or `extern` lies under a theorem of [`claims.txt`](lean/claims.txt), which holds those of this file and of the index. Seven opaque constants of Lean's library do, as listed in [`basis.txt`](lean/basis.txt). One is `mixHash`, the mixing function of the hash tables kept by the validators and mechanical checks. The theorems hold whatever it computes.

### Models

Every game and model is ours, over Mathlib and the standards of note 000014. For thirteen folders, [note 000222](../000222-security-games-against-vcvio/Games/N000012/README.md) relates programs, oracles and probabilities to those of note 000005 and restates main bounds there, subject to the limits it lists. The classical model of note 000005 is proved equal to the one in the library VCVio, and the forgery games of the hash, [walk](notes/signing/walk-signatures.md), [ladder](notes/signing/ladder-hypertree-signatures.md) and lattice signers are proved to contain its EUF-CMA experiment. For the collapsing game and the other folders, among them signatures from proofs, theft and freezing, no theorem links the games to an outside library or to other notes.

| Model | Origin | Evidence | What no test shows |
|-|-|-|-|
| Classical attackers: decision trees that query an oracle, over finite types | The standard query model | Instances and broken variants ([below](#evidence-that-the-statements-have-content)) | Running time, which is not modeled |
| Quantum attackers: finite registers, unitary steps and queries in superposition; several folders define one | The standard query model; [a table](notes/quantum-proofs/quantum-oracle-kit.md#k9-extensions-and-a-conjecture) compares the oracle lemmas with those of other notes | Attacks that each term of a bound needs; simulators that provably fail | That the models of different folders agree; cost in gates |
| Round-by-round soundness of interactive proofs | The published notion, restated in several folders | Verifiers that skip a check fail it | That the protocol is the page's, beyond reading and runs on the provers' bytes |
| Ledgers, wallets and devices | Our designs | Chains that meet the hypotheses; rules left out that provably lose; runs beside the prototypes | That the games list everything an attacker sees or does |
| BLAKE3 | Its specification, by hand | [Fixed vectors in the kernel, random inputs against a library](lean/shared/hash-vectors/README.md); counters from $2^{58}$ and free flags against a compression in the test script | Equality on all inputs |
| Keccak, SHA-256, BLAKE2b, AES, ML-DSA, SLH-DSA | [Note 000014](../000014-standards/), through [adapters](lean/shared/standards/) | The evidence of that note; through the adapters, [hash vectors](lean/shared/hash-vectors/README.md), [AES vectors in the kernel](lean/systems/lean-validator-trust/CodeScan/AesVectors.lean), and for SLH-DSA [ACVP vectors](lean/shared/standard-vectors/README.md) and [signatures made by OpenSSL](lean/systems/recursive-design-exchanged-parts/). The [ACVP, Wycheproof](lean/shared/standard-vectors/README.md) and [OpenSSL](lean/signing/hidden-stock-signatures/) vectors for ML-DSA run that note's verifier itself | That the definitions say what the documents say, beyond reading and vectors |

### Compiled checks

A *mechanical check* is a Lean function that reads circuit files and answers true or false. Because a theorem takes the answer true as a hypothesis, the check is not among its axioms, and the theorem is proved for every file that passes. That our files pass is a compiled run. For these files the conclusion is proved°, trusting T4 and T6, plus T5 where a check has loop bounds. [The tables at the end](#stored-runs-of-the-compiled-checks) list the checks with their stored runs.

Most of these files are too large for the kernel to read; those of the 81 kB variant total 522 MB. The parts of a check that read only parameters are small. The kernel evaluates such parts for [the 81 kB variant](lean/systems/recursive-machine-checks/), [the masked proof over many](lean/recursion/masked-wallet-aggregation/), [the signer's proof](lean/signing/signer-proof-payments/), and the levels of [the one-proof design](lean/systems/one-proof-design/) and [the tower design](lean/systems/proof-tower-machine-checks/). It also runs [the checkers of the smaller circuits](lean/systems/sealed-cell-design/README.md#checks-run-in-the-kernel) of the cell, sealed-cell and standard-parts designs on exported copies, which trusts T6. For the value proof, `checkP` under `value_sound`, this is the entire check.

The three validators written in Lean, two for the logged design and one for the 128 kB variant, check the circuit files as they load them, which is why `ByteValidator.supply`, `ByteValidator.joined` and `mainClaim` take no such hypothesis. Running a validator trusts T4. The second validator's code holds two tests that read no file; [the kernel shows that both pass](lean/systems/lean-validator-trust/README.md#tests-that-read-no-file).

### Loop bounds

Most recursion on a number counts what the statement speaks of, such as rounds, depth or queries, or follows the length of the input. Some loops in the executable verifiers, validators, provers and wallets, however, have a fixed bound on their steps; the theorems concern the programs with these bounds. On reaching a bound, a check refuses or goes on with a value for which the theorems still hold, so a bound can make it refuse our files. Honest inputs are proved to stay within the bounds for the one payment that `ByteValidator.joined` shows accepted; beyond that payment this is known from runs.

Tables give the bounds for [the logged design's validators](lean/systems/lean-validator-trust/README.md#bounds-on-steps) and [the recursive design](lean/shared/recursive-ledger/README.md#step-bounds). Most come with a theorem that a larger bound gives the same result (in some cases up to a stated size), that reaching the bound refuses the input, or that the check is sound for any bound. For the depths of a few trees, the caps on counts read from files and three sizes in towers, the tables give an argument or a run instead. The models under `stage1_tied` and `both_tied` have no such bound. Nor do two samplers of FIPS 204 under `R_sound` and `R_complete`, SampleInBall and RejNTTPoly: note 000014 defines their loops as least fixed points, and the theorems concern terminating runs.

[`basis.txt`](lean/basis.txt) lists all 2,347 recursions and loops on a number under the theorems of [`claims.txt`](lean/claims.txt); the check fails on any that is missing from the list. That a row has the right kind rests on reading.

| Kind | Definitions | What is known |
|-|-:|-|
| The number counts something | 2,230 | It is a length, an index, a height, or a number of rounds, queries or tries. Among these are limits of a format, at which a parser cuts a count that it reads from a file |
| Well-founded recursion | 31 | Lean has the proof that it ends |
| A bound with a theorem | 86 | A larger bound gives the same result, for all inputs or up to a stated size such as $2^{64}$ bytes; or reaching the bound refuses the input; or the chance of reaching it is counted. That our files stay within a stated size is in some cases a run |

Theorems that only a page or a folder's README names can have further bounds under them, for example the steps of `walk` in [WindowProtocol.lean](lean/wallets/fee-note-channel/games/PaymentGames/WindowProtocol.lean). That these suffice is shown by instances and runs.

## Limitations

- The theorems count queries and reruns but leave time uncounted. That a reduction is efficient is argued on paper.
- A theorem given witnesses and up to a collision constrains an attacker only if the witnesses can be found efficiently. For the recursive and lattice-node designs that is A3, which is close to the conclusion.
- Bounds in ideal models for single levels of a recursion are not composed, since the proofs inside a witness use the real hash.
- A figure in bits is a proof's guarantee in its model. It is not the cost of an attack.
- The bounds on entire designs are for classical attackers. [Chapter 12](12-quantum-proofs.md) says which parts extend.
- Neither the recursive design nor the logged one fully satisfies our [privacy game](notes/zero-knowledge/privacy-game.md), since a wallet can leak a secret by refusing to pay.
- Some bad validators satisfy the statements on validators, among them one that refuses every block and one that recognizes the real hash. That ours do neither rests on runs and on reading their code.
- Many instances are toys; some hypotheses on extraction have no instance. See the index for which.
- The programs [neither run in constant time nor clear secrets](code/README.md) unless they say so, and many use test keys and fixed seeds. [Leak tests](bench/ct/README.md) cover the prototypes of trial decryption that are written to run in constant time.

## Evidence that the statements have content

| Claim | Hypotheses are met | Broken variants lose |
|-|-|-|
| Polynomial multipliers | `example_noninteractive`, `example_witness`, at the running example's numbers | `needs_three`, `needs_w`, `needs_collisions` and four verifiers with a check left out |
| Sponge | `fips_instance` | `blind_simulator_fails`, `capacity_needed`; three altered sponges (`once_fails`, `forget_fails`, `early_fails`) and a cost that ignores length (`flat_cost_fails`) |
| Lower bounds for signatures | `instBinomial`, `instLevelCalls`, `instLength` | `tableScheme`, `queries_needs`, `length_needs` and `binomial_needs` show that the binomial bound and the forms at polynomial cost need their hypotheses on key generation, messages and completeness; `binomialTight`, `polyTree` that the orders are right |
| Recursive design, rules | `ledger_std`, `spread_std` with the real hashes; `late_spend` with a model hash; `Replay.refused` for pruning, on a block without witnesses | `Faults.every_game`, in symbolic models; `noSets_accepts`: with a history slot that stores no nullifiers, and whose check in the proofs never passes, the native checks take a block twice |
| Recursive design, from bytes | `chain_met`, `fin_met` (81 kB) and `met_the` (128 kB), by compiled tests on one chain each, with block proofs only and no device's run | [320 of 320 faults planted in circuit files](code/systems/recursive-machine-checks/mutants.out) are refused; altered validators and two toys fail the statement (below) |
| Lattice-node design | `pasta_instance`, `long_run` | `m_is_free`, `sqf_needed`, `wrap246`: hypotheses that cannot be dropped; [attacks on the prototype](code/systems/lattice-node-design/attacks.out), refused unless a check is deleted |
| Logged design, model | `paid_120`, `paid_111`, `paid_read_120`, `paid_read_111`, all toys; `refused_met`, `leaves_met`, with idle parties on an oracle of uniform bits | `no_T2`, `no_c4`: provers that pass once a test is dropped; `oracle_fails`; `Toy.Rules.needs`, `Toy.Many.needs`: for each of 47 clauses of the ledger, and of 50 with upgrades, a toy chain that breaks a guarantee without it, six through a number that overflows its field |
| Logged design, validators | `Takes`, a clause of `joined`; [runs on the prototype's blocks](code/systems/lean-validator-trust/chains.out) | `mute_loses`, `file_loses`, `idle_loses`, `leak_loses` |

The 128 kB validator fails its statement if it waves through a proof (`waive_fails`) or drops its checks on block proofs (`bare_more`, `bare_takes`, `bare_fails`). It also fails, as any validator would, if it takes a sample chain of another network and lists nothing (`skip_fails`). Two toys fail it too, one that takes everything (`accept_all`, `all_fails`) and a ledger without notes once its balance rule is dropped (`full_meets`, `full_takes`, `drop_fails`). That the second part of `mainClaim` has content for this validator depends on reading its verifier (`gate_meets`).

**Altered programs.** Most stored runs of the mechanical checks also delete or alter constraints and show which part refuses. [A table](code/mutants.md) lists the runs that alter a prototype, a circuit or a model in one place at a time, with counts of what the tests catch and miss. A reason is stated for each missed alteration and for each of the 92 that survive among [7,702 changes of assembly](code/README.md#what-the-tests-are-worth). Roughly one in seven of the models' rules falls to no attacker; most of these are covered by a second rule, and the pages name the ones that no guarantee needs.

**Altered Lean.** We also alter definitions and statements, one place at a time and in samples, to see what fails ([parts](lean/mutated.txt), [records](results/)). A failing test vector shows that the new text says something else. Usually a failing proof shows only that it relied on the old text. Such a failure weighs more in an instance or a broken variant, written to pin down a meaning, than in the proof of the claim. [`survivors.txt`](lean/survivors.txt) accounts for every undetected change. All 41 [hand-written changes](lean/mutants.txt) are rejected, each by a named theorem or by test vectors. The definitions of note 000014 are altered in that note; the [adapters](lean/shared/standards/) to them are altered here.

| Changed | Changes tried | No longer well formed | Instance, variant or vector fails | Only another proof fails | Not noticed, or out of time |
|-|-:|-:|-:|-:|-:|
| Polynomial multipliers, sponge, lower bounds for signatures | 464 | 82 | 256 | 122 | 4 |
| Ledger model and validator of the logged design | 174 | 45 | 85 | 43 | 1 |
| Hashes, and the validator's AES and field | 636 | 136 | 444 | 46 | 10 |
| The relation for ML-DSA, and the adapters to SLH-DSA | 385 | 108 | 136 | 141 | 0 |

**Sanitizers and fuzzing.** In most folders with compiled code, runs of up to five minutes are tested under [sanitizers](code/README.md#sanitizers-miri-and-fuzzing), and some of the Rust under Miri; 175 parsers and verifiers are [fuzzed](code/fuzz/).

## Reading guide

1. [`plain_power_bound`](lean/systems/trusting-proximity-bound/PowerBound.lean), ten lines with none of our definitions, then [the statements on polynomial multipliers](lean/short-proofs/reed-solomon-polynomial-multipliers/Statements.lean).
2. [How to read a theorem](lean-index.md#how-to-read-a-theorem), for the form of the ledger theorems.
3. For the logged design, [its assumptions](notes/systems/logged-design-premises.md), [the statements](lean/systems/logged-ledger-theorems/Join/Statements.lean) and [the five files](lean/systems/lean-validator-trust/README.md#what-to-read) under the validator's theorem.
4. For the recursive design, [how far its proofs reach](notes/systems/recursive-design.md#what-is-proved-and-where-it-stops), [the plain relations](lean/systems/recursive-machine-checks/PlainWords/PlainStatements.lean) and [the validator's statement](lean/systems/recursive-design-theorem/Statement/KeyedStatement.lean).
5. For the lattice-node design, [what it relies on](notes/systems/lattice-node-design.md#what-it-rests-on).

Each folder under [`lean/`](lean/) has a README that describes its model and names its theorems and hypotheses.

## Running the checks

[REQUIREMENTS.md](REQUIREMENTS.md) lists the tools.

| Command | What it checks | Time | Memory |
|-|-|-|-|
| `./check.sh quick` | Links; 22 runs of Python programs behind figures of the README, against their saved output; stored records | 2 minutes with 4 jobs | 2 GB a job |
| `./check.sh one` | The proofs on polynomial multipliers: build, audit, basis, lock and replay | 8 to 15 minutes, with the download of Mathlib | 9 GB with 3 jobs, 15 GB with 24 |
| `./check.sh full` | The [sanitizers, Miri and fuzzing](code/README.md#sanitizers-miri-and-fuzzing), and `quick`; then all Lean proofs, about 11,750 modules: the same stages, planted faults and the two other kernels; then 90 runs of 45 Lean test programs, against [their saved output](lean/runs/) | about 220 processor-hours for the Lean stages and 200 for the others | 4 GB a job, 64 GB at least; 27 GB of disk, and 1 GB more a job |
| `./check.sh mutants` | Changed Lean definitions and statements; the runs of [the table of mutants](code/mutants.md); changed assembly | 60 processor-hours; 16 hours in sum for the table; 15 processor-hours for assembly | as `full` |
| `./check.sh timing` | [The leak tests](bench/ct/README.md): taint tracking, then timing tests on this processor | 2 processor-hours, then an hour on four idle cores | 4 GB |
| `python3 code/check.py` | The programs that run for up to a minute | 8 hours in sum | |
| `python3 code/check.py full` | All 3,411 commands of `runs.tsv`, the compiled checks among them | 165 hours in sum | 10 to 75 GB in about two dozen folders |

Each level prints a line per stage. The stored runs are in [`results/`](results/). The times of `full` for the build, the replay and the other kernels come from a last pass that reused earlier results. [The Lean README](lean/README.md#building) and [the code's README](code/README.md#rerunning-the-programs) give the options.

## Stored runs of the compiled checks

Every run below has a row in [`runs.tsv`](code/runs.tsv), which `python3 code/check.py full` repeats. The first table is for the theorems of the index.

| Entry of the index | Theorems | Check | Stored run |
|-|-|-|-|
| [Commit-first block proof](lean/short-proofs/commit-first-block-proof/) | `fc_seal`, `rounds_shapes`, `fc_step` | `fitF`, the part of `admitF` that reads the files | [lean_agreement.out](code/short-proofs/commit-first-block-proof/tests/lean_agreement.out) |
| [One masked proof over many](lean/recursion/masked-wallet-aggregation/) | `Vs.safeX`, `FinSeal`, `hideZ` | `okX`, run as part of `relY` | [release.out](code/recursion/masked-wallet-aggregation/circuit/release.out); [FileChecks.out](lean/recursion/masked-wallet-aggregation/FileChecks.out) |
| [What one recursive step hides](lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/) | `file_input`, `input_wi`, `input_unlink` | `Family.ok`: `Gt.ok`, `okFile`, `okInput`, `okHeader`, `okApp`, `okFold` | [RunInputs.out](lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/tools/RunInputs.out) |
| The same | `input_sim`, for the circuits laid out around a planted trapdoor constant | `Family.ok` | [RunInputs-planted.out](lean/zero-knowledge/proof-cycle-node-hiding/circuit-files/tools/RunInputs-planted.out) |
| [One signer's proof per payment](lean/signing/signer-proof-payments/) | `recU_chainO` | `rowU`, `svOk` and `gateU`, which give `allU` on the test network with one branch (`allU_test`) | [checks.out](code/signing/signer-proof-payments/prototype/checks.out) |
| [From bytes to the rules](lean/systems/recursive-machine-checks/) | `fin`, `finB` | `recAll` | [checks.out](code/shared/recursive-proof/checks.out) |
| The same | `rec_chainP` | `recAll` and `svOk`, which give `mixAll` on the test network with one branch (`mixAll_test`) | [checks.out](code/shared/recursive-proof/checks.out) |
| The same | `chain_safe`, `chain_met`; `fin_met`, for block proofs of 59,840 bytes | `chainParts` | [instance.out](code/systems/recursive-machine-checks/instance.out); for the size, [chain.out](code/systems/recursive-machine-checks/chain.out) |
| [Validator for the 128 kB variant](lean/systems/recursive-design-theorem/) | `met_the`, which shows that the hypotheses of the first part of `mainClaim` can hold, and `met_safe`, what that part then gives; `wit`, one proof accepted under one other cipher | `metB`, `witB` | [run.out](code/systems/recursive-design-theorem/run.out) |
| [The design with exchanged parts](lean/systems/recursive-design-exchanged-parts/) | `rows_verify` | `SlhRows.check`, run as part of `stAll` | [check.out](code/systems/recursive-design-exchanged-parts/slh-recursion/check.out) |
| [Prime design](lean/systems/prime-lean-checks/) | `PrimeDesign.CircuitLink.whole` | `thePass` | [lean.out](code/systems/prime-measured-costs/rows/lean.out) |
| [Cell design](lean/systems/cell-design/) | `cell_sound`, `merge_sound` | `Cell.check` (also in the kernel, but for the copies of the signature check), `checkMerge` | [standard.out](code/systems/cell-design/circuit-checks/standard.out), [keyed.out](code/systems/cell-design/circuit-checks/keyed.out) |
| [Sealed-cell and standard-parts designs](lean/systems/sealed-cell-design/) | `tower_sound` | `checkTower` | [circuits.out](code/systems/sealed-cell-design/circuit-checks/circuits.out), [circuits.out](code/systems/standard-parts-design/circuit-checks/circuits.out) |
| [One-proof design](lean/systems/one-proof-design/) | `Batch.safe`, `safeQ`, `safeMX`, `hides` | `Batch.ok` and the tests of programs, and that the levels are those of a list; the cover step, which merges block proofs, does not pass | [lean.out](code/systems/one-proof-design/steps/lean.out) |
| [Tower design](lean/systems/proof-tower-machine-checks/) | `top_decodes`, `batch_decodes`, `rowsS`, `rowsV` | `imageBase`, with its part `okBase` | [test.out](code/systems/proof-tower-machine-checks/test.out) |
| [Spending after pruning](lean/shared/tower-history/) | `history_extract` | `checkAsk` at 4,096 table rows, run alone and as part of `imageBase` | [test.out](code/systems/proof-tower-machine-checks/test.out) |
| [Absence proved by a service](lean/sets/absence-proof-merging/) | `rec_chainP` | `mixAll` | [chain.out](code/sets/absence-proof-merging/chain.out) |

Theorems outside the index rest on checks of the same kind, among them these.

| Folder | Check | Stored run |
|-|-|-|
| [Blinded hash keys](lean/keys/hash-key-blinding/) | `imageE`, `imageS`, `imageW`, `okPF` | [tests.out](code/keys/hash-key-blinding/circuits/tests.out) |
| [Either-order signing](lean/keys/either-order-signing/) | the checks of link and lane circuits, `okM` | [check.out](code/keys/either-order-signing/link/check.out), [check.out](code/keys/either-order-signing/lane/check.out) |
| [Proofs that carry debts](lean/keys/deferred-authorization-debts/) | the checks that `Checked` lists | [checks.out](code/keys/deferred-authorization-debts/prototype/checks.out) |
| [The residue tail](lean/signing/aes-signature-residue-tail/) | `recAll`, `svOk`, `mixAll` | [steps.out](code/signing/aes-signature-residue-tail/steps/steps.out) |
| [Twins of the proof cycle](lean/recursion/proof-cycle-twins/) | `testCode`, `testGates`, `Lo.led` | [twin_files.out](code/recursion/proof-cycle-twins-census/twin_files.out) |
| [Bounded-depth merging](lean/recursion/bounded-depth-merging/) | `capOk` | [lean.out](code/recursion/bounded-depth-merging/build/lean.out) |
| [Terminal joins](lean/recursion/terminal-proof-joins/) | `imageBase`; `rec5`, `rec8` | [test.out](code/systems/proof-tower-machine-checks/test.out); [check.out](code/recursion/tower-recursive-module/check.out) |
| [Short tower](lean/recursion/short-proof-tower/), [its inner protocols](lean/short-proofs/tower-inner-protocols/) | parts of `imageBase` | [test.out](code/systems/proof-tower-machine-checks/test.out) |
| [Graded towers](lean/recursion/graded-proof-towers/) | `relSpread`, `okZ` | [test.out](code/short-proofs/graded-tower-seal/proofs/test.out) |
| [Static nullifiers](lean/sets/static-nullifier-exclusion/) | `checkN` | [standard.out](code/systems/cell-design/circuit-checks/standard.out) |
| [Inner proofs](lean/short-proofs/recursive-inner-proofs/), [unseeded variants](lean/short-proofs/self-verifying-proof-coding/) | `recAll`, `svOk` | [checks.out](code/shared/recursive-proof/checks.out) |
| [The 29 kB signer](lean/signing/recursive-hash-signer/) | `checkCL`, `checkG`, run as parts of `recAll` and `relSpread` | [checks.out](code/shared/recursive-proof/checks.out), [test.out](code/short-proofs/graded-tower-seal/proofs/test.out) |
| [Flat authority proof](lean/systems/sealed-cell-design/) | `checkFlat` (also in the kernel, but for the copies of the signature check) | [flat.out](code/systems/sealed-cell-design/circuit-checks/flat.out) |
| [Ranked merges](lean/recursion/terminal-proof-joins/) | `imageU`, `Im.hide` | [image.out](code/short-proofs/recursive-backend-block-proof/ranked/image.out) |
| [Recursive ledger](lean/shared/recursive-ledger/) | `fstOk` | [first.out](code/recursion/recursive-build-census/first.out) |
| [Commit-first, lower level](lean/short-proofs/commit-first-block-proof/) | `cenOk` | [lean_agreement.out](code/short-proofs/commit-first-block-proof/tests/lean_agreement.out) |
| [Commit-first, completeness](lean/short-proofs/commit-first-block-proof/) | `cgOk`, `backOk` | [lean_completeness.out](code/short-proofs/commit-first-block-proof/tests/lean_completeness.out) |
| [Flat wallet proof](lean/short-proofs/flat-wallet-proof/) | `admitB`, `admitC` | [lean_check.out](code/short-proofs/flat-wallet-proof/lean_check.out) |
