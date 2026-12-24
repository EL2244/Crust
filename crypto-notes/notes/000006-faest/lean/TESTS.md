# Tests of the definitions

A proof says something about FAEST only if the definitions in the `Spec` folders do. These tests are the evidence for them that [SOUNDNESS.md](../SOUNDNESS.md) cites. They run the definitions with SHAKE as the hash, compare them with other implementations, attack weakened protocols, probe the games, run the reductions and instantiate the theorems. [README.md](README.md) indexes the proved statements that pin games and models.

| Section | Question |
| --- | --- |
| [Tests of FAEST v3.0](#tests-of-faest-v30) | Does the model of v3.0 sign as the reference code does, and do its games and reductions behave? |
| [Files checked in the build](#files-checked-in-the-build) | Can the hypotheses be met, and do the theorems fail without them? |
| [Longer tests](#longer-tests-for-faest-and-potluck) | Do the models of FAEST′ and Potluck agree with other code, is each rule of the protocol needed, and is the game the intended one? |
| [Replay of the Rust code](#replay-of-the-rust-code) | Do the parties of the Rust code send the messages of the definitions? |
| [Mutants](#mutants) | Is a wrong edit of a definition noticed? |

FAEST′ is our variant of FAEST that hashes the message last, and Potluck is the threshold protocol for it. The ABB is the arithmetic black box, the ideal functionality that an MPC protocol realises. SOUNDNESS.md defines [the other terms](../SOUNDNESS.md#terms), among them callers, records and the rules (a) to (c) against reuse of a presignature, and [the assumptions A0 to A9](../SOUNDNESS.md#assumptions).

Runs that sign use compiled code, and replace the cipher of the pseudorandom generator (`aes`, by `CipherIsAES`) with the faster `fastAES` of `Test/Prims.lean`. `Test/Kat.lean` and `Test/Potluck/Vectors.lean` each compare the two on 60 inputs.

## Tests of FAEST v3.0

    Test/run.sh [tables] [build] [lines] [games] [vectors] [reductions]

Each part ends with a line like `passed: build`; a failure stops the script. `JOBS` sets the number of parallel jobs (default 4). The part `tables` regenerates the Lean tables from `tables/` and compares them with the files; the part `lines` counts the lines of each folder.

### Vectors (`vectors`)

FAEST v3.0 is tested on 39 vectors over the twelve parameter sets, written by `make_vectors.py` in [the Python code](../faest-v3-security/python). On 36 the one-way function and the signer match, byte for byte, both implementations there and version 3.0.3 of the FAEST team's reference code. The other three hash `x || k` rather than the key `k` in $H_3$, a reading the specification also allows, and agree with the Python implementation in `second`. The verifier accepts each signature, rejects it for another message or length, and for 128f and EM-128f rejects seven altered copies.

`kats_wrap.json` holds two further vectors, for 128f and EM-128f, whose IV has $2^{32}-1$ as its first word, making the PRG's counter wrap after the first block. Lean, both Python implementations and the reference code agree on every byte.

`Test/Rejected.lean` regenerates `kats_rejected.json`, whose 60 signatures, five per set, each fail a single check (grinding, the grinding bits in the last comparison, length or padding of the opening, low key bits). Lean, both Python verifiers and the reference code reject them, as does the Rust code for the 128-bit ones. Lean accepts each one with its check dropped (for the key bits, dropped from the signer as well). In its search for a counter, the program computes the opened nodes by a faster method, which it compares with the definition on each signature and on ten more challenges per set.

`Test/PrimeKat.lean` runs `sign'` and `verify'` on the twelve FAEST′ vectors from the Rust crate `faest`, three per 128-bit set; each vector stores a digest of the signature.

### Games and reductions (`games`, `reductions`)

`Test/Games.lean` makes two checks of key generation and 26 of the forgery games and their signing oracle, on EM-128f.

`Test/Reductions.lean` runs the classical reductions for v3.0 on 128f and EM-128f (70 checks). From a forger that queries $H_3$ at the key, forges without $H_3$ or queries $H_5$ (the hash of gate labels) at a label that comes only from the key, both inverters recover the key, and a replay gives them nothing. The verifier accepts signatures from both simulators, with the real tree and with the ideal one, and those from the hybrids for A2 and the PRP. Forgeries succeed with constant tables set to zero, with a keyless cipher and with a cipher that ignores a key bit, and the reductions to A2\* and A4 break the first and the second cipher.

`Test/QReductions.lean` runs the quantum reductions to A1–A5, A2\* and the PRP on the same sets (76 checks), with forgers that hold the key or replay a signature. The runs for the real game, A2\* and A1 are repeated with the forger's hash queries made through the register. These programs have no quantum gates; independent blocks replace the random permutation.

## Files checked in the build

The theorems in these files pass the [audit and the replay](README.md#checking-the-proofs). Items marked as executed are not proved.

**Witnesses for hypotheses.** `Test/Witnesses.lean`, `Test/Potluck/Witness.lean` and `Test/QRows.lean` give programs, histories and plans that satisfy hypotheses, and apply statements to them. Where a hypothesis bounds an advantage against AES, the witness gives up or keeps a fraction $2^{-\lambda}$ of a forger's advantage; `numbers_apply` leaves the term for equal leaf commitments under AES as a hypothesis. A forger that queries $H_2^0$ and $H_4$ for the IV of each signature stays within the quantum rows' budget, and its other classical queries draw on it. There is a state for each rule of single use, and one, a signer short of rule (c), that breaks it.

**Witnesses for the quantum figures of FAEST′ and Potluck.** The forgers in `Test/QPresignatures.lean` fulfil the hypotheses at the numbers of presignatures and sessions that the figures name, for all twelve sets. The single signer's forger finishes every presignature and gives up; the forger against two of three signers calls none. Both hash in superposition, on inputs too short to trigger the one-qubit tests inside the reductions. `QPreNumbers` and `Static.QNumbers` need nothing more. The `Tight` figures keep as a hypothesis their value for a clash among all presignatures (`clashAdv`), a value shown for no cipher, and the figures with ordinary signing keep the term for equal leaf commitments. The figures that allow presignatures and ordinary signatures are met with one kind at a time.

**Levels and budgets.** In the games of `Concrete`, `LevelsIdeal` and `PreConcrete`, a forger that finds a key respects the budgets and exceeds the bound at each entry for 0.99 in the classical levels, so no such entry holds without its hypotheses (`Test/Levels.lean`). In `Test/Budgets.lean`, the calls of the coordinator of `Static.Sanity.SameDistribution`, which shows that a first session signs, stay within the budget of `Tight.ThresholdNumbers` at 128 bits for $2^{49}$ sessions with two signers, with one hash query each. The figure of `ThresholdLinear` for calls divided in any way applies to a forger that gives up, at $2^{80}$ hash and $2^{80}$ cipher calls. Against one that finds the key, both it and the figure for calls divided in advance fail.

**Pins.** `Test/Pins.lean`, `Test/Attack.lean` and the files `Pins.lean` in `Test/Potluck`, `Rep3/Test` and `Shamir/Test` fix rules fixed nowhere else, or whose edit only exhausts the proof of a listed statement. Among them are the verifiers' three checks, the search for a counter, the identifiers of FAEST′, the games with a chosen $\rho$, the calls that each budget counts and the MAC checks. Many are single runs with the 8-bit keys of `Test/Toy.lean`, which the kernel evaluates; its tables are not valid, so its honest signatures do not verify. See [Mutants](#mutants).

**The three-party MPC.** In `Rep3/Test/Teeth.lean`, broken protocols, in seven cases, realise the ABB only with error at least 1/2. The theorem on Potluck with this MPC (`E2E.Unforgeable`) is instantiated for EM-128f, also behind callers under rule (b). Without its hypothesis on the protocol, `Composes` is false. In `Rep3/Test/Implemented.lean`, key generation and a batch of 1024 presignatures realise the ABB for the four 128-bit sets. The batch has up to 35 pairs of layers from the root, then masked and then direct layers, in any sound order with at most $2^{28}$ products in a layer, and with early checks under any rule of `Paces`. Each check stays within the blocks that the code admits. An honest run stops with probability at most about $2^{-53}$, $2^{-52}$, $2^{-50}$ and $2^{-49}$ for EM-128f, 128f, EM-128s and 128s.

The other files:

| File | Content |
| --- | --- |
| `Test/QLinks.lean`, `Test/QBounds.lean` | On classical programs, three quantum assumption games equal the classical ones; in two others, constant adversaries have no advantage. A program with $n$ queries of any kind meets each bound on quantum queries at $n$. |
| `Test/Equivalent.lean` | Two rows of mutants.txt change no behaviour, and a third gives a statement that is true as well. |
| `Test/QExec.lean` | Interference, measurement and Grover's search on tiny oracles (executed). |
| `Test/Figures.lean`, `Test/QFigures.lean` | Where the bounds become void (executed). The bound of `Tight.Numbers` exceeds 1/2 one bit above its figures. A1 is the main term in the first three rows of `QLevelsIdeal`. |
| Other files of `Rep3/Test` | Nine bad listings are invalid. The SHAKE of the tests agrees with FIPS 202 on seven lengths of input. One gadget and the counts of constraints, S-boxes and bytes are executed. |
| `Shamir/Test` | The tables for 3, 5, 9 and 21 members equal those of the crate `tf-shamir` (executed). With three members, reusing a double sharing causes an error of at least 1/2 if the hash-collision finder in the theorem never succeeds. |

## Longer tests for FAEST′ and Potluck

    Test/Potluck/run.sh [python] [rust] [static] [attacks] [probes] [reductions] [mpc]

Each part ends with a line like `passed: python`. Compilation included, `python` takes about 30 minutes and each other part at most 20; `reductions` and `mpc` run `JOBS` jobs at once (default 4). All parts need `lean`, `leanc`, Python 3.11 or newer and note 000014 beside this note. `python` needs what [the Python code](../faest-v3-security/python/README.md) needs, and `rust` and `static` what [the Rust code](../potluck/rust) needs. These three parts run on x86-64 only.

### FAEST′ against other implementations (`python`, `rust`)

The two Python implementations, edited to FAEST′, give 24 vectors over the twelve sets, and the Rust code gives 8 over its four 128-bit sets. Every vector equals the output of `sign'` and passes `verify'`. On the 8 vectors for 128f and EM-128f, `verify'` rejects 13 altered inputs (each field, the message, the length, a transfer to another message), and the v3.0 verifier rejects the signature.

In the Rust code, the two files of constant tables contain the words of `regenTables`, to which `RegenTablesOK` and `RegenTablesInjectiveIrreducible` apply. We test this here and prove it in [ties](ties/README.md).

### Batches and the compact form (`static`)

A compact presignature keeps a linear *sketch* of the tree (`NodeCode::Sketch`) instead of all nodes. In six cases for EM-128f and EM-128s, the sketch and its released part equal Rust's and decode to the revealed nodes.

In the static-corruption game, a batch that includes a corrupt signer produces two valid signatures and no forgery. Attackers recover the key when the PRF is constant or when the tree's encoding releases hidden nodes; under the real definitions they fail.

Eleven probes test `Group.wins`, the winning condition of the seven Potluck games with an ideal ABB. The `Rep3` and `Shamir` games provably use it under an honest party's key (`SameWins`, `Adaptive.SameWins`, `SameAdaptiveWins`), while direct signing uses a different one. Nine more probes test seed and pair labels, records, failed key checks (also in direct signing) and the QuickSilver coefficients `a` passed to Round 2.

### Attacks on weakened protocols (`attacks`)

Each attacker runs on three keys in the adaptive game (`Potluck/Spec/Protocol.lean`; EM-128f, 2 of 3, at most one corruption). It succeeds once its rule is removed and fails in the real game. Ten of the eleven removals give a forgery. Here $\mu$ is the digest of the public key and the message, a request is complete as soon as the honest members of its quorum have all answered Round 1, and the key check tests, at the start of presigning, a tag that detects shifted key shares.

| Rule removed | Attacker | Result |
| --- | --- | --- |
| Single use | `reuse` | The key, from two quorums in one session. It also works on the real protocol with records; only the callers' duty of single use excludes it. |
| The MAC check | `otherMessage` | Forgery |
| $\mu$ in the MAC | `otherMessage` | Forgery |
| The first entry of `a` in the MAC | `otherA` | The key, from a second Round 2 of one complete request |
| The pairwise masks | `oneVote` | Forgery, from an incomplete request |
| The quorum in the masks | `twoQuorums` | Forgery, from two incomplete requests |
| The session in the masks | `twoSessions` | Strong forgery: two signatures for one complete request |
| $\mu$ in the masks | `extrapolate`, `split` | Forgery if signers keep no record. With records, `split` only learns `a` before any request is complete. |
| The key check | `shiftKey` | No forgery shown. Four sessions leak the two low key bits and the last-round constraint values of two related keys. |
| The random factor $\omega$ that masks the result of the key check | `readCheck` | The key, from two failed checks |
| $\mu$ in the hash of the third challenge | `transplant` | Forgery |

In every forgery from incomplete requests other than those by `extrapolate`, which corrupts no party, one honest signer has answered Round 1, and together with the corrupt party it completes a set of $t$ signers. The game asks for consent from every honest member of the named quorum.

### Probes of the security game (`probes`)

Fourteen changes to that game would weaken the theorem. Each is caught by a probe that succeeds in the real game and fails in the changed one.

| Probe | Changes detected |
| --- | --- |
| A forger with the key wins beside an incomplete or a split request | `any` for `all` in `complete`; single use demanding no Round-1 answers, or counting incomplete requests |
| It wins after Round-1 answers spread over two quorums, or two sessions | `complete` ignoring the quorum, or the session |
| It wins beside complete requests on other messages | `timesSigned` ignoring the message; single use ignoring the session; the three changes of the first row |
| Two signatures win the strong game after a retry with another quorum | Counting requests instead of sessions |
| A session is finished with the secrets of a late corruption | Seeds, or pair keys, not revealed on corruption |
| A corrupt party's coins and key shares take effect | Ignoring either of them |
| Two key checks on one wrong share show different values | A failed check showing a constant |
| Round 2 refuses another `a` | Round 2 ignoring the `a` it is given |

Nor is the game too easy to win. A valid honest signature loses, whether submitted once, twice or with an invalid string. After a complete request, a forger with the key loses the existential game, and a request completed by a late corruption counts as signed. A second digest is refused with records and answered without. Four probes use the oracle for an owner who shared out the key and still signs alone.

### Reductions to a single signer (`reductions`)

Simulated sessions for EM-128f, 2 of 3, give valid signatures, including with a late corruption or in a batch. Two forgers with the key win the game and the reduction. Attackers outside a hypothesis win the game and not the reduction: $t$ corrupt parties, a constant PRF, an unsafe encoding, and a digest blind to the message, for which the collision finder wins. The attacker `reuse` wins only `forges`, the game without single use.

### The three-party MPC (`mpc`)

The protocol of `Rep3/Spec/Party.lean` runs on a small listing. Honest runs produce the program's output. Each of 42 deviations by a corrupt party stops the run. Without any one of four checks, or the pad of a tag, a wrong output gets through.

The end-to-end game runs on EM-128f with an insecure protocol for the MPC. In four cases with one corrupt party, honest signatures are no forgeries, and the leaked key forges, and wins exactly if single use holds. Callers pass two sessions and a retry; they refuse a second message or another quorum. Five checks cover a late corruption, and the streams match two blocks of NIST SP 800-38A, F.5.1.

These runs use a copy of `Spec` with faster arithmetic and caches, generated by `build.py`. Runs of the protocol first compare its multiplication and inversion with `Spec`.

## Replay of the Rust code

    Test/Replay/run.sh [rep3] [shamir] [signing]

In every run tried, the honest parties of the Rust code send the messages that the Lean definitions send, byte for byte after a change of layout. An example program of a crate runs the code, with or without a corrupt party, and prints every message. Next, Lean replays each honest party in isolation. It gets that party's coins and the messages that reached it, must send the same bytes, and must end in the same way, with the same output, stop or refusal. Each part also plants differences, one at a time, in a copy of the Rust code (alike for all parties) or of the definitions, and the replay must refuse each. The runs draw fresh coins. [results](../results) holds one output of each part.

The definitions run in a copy with faster arithmetic and caches (`Test/Replay/caches.py`). At `JOBS=8` the part `rep3` runs for about 15 minutes and the others for 30 to 50. Each needs what the part `rust` needs.

### The three-party MPC

Seven programs of calls to the ABB (`tf-rep3/examples/calls`) cover inputs, coins, masks, plain and masked products in each field, inversion, $\chi$, openings to all and to one party, a branch on an opened bit, early checks, openings without a check, layers of more than 512 lanes, two tiles of each kind of gate and a check with two folds. `Test/Replay/Rep3.lean` converts a program to a listing, with `Sbox.direct` for inversion, the plan `Transcript.plan` for checks and `slicedManner` for the hash of published values, and runs `Rep3/Spec/Party.lean` from the set-up on.

Eight runs are honest; in 168 others, a corrupt party alters, cuts, repeats or reflects a message, or changes a value and stays consistent with it. A party that stops in Rust must stop in Lean, and one that loses a peer must wait; after a message of the wrong length, which Rust can see before the round is complete, either counts. The replay refuses 28 planted differences, 21 in Rust and 7 in Lean (`planted-rep3.txt`).

No run reaches the stop in step V1 of the check or has a message that is too long. When a wrong share fails both tests of step V5, no run tells those two tests apart. The test does not check that the listings are valid or that the plans record their products.

The section "Frames" of `Rep3.lean` translates between the two sides. The comparison allows these differences.

1. Rust orders the bits of a message by rows of lanes, pads rows to words or bytes, and sends a single message for each input and each plain product of a round. For plain products in $\mathbb F_{16}$ it uses the basis $1,w,w^2,w^3$.
2. Rust reads its streams in the same order and basis as it writes messages, skipping unused lanes, the rest of a block and a spare key of the hash. The test fails if a bit of a stream or of a message is used twice.
3. Rust sends one more empty message with the first layer of gates, and waits for it.
4. Rust's tower of subfields in the AES field is the image of Lean's under a power of squaring, which the listing applies before and after an inversion.
5. The listing for $\chi$ adds the linear part after the products, as Rust does, while `chiCircuit` adds it to the messages.
6. The example program compares the identifiers itself, since the crate leaves that comparison to its caller.
7. The plan omits unused gates, which add zero to every sum, except in one honest run.

### The MPC for larger committees

The programs in `tf-shamir/examples/calls` make the same calls among 3, 4, 5, 7, 9 and 21 members, with seeded and with dealt masks, with and without kings, and with openings in one and in two rounds. In one of them two kings share the coordinates of each product in $\mathbb F_{16}$. `Test/Replay/Shamir.lean` makes a listing and settings from a program, and runs `Shamir/Spec/Party.lean` from the set-up on. The settings hold the code's layout: which bits of streams and dealt batches make each random element, the pieces of the kings, and the order in which certifications and the hash read bits.

Fifteen runs are honest. In 201 more, among up to seven members, one member deviates as above, alone or with the largest coalition. In two more, two of three members shift their shares of a certificate so that its degree stays right, and the third is replayed. Among 21 members, four are replayed. Stops are compared as above. The replay refuses 34 planted differences, 23 in Rust and 11 in Lean (`planted-shamir.txt`).

For each program the test also evaluates the clauses of `Committee.Fits` with a separate function, on the branch that opens zeros and for one stream of each kind; this function refuses nine planted faults in the settings. `Shamir.Secure` also requires a valid listing and valid plans, which the test does not check. Several kings, more than 512 lanes and a second fold occur in honest runs only. No run has a second tile, a third fold, a refill of the stock within a check, a message that is too long or the stop in step V1.

The section "Messages" of `Shamir.lean` translates between the two sides. Besides items 4 to 7 above, the comparison allows these differences.

1. Rust orders the bits of a message by rows of lanes, pads rows to words, and sends a message per input and per dealt batch. For plain products in $\mathbb F_{16}$ it uses the basis $1,w,w^2,w^3$. In a certification it sends a share as an element of the small field.
2. During set-up, Rust sends each peer one more string, which goes into the seeds of their private streams. Rust stops on a first message of the wrong length; Lean reads what is missing as zero.
3. The listing treats padding as inputs, masks and opened zeros that go unused, and in inversion and $\chi$ as products of zeros. It adds the squares of an inversion after the products.

### Key generation, presigning and signing

Rust runs key generation, presigning and signing in its actively secure MPC. Here the ABB counts as a party; a message to it is an input, a message from it is an opened value, and its coins are opened after the run. Lean replays each honest party, the ABB and the coordinator.

| Rust | Lean |
| --- | --- |
| What the ABB opens in key generation and presigning | `keyGenProgram`, `weightedProgram` in `Rep3`, `presignProgram` in `Shamir` |
| A party's inputs, key share, stored presignature and answers in the two rounds | `Scenario.parties` of both end-to-end games, in `Rep3` behind `callers` |
| The key check, the presignatures and the answers | `Static.oracles`, and `Group.oracles` outside the compact form, both behind `callers` |
| The tickets (the coefficients `a` with their MACs) and the signature | `combine1`, `combine2`, `finish`, `verify'` |
| Direct signing | `Unmodified.oracles` |

Twenty runs are honest, covering the four 128-bit sets; 2 of 3, 2 of 2 with a helper, 3 of 5 and 4 of 7; generated, dealt, imported and reshared keys; batches of up to three; both forms of the tree; and three round prices. The callers follow the rule `overlap` or `allot` of the command-line tool in four of them and approve every quorum in the others.

Twelve more runs have a corrupt party flip a bit of its key share, its pads, an answer in either round, an imported key, a share that it hands over or the sum of the pieces that it received. In one further run the parties of direct signing hold different messages. Some signers also receive requests that they must refuse, as far as the run allows it: quorums that are too small, lack the signer or hold a party that is no signer, a second message, a ticket for another message, signer or presignature, an altered ticket, and a presignature that does not exist. A refused request must not bind a signer to its message. The replay refuses 35 planted differences, 26 in Rust and 9 in Lean (`Test/Replay/planted-signing.txt`).

The section "Encodings" of `Test/Replay/Signing.lean` translates between the two sides. The comparison allows these differences.

1. Rust orders inputs and opened values differently, uses a full byte for a flag, weights key shares before it inputs them, and has no entries in a ticket for parties that do not sign. The games with an ideal ABB open sharings that the test brings to their normal form with `normalise`.
2. The PRF is a parameter or an oracle in Lean. The test computes it with SHAKE256 from Rust's seeds and pair keys, and names a session by hashing the batch, the index and Rust's nonces.
3. A stored presignature has only sums of the leaf commitments, without the hash $\tilde V$ of the consistency check. Both are compared where the ABB opens them.
4. Lean defines neither import nor resharing. The ABB must open the key check of `Static.oracles` on the old shares and the one-way function, stop unless `validKey` holds, and then give the shares of `deal`. The coins of a dealer are interpolated from its shares.
5. No definition decodes the compact form. The answers of Round 2 must add up to the release of the tree; the signature must be that of `finish`.
6. Since Rust keeps no seed after a failed key check, the key shares are the only inputs compared.
7. The signers in `Shamir` have no callers and are not given the requests that a rule or a record refuses. The quorum that `allot` assigns to a session comes from Rust.
8. In a stored key share, the variant of the scheme, the name of the sharing and the pair keys are copied from Rust.

Messages outside the ABB and the two rounds have no definition and are not compared: the agreement on a session, the comparison of challenges, pair keys, the pieces of a resharing and confirmations. The values that masked products publish, and their masks, are also not compared, since they belong to listings, and the programs compared here do not contain them.

## Mutants

    ONLY='^build$|mutants/lean' ../check.sh mutants      # ends INCOMPLETE, since it leaves out the other stages

The lock blocks every edit under a statement. Here we ask whether tests, witnesses and proofs notice a wrong edit without it. [mutants.txt](mutants.txt) lists 1,222 such edits of the definitions in the `Spec` folders. An edit makes the theorems say less (*weaker*), makes a statement claim more or breaks a reduction (*stronger*), or changes the scheme, a protocol or a circuit (*scheme*).

| Outcome | Weaker | Stronger | Scheme |
| --- | --- | --- | --- |
| `vector`: a vector, probe, attack or example fails | 20 | 1 | 219 |
| `witness`: a proof fails that serves only a witness of `claims.txt` | 364 | 26 | 60 |
| `proof`: a proof under a claim fails | 51 | 353 | 93 |
| by reading the statements stay true | 23 | 6 | 6 |

**Method.** Each row of mutants.txt says what changes and gives the old and the new text. Rows with the same description form one edit in several places. In their first row, all but 9 edits also name the theorem, file with examples or compiled test that must refuse them. Those 9 are in [survivors.txt](survivors.txt). Three further rows only add a space, and no test or witness may fail on them. The check `mutate` of [tools/lean](../../../tools/lean/README.md) applies a row, compiles what depends on the changed definitions, and fails unless the outcome is the named one or survivors.txt explains it. `Test/compiled.py` builds the test programs from the changed text. [results/mutants-lean.txt](../results/mutants-lean.txt) keeps, edit by edit, what failed. At `JOBS=40` a run lasts roughly three hours.

**Edits that are refused.** A failing proof is not enough to show that an edit is caught, since the proof may only need fixing. In 323 rows a test fails, Lean evaluates a statement or a step of its proof to false, or the row's tactic proves the negation. For the other weaker edits and edits of the scheme in the first three lines of the table, some claim or witness is false for the edited definitions or, in five rows, applies a result at numbers that the edited result does not cover. This comes from reading the definitions and is unproved; most rows name the statement after the word "against". For stronger edits the claim may be false or only unproved. The files named `Pins` and `Test/Attack.lean` refuse 99 edits. No edit ends in a limit of time or depth; 16 proofs hit one at first and fail once the definitions named by `seal` in claims.txt stay folded.

**Edits that survive.** survivors.txt explains each of the 35 edits in the last line of the table. Of these, 16 edit the text of a statement or of a check, leaving it true but weaker, and hence the constants and ranges in the statements depend on reading and nothing else. Thirteen keep the behaviour, or change a value too little to affect a stated security level, and one gives a statement that is true as well; `Test/Equivalent.lean` proves three of these cases. In five the stronger statement appears to hold as well. Only 7 of the 35 pass every proof and the short tests, which omit the runs of reductions and of the end-to-end game; the others break a proof that could be repaired.

**Random changes.** The rows `Sample.*` are changes of one token in the files for FAEST and Potluck that were drawn at random and then read. Of 60 in the schemes and the threshold protocol, 4 are in the last line; of 66 in the other files, 22 are. The check also draws 150 of the 34,000 changes of one token that it can generate. Of these, 29 do not compile, a test or example refuses 8, a witness 35 and another proof 75, and three survive. Since these proofs were not read, some may need only a fix.

## Limits

The reference code implements only v3.0, so FAEST′ and Potluck are compared with our own code only. The MPC protocols are replayed on small programs but not on the presigning circuits. A run shows that a reduction does no key search only on the path it takes.
