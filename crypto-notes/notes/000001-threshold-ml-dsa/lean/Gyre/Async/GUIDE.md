# Gyre without a synchronous network: a reader's guide to the theorem

This folder contains proofs of unforgeability and safety for the asynchronous form of Gyre, all the way from key generation through resharing to signing, with an honest majority and static corruption. They culminate in the theorem on the online game (`Gyre.Online`) and inherit its assumptions, which are those of ML-DSA-65 and another MLWE instance for the commitments. The rest of this guide covers the results, recommended reading, and the points where the model diverges from the specification.

## What is proved

`Statement.lean` holds the short claims, and `Main.lean` proves them. Take an adversary that makes at most n hash calls and a actions, in a run with at most N attempts, N_G keys and N_C commitments. A call of a stream gives one value, so a block of 136 bytes of the specification's hash costs up to 46 calls.

**Unforgeability** (`Claim.Unforgeable`). The adversary wins with a signature that the FIPS 204 verifier accepts under a key of the run, on a message that is not *backed*. A message is backed if, in one signing session on the key, T or more members include more than f honest ones, and each honest one approved the message and echoed it. The chance of a win is at most the sum of:

| Term | Source |
|-|-|
| for each of N_G keys, one forgery against the stock ML-DSA-65 signer (all of t shown, at most N queries) | online game |
| for each key and attempt, one term of ML-DSA-65's own MLWE | online game |
| for each key, N · E min(1, 7/4 · fine(A)) + N · 2^-299 | online game |
| for each of N_C commitments, one term of MLWE with six rows and a binary opening of 3,584 bits, another instance than ML-DSA-65's | hiding |
| (n + a) · 2^-230, at the bound on soundness errors that serves all committees (`Claim.Serves`) | a false dealing, check or product passes, or a hidden key or salt is guessed |
| 2^-137 | twice the chance that the commitment matrix does not bind |

- The term on `fine` has a mean of at most N · 2^-394 over a uniform ExpandA (`Gyre.Online.Small`). For FIPS 204's fixed ExpandA its size is a premise.
- The strong form has a strong forgery against the stock signer, and N · L · 2^-25600 more for each key, where L bounds the signer's passes. It counts each accepted attempt of an attempt set as given.
- `Claim.FromHighBits` carries the ordinary form to the standard key, which shows t1 alone. Each forger then asks for about 2^38 more signatures, the share of atypical keys is a premise, and the linear programs that find t0 have no count.
- `Solvers.Lazily` shows that each solver has the distribution of code that runs the adversary once and reads at most 2^54 + 4ℓ + 2 N_C entries of its tables for each action, with ℓ = 3, and N_G more at the end. It counts calls and reads, not work or draws. So the count binds the three tables that the adversary's calls read, the hash on ω among them, and `Solvers.DrawsNothing` covers the other three: the simulator, the one part of a solver that names the sets S, is code with no draw. These are two claims on two codes, each said to exist; no claim gives one code with both properties. The count is loose. At 17 of 25 and 2^64 signatures it allows 2^130 reads or more, which by [estimate](../../../code/calc/terms/gyre_log_reads.py) leaves no bound on the terms of ML-DSA-65's MLWE. `Gyre.Own.onLog` reads these terms at the masks' own width, with the same count, where they come to about 2^-83 for each key at 2^78 actions, if a solver's work is its reads at 72 gates each.
- The stock games draw the seed, the key and the nonces ideally, and the standard's instance has L ≥ 814. The solvers compute the hash of a DEAL, the encoding of messages, FIPS 204's hash and ExpandA, which are arbitrary functions here.

**Safety** (`Claim.Safe`). Outside a chance of (n + a) · 2^-230 + 2^-138, the last state is sound: no honest party is named, honest holders agree on each decision, digest, proof and opened value, each attempt meets one message and one challenge, and each held output holds true shares of one key.

**Quantum adversaries** (`Quantum/`). The same computational terms stand inside the square-root form of the one-way-to-hiding lemma, for an adversary with q oracle slots in d layers. One claim keeps digests ideal and has the ordinary, approval and strong forms. A second uses a hash for digests and has the ordinary form, counted at a held message. The engine's terms there are `Rule.luck` and `Quantum.chainBound`. Binding is paid twice with ideal digests and once with hashed ones, at a chance that another claim (`Rule.Unforgeable`) bounds by 2^-138. Each solver is built from the quantum adversary, under two premises on what a solver may hold: private random functions, and, with ideal digests, a list of dealings that it reads in superposition. `Quantum.Seeded.Whole` and `Quantum.HashedSeeded.Whole` are the forms to cite: there the adversary calls the hash on ω in superposition, and the solvers read it as they go. In `Quantum.whole` that hash is a classical input, which each solver draws whole.

**True keys.** The bounds above count forgeries under the keys of the run, whose t is read from true points. The claims in `Links/` have a wider win at the same bounds: the adversary also wins if an honest process, a client among them, holds an output with another key than the one that the resharings below its key generation opened, or one that its session's committee did not move at its threshold (`Links.Astray`). That committee is the old one, or the target itself in a key generation, and its corrupt members count with no echo. The strong win holds the ordinary one. With hashed digests a message counts as given there only if it is held and backed. `Links.OverFrames` and `Links.Framewise` state this over ideal frames, for classical and for quantum adversaries. That held shares are true, and that the opened key has the values of the key generation, follows from `Claim.Safe` alone.

**Lasting links** (`Links/`). The three bounds, with the wider win, carry from ideal frames to records and lasting links, in runs where no two honest messages share a slot, at terms for the links' signatures and KEM and the chance that a message does not decode to itself.

- The code of messages is not the specification's, and no claim bounds the length of a record.
- The terms of the links are advantages of solvers in an environment that draws the game's tables whole and runs its steps. This work is not counted, so these terms do not end at ML-DSA-87 and ML-KEM-1024 as they stand.
- A query in superposition reads one value of a stream, where `Seeded.Whole` counts a whole stream once. So a block of 136 bytes counts as up to 46 queries, which is 5.5 bits on their number.
- Each solver of the protocol's bound lies near a named quantum program, given the code that `Seeded.Whole` says exists. The forgers of the links' signatures are not named as quantum programs.

## The game in brief

- A *party* is a number, and the set of corrupt parties is fixed before the run. An honest party may run any number of *processes*, all started from one disk, at any time. So restored backups and clones are part of the game.
- The adversary chooses every step. It starts or stops a process, makes it approve a committee, a task or a message, makes it act, delivers a message, injects a message of a corrupt party, or lets a process read a log entry. It writes the logs, so it may show different logs to different processes.
- The run starts with no key. Processes generate a blank output, open its key in a resharing, reshare it again and sign. Each session may fall back to its slower path at any time.
- After each action the adversary sees all messages and signatures, less the keys and leaves in frames between honest parties and the shares given to honest parties.
- The protocol's own hash and all honest draws are uniform tables on finite sets of inputs, and each claim holds for all large enough sets (`∀ᶠ S in atTop`). The hash that gives rho from ω is a uniform function, read by counted calls. FIPS 204's hash and ExpandA are arbitrary fixed functions.
- An honest process approves only committees with at most f corrupt parties and 2f + 1 ≤ T ≤ N ≤ 128.

## What to read

The short claims rest on about 1,400 definitions, fields and constructors. A reading order, under `Statement/`:

| Step | Modules | What they define |
|-|-|-|
| 1 | `Model/Types`, `Model/Parameters`, `Model/State`, `Model/Step` | sessions, frames, entries, facts; the parameters; one step of the game |
| 2 | `Acts/*`, `Model/Log`, `Model/Dealing`, `Model/Outputs`, `Model/Attempts`, `Model/Kings` | each act of an honest process, rule by rule |
| 3 | `Plan/*`, `Sumcheck/*` | the numbering of dealt values, and the proofs on products |
| 4 | `Circuit/Base`, `Circuit/Signing`, `Circuit/Forms`, `Game/Signing`, `Game/Run` | the circuits, their forms on shares, and the game with chances |
| 5 | `Game/Digests`, `Game/Approval`, `Game/Strong`, `Model/Claims` | the adversary's view, and the winning conditions |
| 6 | `Game/Ideal`, `Game/Simulator`, `Circuit/Online`, `Game/Ordinary`, `Solvers` | the simulator, the reductions that the terms name, and their counts |

Steps 1 to 5 define the left side of the bound, and step 6 the solvers on the right side.

## The proof in five steps

1. The game with digests is carried to a game that shows leaves and hides keys by an offset (`Digests.Carries`).
2. That game is coupled, action by action, with a simulator on an ideal that holds keys, commitments and attempts, outside lucky passes (`Proof/Keys`). The invariants of the model (`Proof/Model/Top`) carry this step.
3. Commitments to honest shares become uniform, one MLWE term each.
4. The ideal's keys are routed, one at a time, to the circuit's game for one key.
5. The circuit's game equals the online game (`Circuit.Online`), because the preparation of an attempt has the same distribution as masks drawn at the message.

## What the model takes as ideal

These events lie outside the Lean bound, and a citation adds a term for each by hand.

- Identity signatures cannot be forged, and frames between honest parties are private and authentic.
- Each process has a fresh life. Honest draws are uniform, where the specification derives them from a storage seed and fresh bytes, and salts from that seed and a dealt value ι, which the model counts among the later values and never reads.
- A digest holds its input but for a hidden part. So collisions, late preimages and a hidden leaf found before its dealing are hand terms. The claim with hashed digests removes this for slices, leaves, key hashes, totals, roots, vectors and chains. There sessions, outputs, headers, DEALs and proofs still stand for their own digests.
- The pads that encrypt stored shares are uniform, and no call reaches them.
- The caps N, N_G and N_C are kept by refusing an action.

## What the model changes

No claim shows that these changes lose no run of the specification, or takes the step from the model's values to the bytes of the specification.

*Guards that the rules lack.*
- A step asks for points of every counted dealing of its run, where rules R8 and X1 ask for those that it reads. This matters in box M at a step that reads no value of DEAL 2.
- An invalid statement does not end the wait of rule R4.
- A leaf that the adversary names for an honest dealer is read with the dealer's own hidden part.

*Layouts.*
- The columns of rule D4 hold whole masks, shares and openings, and rule D5 has 10,752 claims a chunk for 5,120, so one more round.
- Rule M2 indexes its claims by their place in the list, and the hash of a vector is a call that tests its salt.
- The steps after the message run and cut their columns attempt by attempt, and the first of them also opens mu.
- ω opens in a step of its own, on the same FIX as the commitments.
- Rule S1 adds its pad in F_q, place by place, under the process's life. The pad names the session and the position, and rule S8 reads the session from the output. The rules also name the output's two committees, which are the session's in each output that an honest process holds while all approved committees are within their bounds.
- An output does not name the committee that signed it, and rule S7 takes any approved committee, also for an output that is blank or reveals more than a shares. Rule S5 tests neither the output's own committee nor whether it is blank or how many shares it reveals. Rule S8 does not test the nonce, and a client of rule W5 does not test the task's committees.
- All values lie in one field that holds the fields of both degrees.
- In box P the model's chain folds bit 0 of a claim's index first, and the bytes fold the top bit first, so their masked values are the model's on bit-reversed indices.

## What is left out

Progress and time, erasure, adaptive corruption, running time, several deployments, light clients, a bound on N_G from the rules, the range of the key's values in the safety claim, and SampleInBall past 256 bytes. The safety claim is stated for the game after step 1, which shows the adversary more.

## Witnesses and controls

- One run of the top game goes from no key to a backed message and a valid signature, with four parties, one of them corrupt, and no fallback. It does so for each hash H, each ExpandA and each key in range. Its nonce equals its mask, and the challenges of its dealings and proofs are zero. The witness that each winning event has a chance above 0 takes H = 0, where those events are easy to meet.
- The same run goes through in the game with hashed digests (`Quantum/Witness/Spec`), in at most 100,000 actions and with no two equal heads among the inputs that it hashes. An honest process reads the signature from its opened values. Box M does not run there.
- In both games the run also goes through on records and on lasting links (`Links/Witness/SignsSpec`). A courier carries each message between honest parties, and loses only the chance that the set-up of the links fails (`Links/Witness/CarrySpec`). No claim bounds the length of a record, and no control shows that the run needs an opened record.
- Each rule that a theorem needs has a *flag* that switches it off, and the theorems take all flags off. For 175 of the 192 flags, 164 alone and 11 only in a pair, a control shows a run on toy parameters in which an invariant of the model fails with the flag on (`Witness/Control`).
- Three controls reach the game with chances. The simulator claim fails, for the written simulator, if the offsets of keys (`Witness/Keys/Ctl`) or whole roots (`Witness/Digests/Ctl`) are shown, and the safety claim fails if a process joins without approval (`Witness/Short`).

## Relation to the common game

The game of `Common.Threshold` gives each party a machine that calls oracles one entry at a time. Here an act is a function of whole tables, and one state holds all processes. No theorem ties the two games. In that game's terms, *backed* reads as level 1 at approval and level 2 at the echo, for runs in which each committee that any honest process approves has at most f corrupt parties and 2f + 1 ≤ T. That game also protects a key when fewer than T agree to an unfit committee, which is not covered here.
