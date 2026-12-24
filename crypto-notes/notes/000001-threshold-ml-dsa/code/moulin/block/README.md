# moulin-block

This crate implements Moulin with a single block per session, using the variant on the large ring at 164 bits. It is unaided Moulin, meaning the signers prepare their nonces with neither helpers nor an honest majority. Each session consists of a single block of 238 attempts, an attempt being one nonce used with one challenge. Within a block, the nonces share their secret signs along lines. A block sends [roughly half](../../calc/moulin/block.py) as many bytes per signature as [batches of 32](../../calc/moulin/costs.py), although the first signature has to wait for the entire block.

See [moulin-block.md](../../../specs/moulin-block.md) for the specification. The idea is explained in [the page](../../../ideas/test-hidden/block-sessions.md), which also presents a variant on modules over ML-DSA's ring that has no code. Key generation, resharing and the online rounds are identical to those of [moulin-unaided](../unaided), while the maps of the nonce come from [moulin-lines](../lines).

Signing takes place on the lattice engine. The feature `insecure-engine` supplies a plain engine as a stand-in for tests, one that reveals every value to the coordinator.

## Assumptions

Apart from the differences below, the model and the caller's duties are as described in the [README of moulin-unaided](../unaided/README.md).

- The caller keeps a single `Tables` for all blocks. It must hold it in memory and never take it from a disk or a snapshot, since a false table can give the key away ([duty 3](../../../specs/moulin-block.md#4-duties-of-the-caller)). A signer reads the task with `read_task`, looks up its share under the name the task gives, and then calls `Tables::prepare`, which expands tables only for a quorum of the key's committee.
- One of the problems underlying the engine differs, namely ring-LWE in degree 16,384 at 164 bits, which has 657 samples rather than 177.
- The committee assigns each key either the set `BLOCKS` (up to 40 signers) or the set `WIDE_BLOCKS` (up to 128). As a result, a key is tied to a single parameter set and cannot be used for a plain batch. `WIDE_BLOCKS` has the weaker bound. With 2 signers it needs 1.9 attempts per signature, whereas `BLOCKS` needs 1.7.
- Blocks use `engine::long::Lattice`, while key generation and resharing use `engine::Lattice` and fail to build on the long engine.
- The proof covers $`2^{60}`$ attempts and, for each key, $`2^{52}`$ blocks that reach their coin, spoiled ones included. No party counts them.

The most important of the caller's duties are the following two.

First, the caller must supply a fresh seed to every block and must never clone, resume or restore a session. As in moulin-unaided, the key can be exposed if the only honest signer is given a repeated seed or has its session cloned or resumed from a snapshot. In moulin-unaided, the key remains secret provided that every session includes an honest signer that is not cloned or resumed from a snapshot, is not given a repeated seed, and is never corrupted, also after the session has ended, and whose stored state is never read. [A pen-and-paper proof](../../../proofs/block-sessions-lifts.md) establishes the same for blocks.

Second, the caller must limit the number of live blocks and the rate at which new ones begin. No party has to consent before a block starts, which means the coordinator can unilaterally make a party upload [153 MB](../../calc/moulin/block.py) and then abandon the block.

## Running

Run the commands from the `code` folder. The times were measured with eight threads:

    cargo run --release -p moulin-block --example demo        # 2 of 3, four minutes and 3 GB; add 17 25 for 17 signers, nine minutes and 18 GB
    cargo test -p moulin-block                                # runs, lies, hostile messages, vectors; four minutes, 4 GB
    cargo test -p moulin-block -- --ignored                   # the lattice engine on whole blocks (lies, memory) and hostile messages; rates; an hour, 13 GB
    cargo bench -p moulin-block --bench rows -- 17-of-25      # three blocks, half an hour and 18 GB; also 2-of-3, 3-of-5 and 7-of-10
    cargo run --release -p moulin-block --example maps_share -- 2 3 5   # the share of the two maps in a signer's work on a block (runs/maps_share.txt)
    bash check.sh reference moulin-block                      # the second program of moulin-unaided on block.txt; also -block-run, -block-wide and -block-lattice
    bash ct.sh moulin-block                                   # branches and indexes on secrets; divisions and floats with tools/ct/valgrind/build.sh
    python3 calc/moulin/block.py                              # layout, conditions and bytes, by a script

## Correspondence with the specification

| Section of the specification | Code |
|-|-|
| 1, key sets 5 and 6; the task of kind 5, C1 and Table 1 | `committee::BLOCKS` and `WIDE_BLOCKS` in moulin-unaided; `task`, `block::admit`, `suite` |
| 2, the coin and the public signs | `Block::multiply`, `maps::Lines::new` |
| 2, the nonce; the transposes | `program::Nonces`; `maps::Lines`, `maps::Mixer` |
| 2, the layout | `placement::Placement::new` |
| 3, constants and sizes of sums | `engine::long` in [moulin-mpc](../mpc) |
| rounds, final check and loading | `block::Block` |

## Proofs

This form is row 0 of [the proof file](../../../proofs/block-sessions.md), whose results [a second file](../../../proofs/block-sessions-lifts.md) extends to stronger adversaries. Both are paper proofs.

For both key sets, Lean proves bounds for two models of the protocol, each including the engine. Both models have static corruption and classical adversaries, give each request a single attempt, use one key from a single try of key generation past the engine's final check, fix committees up front and have no key file. In [the first](../../../lean/Block/Joined/Main.lean), the channels, coin tosses, reference string and pads are ideal. [The second](../../../lean/Block/Active/Free/Main.lean) has real messages and pair keys that are exchanged, behind a screen that blocks any message under a pair key not created yet. It keeps ideal the nonces, the local coins, the constants of the reference string, the passing of seeds, the pads of nonces and of key shares, and the store of the engine's outputs. The refinement proofs further on extend to both. In the bound of the first model, and in `bounds_carry` and `joined_bounds_carry` below, one command to move the key to a committee whose corrupt parties reach its threshold makes the key count as lost beside $`T - 1`$ corrupt parties, even if the command is refused, and no later forgery counts. Further theorems remove this loss, so that a refused command to move the key does not end any count of forgeries, either [in the model](../../../lean/Block/Plain/Main.lean) or on the code ([over ideal preprocessing](../../../lean/ties/Refine/MoulinBlock/Refused/Main.lean), [on the engine](../../../lean/ties/Refine/MoulinBlock/Refused/Joint/Main.lean), [in numbers](../../../lean/ties/Refine/MoulinBlock/Plain/Main.lean)). This rests on a premise that no party can test and that the caller must ensure: no honest holder deals toward a committee whose corrupt parties reach its threshold, and no honest party runs another session on one.

The crate is translated to Lean by Charon and Aeneas (`lean/ties/Rust/MoulinBlock`), and refinement proofs in `lean/ties/Refine/MoulinBlock` connect the code to the model. In three places the proofs identify one thing with another:

- a pointer to a map with the map's two functions;
- the wiped box with `Box`;
- `Prep::long` with `Prep::new`, whose body it shares.

A build-time test stops other sessions from using the long engine. Doctests exercise it, but the proofs do not use it.

For the suite `Eighteen` and 64-bit words, the only axioms behind the theorems are Lean's three standard ones. Each theorem and its premises appear in [`TOPS.txt`](../../../lean/ties/Refine/MoulinBlock/TOPS.txt) or in the file of that name in the subfolder `Plain`, `Lists`, `Active`, `Refused` or `Refused/Joint`.

| Theorem | What it says |
|-|-|
| `settled`, `maps_refine`, `programs_refine` | The windows of the rejection test, scales, thresholds of the noise, maps, layout and program are those of the [joined model](../../../lean/Block/Joined/Statement/Joined.lean), under the signs of any toss and on any replies of the right length whose values are reduced modulo the field's prime. |
| `engine_refines`, `joined_to_model`, `fitted` | Each call of `engine::long::Lattice`, made in order on replies of the right form, sends the messages and makes the tests E1 to E7 of the model's party, on values read from streams, and it meets what a block asks of an engine. |
| `sessions_refine` | A block, a request and `read_task` return, on any incoming bytes, the reply or the abort of that folder's specification of the bytes. No key set serves both blocks and the batches of moulin-unaided. |
| `same_games`, `bounds_carry` | With random oracles, ideal preprocessing and a trusted coin, the model's classical bound carries over to games in which calls of moulin-unaided at these parameters form the messages. The bounds hold where the model steps in on values that the code does not take, for one key, static corruption, classical queries, one attempt per request and ideal channels. |
| `joined_bounds_carry` | So does the bound of the joined model, where the model's engine runs the layout, the openings and the refusals that the code defines, and the model gives the kept rows, the live attempts and the weights of the final check. |
| `Plain.Main.priced`, `Lists.Main.priced` | That bound in numbers, with one attempt per request or with a list. For a list the code forms the message of each attempt and the model joins them. |
| `Active.Main.carries`, `Active.Free.Main.in_numbers` | The bounds of the model on real messages carry over in the same way, the first where a read under a missing pair key voids the win, the second in numbers behind the screen. The engine's parties, channels, screen, order of rounds, spent attempts and verifier stay the model's. |
| `Plain.Main.once`, `apart`, `dithered`, `sliced` | The calls that start a request take each prepared attempt once. In the specification of the bytes, the public signs read streams that the engine's projections do not, each dither reads bytes that no other dither and no pad reads, and each entry of the zero-share pads one coordinate of one nonce. |
| `key_sessions`, `joined_to_model` | Key generation and resharing of moulin-unaided run the layouts, programs and engine of the same model. In the specification of the bytes a signer's run up to the loading is, less its nonce of round 0, its pads, its own part in the tosses and the final echo, a run of the model's party, each attempt serves once, an honest block ends or stops at a test, and on true shares an attempt signs if an offset and the rejection test pass and it keeps three bounds. |

The theorems leave these gaps:

- No bound is carried to the sessions on bytes or to the engine's code.
- No theorem states that draws from streams follow the model's distributions.
- No theorem states that an honest block passes its tests.
- Hash, G, PRF, SHAKE and ML-KEM enter as external calls, and the model of streams is taken on trust.
- The compiler, the translators and the models of Rust's library are trusted, and timing and wiping lie outside the proofs.

The proofs accept the harmless source changes in `mutants.tsv` and reject the harmful ones. They also reject the changes in moulin-mpc's `mutants-long.tsv` and those from `tools/mutants.py --auto 30`, with one exception, located in the untranslated test suite `Ten`. After compilation, the translation runs on faster versions of the models of Rust's library, plus a [hand-written plain engine](../../../lean/ties/test/MoulinBlockRun.lean) and stand-ins for ML-KEM and the Keccak permutation ([moulin-block-run.sh](../../../lean/ties/test/moulin-block-run.sh)). It reproduces block.txt, run.txt and wide-run.txt of [the vectors](vectors/README.md) up to signatures that verify.

## Tests

- **Whole blocks.** Both the demo and the benchmark run whole blocks on the lattice engine and pass each signature to three public verifiers. The default `cargo test` runs whole blocks on the plain engine; the verifiers accept both one request on such a block and blocks of ten attempts.
- **Formulas.** Tests in `src/program/tests.rs` and `src/placement/tests.rs` walk through the [formulas](../../../specs/moulin-unaided-engine.md#5-programs) of a whole block and confirm that:
  - each mask is spent on one opening and read in later rounds only;
  - each random sign or bit is used in one role only;
  - the nonces coincide with their definition over the integers;
  - in both parameter sets, the noise obeys the specification's thresholds on both sides of each one;
  - in both parameter sets, each rejection test opens an exact value;
  - an integer vector bounds the norm of the matrix of paired ciphertexts.
- **Lies and refusals.**
  - The session ends at whichever parties see a planted false opening in rounds 3 to 11, a false coin or a false key.
  - `tests/lies.rs` runs some of its lies on the lattice engine, and one of those on the engine's projections.
  - Parties turn down tasks of other kinds, key sets and committees.
  - A new committee signs its key file in a block.
  - Sessions of moulin-unaided will not build on the long engine (`src/builds.rs`).
- **Hostile messages.** With any one message in the preprocessing of a block of ten attempts altered, one at a time, there is no panic and no false signature; the tests of moulin-unaided tamper with the messages of key generation and of the online rounds. The default run covers a sample of the cases and stops after 20 seconds, while `HOSTILE_SECONDS=0` runs [them all](runs/hostile.txt). The plain engine is the test's default. Cases on the lattice engine are run in parts with `HOSTILE_FROM`, and none of them shows a fault.
- **Engine tests.** The engine's own tests also run with the new constants, using short layouts.
  - `tests/whole.rs` plants lies in a whole block on the lattice engine with 2 signers. Any one of these lies ends the session, and an honest twin accompanies each run.
  - The lies it plants are: long projections, a false projection, a false square in a late pair, a false sum of the last line, the last ciphertext moved with and without a product that hides the move, and the longest centred residues in the 279 unsquared ciphertexts.
  - The default run plants the same lies in a small block.
  - `block.py` gives the same pairs and bytes.
- **Secret handling.** Tests on the plain engine that fix no bytes confirm that:
  - each secret stream is used once;
  - each share receives a fresh pad in round 4 and all later rounds;
  - dithers have the widths the specification sets;
  - public signs follow the coin;
  - the keys of a party's coins are erased when last used;
  - none of the secrets searched for remains in a heap block that a block or one request has freed.

  Among the secrets searched for are the first values in the buffers of the two maps and of the loading. A second search names no buffers. In sampled words of freed heap blocks, it finds none belonging to a single signer (`tests/freed.rs`). A session's state is zero at the moment it is freed (`tests/places.rs`).
- **A second program.** [check.py](../unaided/reference/check.py), written in Python from the specifications, meets [all four vector files](vectors/README.md).
- **Mutants.** These tests and `tests/sizes.rs` catch the source and driver changes that [mutants.tsv](tests/mutants.tsv) lists.

## Limitations

- **The plain engine is meant solely for testing.** Enabling the feature `insecure-engine` brings in the plain engine and blocks of ten attempts, and no security is claimed for them. Nothing in the build stops a caller from enabling it. Hostile messages, `ct.sh` and the lies of the default run use such blocks. On them `ct.sh` finds no branch, index or division on a secret, on either engine, for x86-64 and x86-64-v3.
- **Aborts are not identifiable.** The protocol identifies no party. Even one party can ruin a block, either in its last round or with a false offset on the commitment $`\mathbf{w}`$. No check covers such an offset, and its only symptom is attempts that fail.
- **Blocks may fail or run out of attempts.** Of blocks with 2 signers, honest checks end 0.08%, and of blocks with 128, 5% ([block.py](../../calc/moulin/block.py)). When a block ends this way, the caller starts another. One approved message can exhaust every attempt in a block.
- **Old shares linger.** A resharing's key file waits for a block that passes, and until one does, the old shares are kept.
- **Memory use is high.**
  - When there are 2 signers, a party holds 1.1 GB of heap between rounds. The peak, 1.5 GB, comes in the call that forms round 13, whose timing the coordinator chooses (`tests/whole.rs`, from a count of the bytes requested from the allocator).
  - A ready block occupies 52.5 MB ([runs/memory.txt](runs/memory.txt)). Its 238 attempts account for 52.3 MB of that (`tests/sizes.rs`, which measures the attempts without the rest of the block).
  - The tables need 0.4 GB (`tests/sizes.rs`) and another 3.1 MB per signer in each sharing.
  - The coordinator also holds `Tables`.
- **Wiping is a best effort,** as in moulin-unaided.
- **Each fix is needed in two places.** A block's session, program and layout are a separate copy of the batch in moulin-unaided, and any change made to that batch must be repeated here.
- **Other crates in the build can read shares.** This crate enables the feature `internals` of moulin-unaided, and Cargo enables it for every crate in the same build.

## See also

[Measured rows](../../../benchmarks/designs/block-sessions-ring.md), [translation](../../../lean/ties/Rust/MoulinBlock).
