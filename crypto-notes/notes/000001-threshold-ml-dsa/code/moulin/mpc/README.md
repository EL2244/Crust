# moulin-mpc

The crate implements the multi-party computation behind [moulin-unaided](../unaided). It targets designs where the coordinator may be corrupt and one honest party is enough. It is built in four layers:

- channels with echoes, coin tosses, commitments and shares of zero;
- an engine that generates shared random values mod $`P`$ and products of pairs of them;
- public programs on these values, whose openings all go through one final check;
- one-time MACs on the values that remain after that check.

A design implements `session::Session` for each kind of session. `Party` and `Coordinator` execute that implementation end to end, from the bytes received to the bytes sent. The specifications are in sections 2 to 5 of [moulin-unaided.md](../../../specs/moulin-unaided.md) and [moulin-unaided-engine.md](../../../specs/moulin-unaided-engine.md).

## Requirements on a design

The assumptions are those of the [engine's proof](../../../proofs/moulin-unaided-engine.md), for the layouts and programs that this proof covers. A design that uses the crate must:

- give its tasks a distinct name (`Task::design`), as the hash labels are common to all designs, and test each task against what its caller approved;
- supply a secret key to each pair of parties, and to each party a long-term secret and 64 fresh bytes in each session;
- read no lasting secret, such as a stored share of a key, before the final check has passed, since the engine may leak all values until then (in this crate the long-term secret above serves only to derive the nonce and the coins of a session);
- give the tasks of sessions on `engine::Carried` an additional name, chosen by `by_engine!` (this engine is used only through `Prep::named`, so a session that calls `Prep::new` needs no such name); admit at most 128 signers to such sessions; and, in the multiplication round, open no other value under a pad;
- use `engine::long::Lattice` only for tasks of a kind that no other lattice engine serves, so that no task runs on two sets of constants (its sole user is `Prep::long`, so sessions that call `Prep::new` or `Prep::named` do not use it);
- admit to a session on any lattice engine at most 128 signers, indexed from 1 to 128, and at most 128 new parties (only `Carried` checks the number of signers); respect the engine's limits in its layouts; never reuse a mask, row or echo name; and prove that its openings hide what they must (`program::audit` checks a program's use of its masks);
- wherever a caller can remove from the context what a party's next step reads, as `Crs::forget_parties` does, check in `Session::served` that it is still there;
- never copy or restore a session.

## Running

    cargo run --release -p moulin-mpc --example demo   # a product on the lattice engine, and a false share refused
    cargo test -p moulin-mpc                           # checks beside honest twins, hostile messages, vectors
    cargo test -p moulin-mpc --features carries        # the same, and products by carries with their vectors
    cargo test -p moulin-mpc --features carries --test carries -- --ignored  # a session of 57 by carries, and extreme fields
    bash check.sh reference moulin-engine             # the second program; also -engine-run, -engine-long and -engine-carried
    cargo bench -p moulin-mpc --bench rows -- quick    # the fixed costs of a session

The demo's session, in `tests/common/mod.rs`, is the template for a new design.

## Code map

The table pairs the steps and sections of the specifications with their places in the code.

| Step | Code |
|-|-|
| Task, sid, places and numbers of parties | `task`, `parties` |
| 3.1 Rounds, digest, echoes, coins | `channel`, `wire`, `rounds`, `gather` (the coordinator), `session`, `coins` |
| 3.2 Shares of zero and one-time encryption under pair keys | `channel`, `pads` |
| 3.3 Commitments, tosses, reference string | `commitment`, `toss`, `crs` |
| 4 The engine inside a session, and the final check | `prep` |
| Programs and their gadgets | `program`, `gadgets`, `maps`, `layout` |
| 5 One-time MACs and their check | `mac`, `check` |
| The engine's steps: Upload; JointKey; Multiply and Decode | `Lattice::upload` and `encrypt`; `Lattice::joint_key`; `multiply::send` and `decode` |
| E1; E2 | `Lattice::multiply`, and its copy in `Carried::multiply`; `project::write` and `Links::new` |
| E3; E4 and E5 on own values | `openings::test_own`; `Lattice::respond` |
| E5; E6; E7 | `Lattice::relations` and `check`; `Links::test`; `Openings::test` |
| The ring, and a plain engine that hides nothing and serves tests (feature `insecure-engine`) | `ring`; `engine::Plain` |
| Checks (C13 covers E1 to E7) | `error::Abort` |
| A dealer, channels and rows on tapes (feature `testing`) | `testing`, `program::audit` |
| A second build of the engine's files for up to 656 ciphertexts, and linear maps that a design supplies (for [moulin-block](../block)) | `engine::long`, `engine/sizes.rs`, `prep/long.rs`; `program::outside` |
| [4.4 Products by carries](../../../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional) (feature `carries`; [proof](../../../proofs/engine-carries.md)): digits and shares; the wire; Decode and the step on the reply | `engine::Carried`; `carries`; `prep/carried.rs` |

## Verification

Charon and Aeneas generate a Lean translation of the crate (`lean/ties/Rust/MoulinMPC`) that excludes the plain engine and the `carries` feature. The theorems in `lean/ties/Refine/MoulinUnaided` use no axioms beyond Lean's three standard ones, and they state:

- The channel, run with 64-bit words, for up to 128 signers and 128 new parties, on rounds whose fields satisfy `FieldsAre` with at least one field in the round fixing the sid, answers any incoming bytes with the reply or abort that the specification in that folder prescribes for them (`sessions_refine`). MAC rows give the model's shares (`macs_refine`).
- With 64-bit words and up to 128 signers, each in-order call to the lattice engine on well-formed replies, on a layout of at most 176 ciphertexts and 192 pairs, with a reference string that contains the session's parts and a program that returns weights for the layout's slots, computes for any streams the message, checks and next state that the same specification gives (`lattice_refines`). Each such call employs the messages and checks of the model's party (`founded`), and it meets the conditions that the sessions impose on an engine (`fitted`).

The proofs break under any mutation listed in `mutants.tsv`, and the proofs for [moulin-block](../block) break under any mutation in `mutants-long.tsv`.

The translation departs from the code at four points. As Aeneas does not handle trait objects, the pointer to a supplied map is modelled by hand as that map's two functions. The `lean` flag makes the translation read `channel::Wiped` as `Box` and `Prep::long` as `Prep::new` (the two bodies differ only in build-time tests), and omit the build-time tests. [moulin-unaided's README](../unaided/README.md) lists what else the proofs assume and leave out.

## Testing

Each check in the engine has a test in which a fault is injected, and an honest run accompanies that test. Tests probe the bound of E1 at its limit through `split`, and at about twice its value inside a run. The bounds of E2 and of the function `read_response` are tested at their limits. For E5, every bound on a summed or listed value comes with a test that fails when that bound is loosened. A replay that varies each random draw in isolation shows that each sent value changes along with the draw that masks it (`engine/lattice/tests/premises.rs`). The mask pm of a product is the one exception. Rounding hides it, and unit tests and the last lines of three vector files fix it.

Messages are altered in fuzzing campaigns that run the demo's session on `Plain` and `Lattice`. With the `carries` feature, the campaigns also run a session of three on `PlainCarried` and `Carried`. By default the cases are sampled. [A run of all cases](runs/hostile.txt) (`HOSTILE_SECONDS=0`) finds no fault on `Plain`, `PlainCarried` and `Lattice`; it omits `Carried`. A case reaches few places of a long message, so hostile field values are also exercised, by the injected faults and by a run with extreme field values, throughout the steps of `Lattice` and in the summed fields of rounds 1 to 3 and the carries of `Carried` (`cargo test --release -p moulin-mpc --features carries extreme -- --ignored`). The tests for multiplication by carries compare digits, offsets and shares with big-integer arithmetic at the cell boundaries. They run rows 11, 12 and 14 to 16 of the proof's table of inputs along with honest runs, read rows 10 and 13 from an honest run, and fail when any of [the listed mutations](tests/mutants.tsv) is applied.

The test vectors are known answers that this crate generates from the inputs in `vectors/README.md`. [A second implementation](../unaided/reference/check.py), written in Python, reproduces all four files.

On x86-64 and x86-64-v3, `ct.sh` watches the timing of the lattice engine in this crate's demo, in a key generation of moulin-unaided, in a resharing and a batch of four (through a separate command of moulin-unaided), and of the long engine in a small block of moulin-block. `Carried` is watched in a key generation by a separate command, which [moulin-unaided's README](../unaided/README.md) documents.

## Limitations

- `engine::Plain`, which comes with the `insecure-engine` feature, reveals every value to the coordinator. It is for tests only, and nothing in the build stops a caller from enabling it.
- The engine's unit tests run on `Lattice` and on `engine::long::Lattice`. Both build the same files, from two sets of constants.
- Enabling `carries` adds an engine, two fields of `Field`, one constant of `Engine`, and branches in the channel, the coordinator and `Prep`. This feature is not translated, so builds that enable it fall under no theorem, sessions on `Lattice` included. Any crate in a build enables it for all.
- Identifiable abort is not supported; a session that aborts names no cheater.
- The kinds of task, the echo names and the abort causes are the ones unaided Moulin uses, and a new design adds its own here. Key exchange is up to the design.
- A draw by rejection in the engine stops after 1,024 tries with a fixed value. A uniform stream reaches this cap with probability under $`2^{-1000}`$.
- Wiping is best effort. A party's session, task, engine and stored replies live in boxes (`channel::Wiped`) that are overwritten completely when freed, because stale stack bytes can sit in unused fields and in padding. The common part of a stored reply is a plain vector outside its box, and it is not wiped. With the stack prefilled with a known pattern, `tests/wipe.rs` detects no run of 8 old bytes in any block freed by a party in the demo session (after the opening steps of a call, the pattern is no longer there). For its part, `tests/erased.rs` finds the shares erased by the first message of the final check, and the engine by the last one. A design must itself wipe each result that leaves a session, and each session that it runs under a driver of its own.

## See also

[Page](../../../ideas/test-hidden/preprocessing-engine.md), [measured rows](../../../benchmarks/designs/moulin-mpc.md), [Lean model](../../../lean/MoulinUnaided), [translation](../../../lean/ties/Rust/MoulinMPC).
