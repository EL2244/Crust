# attacks-gyre

## Overview

This crate is a collection of attacks on [Gyre](../../../specs/gyre.md), executed on the source code of [gyre](../../gyre). The attacks each switch off one protocol rule or trigger one event that the security model rules out. Every attack comes with a control that makes the same move with all rules enforced, or with the event absent. Whenever an attack recovers a key, the test signs a message that no party approved and has an unpatched verifier check the signature.

`build.rs` produces two copies of the crate and its worked host and makes their private items public. The tables in `rules` gate single-line edits to the first copy behind switches. The second copy is where the tables in `variant` build [the variant for copied processes](../../../proofs/resets-gyre.md#3-the-variant). A switch that carries no edit belongs to a rule for hosts, callers or verifiers, and such rules are enforced in `src/world`. A change to an edited line of the crate breaks the build, and the failure names the table row involved.

## Assumptions

The adversary controls the coordinator in all attacks but those on the identification of cheaters. Attacks have read access to messages and to the memory of corrupt parties. Copies, faults, repeated draws and reads at an honest party are all counted, and the counts are printed with the outcome. Sizes match ML-DSA-65 everywhere, and the tests call real ML-KEM-1024, ML-DSA-87 and cSHAKE256. The four ignored tests in [counts](tests/counts.rs), of [up to 7.3 million attempts](outcomes/counts.txt), use one key and [an oracle](src/ideal.rs) with values in the clear. The same leakage appears in short runs on the members themselves.

## Running the tests

    cargo test -p attacks-gyre
    cargo test -p attacks-gyre -- --ignored --test-threads 1   # five long runs, 1 to 5 minutes each on four cores, 3.3 GB

The tests use fixed seeds. The outcomes of a test are compared with its `outcomes` file, which gives a line to each attack and its control. Set `WRITE_VECTORS=1` to regenerate these files.

## Test index

| Tests | Rules and events |
|-|-|
| `same` | with no switch on, both copies send the bytes of the crate |
| `products`, `second_batch`, `arguments` | pads, the cap on the list, the test of dealings, the check, votes and the lock, batch seeds, a repeated draw |
| `openings`, `schedule` | robust openings, echoes, spent attempts, the own test before a mask, faults in c and A, stored shares |
| `freed`, `stack` | late reads of freed blocks and of the stack |
| `records`, `seeds` | records, labels, link keys, certificates, the degree of a move, seeds and keys that are known, read or kept |
| `blank` | an identity key of bytes 0 or 255 at one place of a record, under which anyone signs; its lines are in the outcomes of `records` |
| `blame`, `erasure` | false names under an honest coordinator, and the two rules of erasure with their premises |
| `counts`, `reduction` | the window on psi, a false t or D, masks of rejected attempts, streams reduced modulo q |
| `copies` | copied processes against the specification and the variant |
| `copies_blame` | names and failed batches under an honest coordinator of the variant, beside cheaters or twins |

The hosts, the callers and the judge live in `World`. The adversary's coordinator is `desk::Side`, and the adversary's computations are in `algebra`, `bounds` and `ideal`.

## Verification status

Nothing in this crate is proved. An attack that succeeds shows that the rule it disables is necessary. A control that fails shows only that this particular move fails.

## Limitations

The thresholds in most attacks are 3 of 4 or 5 of 7. Some attacks need two rules switched off at the same time and are marked to say so. A reported number of attempts is what these solvers need and should not be read as a lower bound. The freed-block read depends on the allocator the test uses. The stack read needs a member that does not sign, because a later step writes over the copy. The Rust types deny an attack access to most secrets of honest parties, but the seeds are fixed, so it takes the source of an attack to show that it draws none of a host's seeds.
