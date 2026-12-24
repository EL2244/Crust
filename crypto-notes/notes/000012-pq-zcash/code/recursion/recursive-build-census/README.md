# What the self-verifying proof hashes, and when

These programs go with [the page on committed wires](../../../notes/recursion/recursive-build-census.md).

## Counts

Running `python3 hash_calls.py` writes `hash_calls.out`. Working from the message lengths in [the proof format](../../../notes/recursion/self-verifying-proof-format.md), the script counts three things for each of the four shapes: the steps of the transcript, the BLAKE3 compressions needed to verify one proof (not counting its header), and how many of those compressions use one of the proof's hash keys as their chaining value. Next it totals the calls each circuit must make to verify and fold its children, and compares that total with the space available in the circuit's table. Sections 1 and 3 of the page, and section 1 of the format, rely on these counts.

## Tests on the circuits

`order` takes a folder DIR with the circuit files of the 81 kB variant, which `circuits.sh seeded DIR` in [the prover's folder](../../shared/recursive-proof) writes. Run it from its own folder.

- `order` tests the five rules of section 2. `cargo run --release DIR 300` gives `order.out`. It splits the rows of each file into equations, merges the words that these make equal, and finds the calls, their hash keys and the messages that they form. It compares the steps, trees and headers with the format (`format.rs`). It then takes the steps in order, and marks each word when a step hashes it, when a fixed digest opens to it, or when an equation fixes it from marked words (`solve` in `check.rs` lists the deductions). Last, for each circuit with children it plants up to seven faults, and it removes 300 equations, or 30 in `wr` and `wc`, one at a time, and prints those whose removal passes. It fails if a file has a fault or a change passes. It needs about 14 GB of memory.
- `sh run.sh` gives `flips.out`. It lays out the circuits in `build/`, runs the test ledger of the prover's folder to get an object of each, and flips one bit in each word of the object's output, accumulator and proof. Past the first 4,000 words of a Big object it takes every seventh word. The program is `circuits/src/bin/flips.rs` there.
- `sh run.sh lean` also gives `first.out`. It runs [Lean's check `fstOk`](../../../lean/systems/recursive-machine-checks/tools/CheckFirst.lean) as compiled code on those files, and again with the files of `pay` and `hv` exchanged. It needs the tools of [the Lean folder](../../../lean).
