# Sealing unusual tables

This folder goes with [The 60 kB block proof is complete on every satisfying table](../../../notes/short-proofs/seal-completeness.md). `sh run.sh` builds the recursive design's circuits with [our prover](../../shared/recursive-proof), and gives `call_blocks.out` and `sealing.out`.

`call_blocks.py` is the check of Lemma W. It reads a seal's circuit file, finds the blocks whose call is switched on by the constraints, and lists any other block in which the circuit reads the words of a call. As a control, it then switches off one call.

The program for `sealing.out` is [`sealing.rs`](../../shared/recursive-proof/circuits/src/bin/sealing.rs). It first prints where the circuit reads outputs and carries. It then takes honest tables of the seal, draws at random every word that the circuit leaves free, and proves and checks them. Each table is also broken in one word that the circuit reads. The prover refuses such a table, so the program forces it on, to see the verifier refuse too.

`sh run.sh WORK` makes both runs on the seals of [the recursive module](../../recursion/tower-recursive-module), from the folder that its programs write, and gives `module.out`. The first run is made on the seal of each variant, `five` and then `eight`, which give the same lines. The second run checks the proof and leaves the accumulator unchecked.

`retries.py` computes the figures of the page's section on trying again, and gives `retries.out`.

[The cheating provers](../../recursion/self-verifying-proof-format/cheaters.out) include seals over forged children.
