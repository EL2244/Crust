# The receipt for a responder's tag

This is the receipt of Appendix B.2 in [Exact records for light wallets](../../../../notes/delivery/delivery-and-authority.md). `host/` holds the circuit of 26 hash calls and proves it with [the cell prover](../../../shared/cell-prototype/), in a hiding shape with one level. `device/verify.c` checks the proof on [the Cortex-M4 emulator](../../../shared/cortex-emulator/), matrices included, and reads each word of its input once.

`python3 run.py` builds both, compares the device with the two verifiers on the host, and prints `run.out`. The prover needs what the cell prover needs. The script also counts the words that no row of the circuit defines: these are the public words, the witness and the trapdoor's values. It proves false receipts, each of which passes once the one check that stops it is deleted, in the circuit or on the device. Three tests have no such forgery. The trapdoor's bit is forced by its two equations, and the device's tests that challenges are not zero would need a programmed hash.

The device takes all the public words as inputs; recomputing $a$, $g$ and $y$ adds a few compressions. A fixed word stands for the digest of the registry, and keys and paths come from a fixed seed. A last input byte tells the four keyed outputs apart.
