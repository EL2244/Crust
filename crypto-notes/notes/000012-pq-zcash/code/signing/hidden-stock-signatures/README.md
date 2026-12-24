# Code for hidden signatures and links

This folder goes with [Hiding standard signatures inside a proof, and linking proof systems](../../../notes/signing/hidden-stock-signatures.md). It computes that page's parameters, checks its hint lemma, and holds a prototype of the link. The ML-DSA circuits, with their sizes and times, are in [shared/signature-rows](../../shared/signature-rows).

Run the scripts with `python3`. The output of each program is stored beside it, in `NAME.out`.

| File | What it does |
|-|-|
| `parameters.py` | Computes how often an honest signature has no witness (Section C), the errors of Lemma 12, the parameters and costs of the wrap link, the query counts at which the bounds and generic searches reach 1/2 (Sections D and G), the cost of the quantum reduction (Section B), and generic values of the hiding terms (Section F). |
| `hint_check.c` | Compares both encodings of Lemma 3 with UseHint on every residue. The integer encoding is exact. The two-flag encoding is sound, and exact on all but three pairs. The first line gives the compile command. |
| `wrap_toy.py` | Tries every value, pad and key on one row of a tiny wrap link (Lemma 8), with the lemma's conditions met and with them broken, and samples skipped rows under Horner keys (Lemma 9). |
| `adapter_toy.py` | Shows what short salts reveal, and samples the error of a tiny list adapter (Section F). |
| `vectors.py` | Writes [the vectors](../../../lean/signing/hidden-stock-signatures/vectors.txt) on which the Lean verifier is run. It needs OpenSSL 3.5. |

## The link prototype

`link/` joins two proofs by the linear wrap link, with either adapter. Side A (`ligero.rs`) is the proof of Lemma 12, and its own statement already proves that the value consists of bits. Side B is the binary-field prover of [shared/blake3-proof](../../shared/blake3-proof). The code is not constant-time.

    cd link
    RAYON_NUM_THREADS=1 RUSTFLAGS='-C target-cpu=native' cargo run --release > ../link.out 2> ../link_times.out

All keys and seeds are fixed test values, so standard output is the same on every run. Times and the size of side B's proof vary, and go to standard error. `link_times.out` is from one core of a Xeon Platinum 8488C.

Besides honest runs, the program tries nine cheating strategies, proofs altered before and after their columns are opened, and a small modulus at which honest provers often restart. It shows that the linked value can be solved for when pads or masks are reused (`replay.rs`, Section F). Lines that begin "mutant" are controls: they run a deliberately weakened protocol, against which the attack should succeed.
