# The seal's circuit files

These programs make and test the circuit files of [the seal](../../../../notes/recursion/masked-wallet-aggregation.md). [FILES.md](FILES.md) describes the files byte by byte, and `files.py` reads and writes them.

- `build.py` takes the programs $P_V$ and $P_S$, builds the slot program and its schedule, computes the advice $L$ and $u$ for the 19 formats, and writes the image.
- `section2.py` compares an image with Section 2 of the page. It prints the counts, and runs the tests on the anchor constraints, the lanes, the schedule, the levels and the pads.
- `real.sh DIR` builds the files from the repository. It compiles the circuits of V and S and the programs that verify their proofs, writes the image, and proves payments on a synthetic chain, whose keys come from a fixed seed. Its output is `section2.out`. The programs are filled up to 761 hints each, a chosen size; 577 and 570 would do.
- `pack.py` cuts lists and records of any number of groups from these proofs.
- `Release.lean` runs `Cfg.relY` on an image, part by part and whole (`release.out`). `controls.py` plants faults in the files and shows the part that refuses each (`controls.out`).
- `sample.cpp` writes stand-in programs with records that pass, for tests. They have the parts of a wallet proof's verifier, in a small size and at the counts of `formats.py`, and prove nothing. `run.sh DIR` builds both sizes and compares them with the page (`sample.out`).

The scripts need numpy, and the provers need AVX-512 with GFNI and VPCLMULQDQ. `python3 ../../../systems/proof-tower-machine-checks/build.py MATHLIB OUT --unit shared/recursive-ledger Release.lean ../../../short-proofs/graded-tower-seal/proofs/lean/GradedCircuits.lean` compiles the Lean program to `OUT/bin/release`, where `MATHLIB` may be the note's folder `lean` once it is built. It reads its advice with the modules of those two folders. [SealCheck.lean](../../../../lean/shared/recursive-ledger/SealCheck.lean) runs Lean's checks on an image, on records and on seals: in `lean`, `python3 build.py --exe shared/recursive-ledger/SealCheck.lean image IMAGE` runs the first and leaves the program in `_build/bin/shared/recursive-ledger/`. [FileChecks.lean](../../../../lean/recursion/masked-wallet-aggregation/FileChecks.lean) runs the two tests for completeness.
