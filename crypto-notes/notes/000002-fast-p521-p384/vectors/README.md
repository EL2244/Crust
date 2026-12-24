# Further test vectors

`further.txt` contains edge cases for the operations of [the specification](../proofs/NistP/Protocol/ApiExec.lean) that [the vectors of the C and Rust implementations](../code/small/testdata/README.md) cover sparsely or not at all: `add` (P + Q), `muladd` ([a]G + [b]P), `check`, `decompress` and `sc` (arithmetic modulo n). Its lines have the same form. The `vectors` stage of [verify.sh](../proofs/tools-machine/verify.sh) runs both sets through the specification.

`gen_edge.py` writes the file and, when run with `--check`, compares it. It also generates all the cases in `edge_*.txt` there except 24. `slow_inputs.txt` and `slower_inputs.txt` hold numbers, found by [slow_fixed.cpp](../proofs/tools-divstep/slow_fixed.cpp), whose inversion takes many divsteps.
