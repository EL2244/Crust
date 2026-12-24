# A prover for the deep pin and the polynomial test

This C++ program proves and verifies knowledge of a BLAKE2s-256 preimage, with either [the deep pin](../../../../notes/short-proofs/deep-pin.md) or [Ligero with polynomial challenges](../../../../notes/short-proofs/ligero-polynomial-challenges.md). Each follows the oracle proof and the proof format of its page, with keyed BLAKE3 as the oracle. It needs GCC and an x86-64 processor with AVX-512, GFNI, BMI2 and carry-less multiplication. It handles fields $K$ of 80 to 128 bits, and for the pin it takes $D'=D$ and $t$ coprime to $L$. The preimages come from fixed seeds. The proofs do not hide them.

    python3 run.py test > test.out
    python3 run.py time > time.out

`test` compares the hashes with the `blake3` module and `hashlib`. It then runs ten shapes with short words and at most 6 bits of grinding, on honest proofs, proofs with one bit changed, false witnesses and statements, other values of the witness's padding bits, and proofs that skip a round's grinding, set a filler bit or repeat a position. A proof for a false witness is also tried with 400 other nonces in the last round. It takes about a minute.

`time` runs the parameter sets of profile P1 at budget $2^{32}$ on one core, three times each, in about ten minutes. A line gives the parameters, the sizes of the three proofs, the mean size, and the size in the page's table. For the pin these two differ by a few bytes, since the table charges a digest in place of the positions. The times are medians, and `prove_mean` counts the last grinding at its mean. `tree_over_model` is the time of the tree over its price in the cost model.

| File | What it holds |
| --- | --- |
| `field.h` | The fields $F$ and $K$, the bases that pack the witness, and small polynomials |
| `planes.h` | Products of 64 symbols by a constant, and the pin's field $K_0$ |
| `hash.h` | BLAKE3 on one input or 16, grinding, and bit strings |
| `encode.h` | Interpolation, the additive FFT and the streamed Merkle tree |
| `relation.h` | The R1CS for BLAKE2s, and its transpose |
| `reduce.h` | Parameters, the two transcripts, the zerocheck and the descent |
| `pin.h`, `poly.h` | The two provers and verifiers |
| `main.cpp` | The commands that `run.py` calls |
