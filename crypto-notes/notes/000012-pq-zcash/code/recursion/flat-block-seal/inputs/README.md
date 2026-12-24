# Circuit sizes and speeds for the seal's cost model

This crate supplies the inputs of [the cost model](..) from [the BLAKE3 wallet proof](../../../shared/blake3-proof). It needs AVX-512 and carry-less multiplication.

    RUSTFLAGS="-C target-cpu=native" cargo build --release
    target/release/gate_form > ../gate_form.out      # about four minutes
    taskset -c 0 python3 ../timings.py               # one core; give more cores for jobs in parallel

## The gate form

`gate_form` runs the wallet proof's verifier in the mode that records its constraints, and reads them as a circuit in the sense of Construction 1. A committed value is advice, with one check wire for each bit. A field product lies in the layer above its highest operand, and its left operands are the bits of one factor. Squares and products with constants are linear, and cost nothing.

| File | What it holds |
|-|-|
| `trace.rs` | The verifier's words, sorted into inputs, hash calls and rows of field products, and the projection from $w$ to the proof |
| `call.rs` | One BLAKE3 call as XOR and AND gates, with advice every 4, 8 or 1 bit positions |
| `claims.rs` | The two matrix claims as products of at most $2^j$ groups (Lemma 1) |
| `form.rs` | A greedy choice of the committed values, the lengths $W$ and $\nu_l$, and the test of consistency |
| `backward.rs` | The verifier's pass of steps 4 and 5, which pulls weights in $\mathrm{GF}(2^{128})$ back to the committed bits |

For each of three shapes there are four forms: depth 4, depth 8, and two that commit every hash gate, one with the field products all in the first layer and one with them spread over four. The $\nu_l$ allow for the products of the groups that the claims use, which at depth 8 are fewer than $2^j$. The string holds the proof with each copied digest written out, and the projection drops the copies.

The tests check that an honest string and the zero string are consistent, that the projection returns the proof, and that the pass agrees with the values on the wires. At 1,466 calls they also compare the verdict with the verifier's on altered proofs, flip single bits of each kind, and try a proof made for other matrices under the registered key, which only a matrix claim refuses. That the form is exact for all inputs rests on the verifier's recorded constraints, and is tested only.

## Timings

`timings.py` prints medians for a merge of 16 wallet proofs, in ms per proof. *Witness* covers the run of the verifier, the accumulation of matrix claims and the calls' traces. *Sumchecks* covers all rounds between the first commitment and the second, and `rows` is the part that switches rings and folds the rows. It also times a 64-bit butterfly of the additive FFT and the verifier's pass. `timings.out` is from a Xeon Platinum 8488C.
