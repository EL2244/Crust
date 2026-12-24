# One proof for many blocks: cost model, circuits, kernels and toy

These programs go with [One proof for many blocks, without recursion](../../../notes/recursion/flat-block-seal.md). There one non-recursive proof, the *seal*, covers the wallet proofs of $K$ blocks. The code calls a wallet proof a `leaf`.

Run each script with `python3` in this folder. `NAME.out` holds its output without arguments.

## Inputs of the model

The crate in `inputs/` builds on [blake3-proof](../../shared/blake3-proof), and needs AVX-512 and carry-less multiplication.

    cd inputs && RUSTFLAGS="-C target-cpu=native" cargo build --release && cd ..
    inputs/target/release/gate_form > gate_form.out
    taskset -c 0 python3 timings.py
    taskset -c 0 sh kernels.sh

- `gate_form` writes the verifier of the BLAKE3 wallet proof as a layered circuit, in the gate form of Construction 1. For three sizes of wallet proof and four choices of what to commit, it prints the committed bits, the left operands of each layer and the check wires, and tests consistency.
- `timings.py` times a merge of 16 wallet proofs, the FFT, and the verifier's pass through one class's circuit. Given several cores, it runs one merge on each.
- `kernels.sh` times `layer_kernel.c`, the instance rounds of one layer sumcheck for AND gates on random bits, and `sha_unit.c`, SHA-256 on 16 inputs at once. Both check their results. They need GCC, AVX-512, GFNI and VPCLMULQDQ.

`timings.out` and `kernels.out` join a run on one core and runs on several, on a Xeon Platinum 8488C.

## Sizes and bounds

- `size_model.py` is the module that prices a seal. Given a budget of work, it searches a grid of level parameters for the fewest bytes. The search ignores the alignment that a real shape needs. It reads the circuits' lengths from `gate_form.out`, and estimates those for profile P2.
- `least_blocks.py` finds the least $K$ with at most 8 kB of seal per block, along with the delay, the memory and the room left for cuts. It does so for each wallet proof, speed and budget. Its arguments select cases, and `base` is the main one. That case allows 42 ms per wallet proof, `double` allows twice as much, and the cases named `merge` take the time from `timings.out`.
- `certified_shapes.py` finds four aligned shapes and checks their round errors in exact rationals, including the bias in sampling positions.
- `deep_pin_bytes.py` prices the shorter end of Fact 1, and the model interpolates its output for the case `base-pin`. It needs numpy, scipy and `../../short-proofs/deep-pin`.
- `derived.py` computes the figures for delay, memory, cuts, deadlines and verification from the other outputs.
- `security_curves.py` finds the numbers of classical and quantum queries at which the extraction bound of Theorem 2 reaches 1/2, and the totals of Section F.
- `mixed_bounds.py` does the same for attackers that mix the two kinds of query, under both bounds of Section E. It also sizes fifty years of honest work, and varies its count in the totals.

## The toy

`toy_seal.py` runs the whole protocol and its extractor over small fields. Its argument is the number of runs per case, 30 by default, which takes five minutes. `extracted` counts the accepted runs in which the extractor returned exactly the prover's vectors. The statements lie in four segments, and to *cut* one is to replace its list by a digest and a subtotal, which anyone can do.

| Cases | What they try | Expected verdict |
| --- | --- | --- |
| `honest`, `cut` | An honest seal, and one cut after it was made | Accepted |
| `oddDummy`, `junk` | Nonzero bits in an unused place, and a committed codeword with 21% of its positions overwritten | Accepted |
| `falseXcutSelf` | A false statement in a segment that is cut | Accepted |
| `falseX`, `falseXcutOther`, `gate`, `mono`, `claim`, `class` | A false kept statement, gate, product, matrix claim or class | Rejected |
| `pinsLeftOut` | An honest seal that leaves out its answers to the pins | Rejected |
| `cutValueAfterChallenge` | A false kept statement, in a weakened protocol that lets the prover choose a cut segment's subtotal after the challenge | Accepted, as Proposition 1(b) predicts |
| `classTestSkipped` | A statement of the wrong class, with the class check removed | Accepted, which shows why the check is needed |

The toy sends whole oracles in place of Merkle trees. Its cheaters are not adaptive, and it exercises no list decoding or error decoding.
