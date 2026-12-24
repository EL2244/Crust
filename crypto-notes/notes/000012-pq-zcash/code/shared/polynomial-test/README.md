# Cost model for Ligero with polynomial challenges

The scripts for [Ligero with polynomial challenges](../../../notes/short-proofs/ligero-polynomial-challenges.md) (the *polynomial test*) and for [the deep pin](../../../notes/short-proofs/deep-pin.md) share these models.

- `cost_model.py` computes a proof's size, round errors and proving cost. Run directly, it searches a grid of parameters for the shortest proof. For example, `python3 cost_model.py 32 32 256 384 22` asks for a prover's budget of $2^{32}$ hash calls (half of it for grinding), round errors of $2^{-256}$, 384-bit digests and $2^{22}$ witness bits.
- `fold_model.py` estimates, for comparison, the size of a proof that folds interleaved codewords over several rounds at the Johnson radius. It models sizes without specifying a protocol.

Both models count work in hash calls, and price a butterfly of the encoder's FFT at 1/32 of a call. In [the deep pin's prover](../../short-proofs/deep-pin/prover/time.out) a butterfly takes 0.11 to 0.24 ns and a vectorized BLAKE3 call 9 ns, so the price is on the safe side.
