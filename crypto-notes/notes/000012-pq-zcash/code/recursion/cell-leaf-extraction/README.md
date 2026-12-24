# Bounds and runs for the cell's proof

These programs go with [the page on simulation extraction for the cell's proof](../../../notes/recursion/cell-leaf-extraction.md).

`bounds.py` computes the figures in Sections 1 to 3. It takes the constants of Section 1, including the round error, from [the prototype's counts](../../shared/cell-prototype/counts-keyed.out). The formulas are those of Theorem T1 of [extraction beside honest proofs](../../../notes/quantum-proofs/closing-atomic-runs.md), with the changes of Theorem T1′, and of Lemma (seeded coins) in [the privacy theorem](../../../notes/zero-knowledge/cell-privacy-theorem.md). For Theorem V1 it takes the bound on theft from [the transfer bounds' script](../../systems/cell-transfer-bounds/), and for Theorem V2 the forgery bound from [the signature's script](../../signing/preimage-proof-signature/), at the tighter set. The tables take a fresh seed for every run of the prover. A separate line gives the term that the lemma adds for a prover that keeps its seed after an abort. Run `python3 bounds.py`. The output is in `bounds.out`.

`runs/` has two programs on [the cell prototype](../../shared/cell-prototype/), in its standard mode. The results carry over to the keyed-data mode: the first program uses only the cells' relation and links, and the second the zone of 256 coefficients, the 40 opened columns and the 99 pads, which the two modes share.

- `reprove` proves the last two cells of a three-cell payment again, from their witnesses alone, and mines the result (Section 3).
- `nonces` makes seven valid proofs from one choice of randomness, and tests a right and a wrong guess at the witness against the first $n$ of them (Section 4). It switches off grinding at level 0, so that every nonce is valid. The prover hashes its own source into its coins, so the count of distinct columns can fall a little short of $40n$ after any edit.

The outputs are in `runs/reprove.out` and `runs/nonces.out`. Each run takes a second or two.

```sh
cd runs
export RUSTFLAGS="-C target-cpu=native"
cargo run --release --bin reprove
cargo run --release --bin nonces
```
