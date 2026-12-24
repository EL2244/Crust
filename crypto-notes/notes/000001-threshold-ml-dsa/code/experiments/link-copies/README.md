# link-copies

The experiment tallies what a copied dealer reveals in [the link of the engine on seeds](../../../specs/seed-engine.md#4-the-link), and works with the crates [nunatak-cores](../../nunatak-cores) and [serac](../../serac) as they are built. Its results go into [the tables on copied state](../../../security/randomness-seeds.md).

## Attack

The attack starts from a recorded honest batch. To copy a dealer, a new process is started on the old store and bytes. The coordinator replays the batch to the copy as far as one of the link's coins and answers it with a false reply. Subtracting the recorded lists from the new lists cancels their masks. Solving three linear systems recovers the dealer's numbers:

1. *Notes.* From a false first coin come nine equations modulo $`q`$ on the numbers.
2. *The last pair.* A false second coin results in 256 equations on the bits at even positions of the tree, plus 256 on the bits at odd positions.
3. *Two pairs.* The previous level ends with a pair that is linear in the bits and in the products of adjacent bits. Between them, the two pairs furnish 1,024 equations in one and a half times as many unknowns.

For each system the experiment runs the fewest resumptions that give as many equations as unknowns, and the report says how many of the numbers come out right in its solution. Then the signers, good ones among them, each open each attempt once, under one approval. A key is computed from these sums, the numbers, the corrupt signers' seeds and $`\mathbf{t}`$, and it passes only if it signs a new message that the stock verifiers accept.

Some settings carry blocks over from an earlier batch, so fewer of the dealer's numbers are new. The copy then holds the carried blocks. In this experiment it gets them through a replay of the earlier batch.

## Controls

No key comes out of a run without a resumption, nor of one in which a [good](../../../security/randomness-seeds.md#model-and-terms) dealer (honest and never copied) precedes the copy. In the sealed form, the presence of a good [guard](../../../specs/seed-engine.md#12-the-sealed-form) means that not one equation holds, while with no good guard every equation does.

## Running

From `code`, on four cores and 2 GB of memory, the first report completes in about fifteen minutes and the second in about five:

```
cargo run --release -p link-copies --example report -- nunatak
cargo run --release -p link-copies --example report -- serac
```

[runs/nunatak.txt](runs/nunatak.txt) and [runs/serac.txt](runs/serac.txt) hold the outputs, and the tests rerun a portion of each.

## Limitations

Set-ups and keys are dealt; every setting uses a single key. Nunatak runs one batch, or two if blocks come from an earlier batch; Serac runs one batch each of kits, nonces and attempts. The counts are sufficient for recovering the key, but they are not lower bounds. In the exact form of Nunatak on cores a signer holds further numbers, [its masks](../../../specs/nunatak-cores.md#3-a-batch), so the experiment copies a helper there.
