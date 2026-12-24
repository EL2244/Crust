# Block sizes in the lattice-node prototype

This program measures the bytes that a payment puts on chain, and the time to prove a block, for [the page on the lattice-folding prototype](../../../notes/systems/lattice-folding-build.md).

`block_sizes.cpp` proves 1,638 distinct payments and merges them one at a time. After 1, 16, 75, 128, 500, 910 and 1,638 payments it makes a block proof and has the test ledger check the block.

`bash run.sh` compiles it against the sources in [`../lattice-node-design`](../lattice-node-design/), whose README lists the tools needed. It writes the byte counts to `block_sizes.out`, and the times of three runs on blocks of 75 and 128 to `block_sizes_times.out`. The environment variable `K` sets the number of wallet processes. A smaller run, with 16 payments, memos of 2,208 bytes and blocks of 1 and 16, is

    cd build; ulimit -s 65536; ./block_sizes 16 2208 1 16

In the outputs:

- The line "hand-off" gives the sizes of the proofs that wallets upload.
- Each `BLOCK` line gives the bytes per payment with and without the memo, the size of the block proof ("seal"), and the size of the merged proof if it were passed on for further merging ("hand-on").
- Each `TIME` line gives the block prover's time on one core: checking and merging the uploads, the release and the block proof.
- The last two lines of `block_sizes.out` append the largest block to the chain and then submit it again. The ledger refuses the replay with "tg1 in Fwd": a published value is already in its window of recent values.

The provers' randomness comes from the operating system. With `FIXED_SEED` set in the environment it comes from constants, and the proofs hide nothing. The memos are opaque bytes. Proof sizes move slightly between runs and compilations.
