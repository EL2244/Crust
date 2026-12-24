# The list proof

Circuits, prover and reader's check for the appendix of [the page](../../../../notes/wallets/seed-chain-payment-recovery.md), on [the recursive design's proof system](../../../shared/recursive-proof/) in its 81 kB variant. Blocks, lists and the product are those of [`reader/`](../reader/), whose C code is linked in. `sh run.sh` writes the three `.out` files. It needs Rust, clang and x86-64 with AVX2 and PCLMULQDQ, and is faster with AVX-512 and GFNI.

## How it works

A proof takes a *state* of 57 words to another. Between units the state holds only the chain word $\ell$. A *leaf* is 64 copies of one *section*, and a section works on a unit, which it may open first and close afterward. Closing hashes the tuple into $\ell$. Its parts are:

- **Tiles.** A tile is a subtree of a member with 16 *slots*. A slot opens a wtxid, its txid and the memo's first chunk, and multiplies in the excerpt if the bundle is exact with one group. Otherwise, or if the memo is deeper than four levels, it adds the txid to a chain of deferred bundles.
- **Pairs and wide steps** take bundles from that chain. A pair does two groups. A wide step does eight groups of a bundle of any size, and passes on its place and the count of fat groups.
- **The walk** opens $U$ from the top, with a hashed stack, down to the tiles' roots, the mints and the zeros.

Closing requires that all tiles and deferred bundles are used up and that the stack is empty. $\phi$ is a hash chain over the flags, together with the bits that say which slot or step holds which bundle. Counts are kept as powers of $x$ in $\mathrm{GF}(2^{64})$. Every memo is opened, not only those of bundles with $4c$ actions and an expiry. The stack puts a word's level in the counter of the last BLAKE3 call. The wide shapes have no adder, so tags are cut into bits, and free words, more than calls, set the size of a slot.

There are seven circuits. `common` and `wide` are leaves with different mixes of parts, and `merge` joins up to eight such proofs. `down` and `pool` step down to the mergeable shape, where `join` extends a chain, and `seal` makes the proof that is sent.

## Files

- `src/gadgets.rs`, `src/circuit.rs`: the section. `src/plan.rs` makes its witnesses from blocks, and `src/lists.rs` has the reader's tuple. `src/proofs.rs` has the registry, the layout of units in leaves, and the reader's check.
- `counts` prints calls, free words and rows of each part and circuit (`counts.out`).
- `units` proves generated units and checks them (`units.out`, with times on one core of the processor named there).
- `tests/faults.rs` (output in `faults.out`) proves bundles of every shape against the reader's product. It plants lies, each of which a single named check rejects and which passes when that check is removed. Every check but one has such a lie. The check `padding` has none, since a chunk with other padding would be a collision. It changes the prover's advice value by value, and it modifies lists, statements and proofs.

Blocks are generated from fixed seeds, and all hashes are those of the test network. The network's constants, the format number, $\beta$ and the memo's lengths are fixed in the circuits. The two branch numbers are part of the tuple, but the reader's lists carry one branch only.
