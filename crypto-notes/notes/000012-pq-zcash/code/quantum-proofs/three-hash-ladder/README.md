# The three-hash ladder

These programs go with [the three-hash ladder](../../../notes/quantum-proofs/three-hash-ladder.md). One script evaluates its bounds, and a Rust crate makes and verifies its wallet proofs.

## Bounds

`bits.py` evaluates extraction and supply integrity (Theorems 1 and 2), zero knowledge (Theorem 3), spend authority (Theorem 4) and the sum after Corollary 5. It also evaluates Lemma H in place of Theorem 1, and the cost of simulating the oracle with and without quantum RAM. Every figure in `bits.out` is a base-2 logarithm.

`rounds.py` gives the round errors of the formats in `shapes.txt`, by the base's formula and by published bounds for the same last level. It calls the scripts of [the sealed-cell design](../../systems/sealed-cell-design/round_errors.py) and of [the polynomial-multiplier test](../../short-proofs/reed-solomon-polynomial-multipliers/published_bounds.py). Both scripts here need only Python 3.

## Proofs

The crate runs the relations of [`sealed-cells`](../../shared/sealed-cells/) on the proof system of [`cell-prototype`](../../shared/cell-prototype/), with another block, another hash or another oracle.

| File in `src/` | What it holds |
|-|-|
| `block.rs` | The Keccak block: its layout, its matrices, and fast products with them |
| `hash.rs` | $H_g$, the nullifier's mask, the digest $d$ and the 4-ary note tree, natively and as wiring between blocks |
| `format.rs` | Formats, their keys, and the tests for rules L3 and L4 |
| `value.rs`, `authority.rs` | PK, and AK in classes F and S |
| `mirror.rs` | The value proof of B3, and the base's P |
| `block_proof.rs` | [The one-layer seal](../../shared/sealed-cells/seal/) over these proofs, with $d$ and $b$ as the statements of its slots |
| `bench.rs`, `bin/` | The proofs of the page's tables with sample witnesses, and the programs `sizes`, `times`, `seals` and `search` that run them |

The 7-byte tag of $H_g$ is one byte for the network, four for the name $g$ and two for the length in bytes. The fourth byte of the name holds $j$ in $f_j$, and the bits for first and last cell in $d$. Rule L1 holds by construction, since the gadgets for BLAKE3 refuse a table of Keccak blocks. Rule L5 is a switch of the prover's transcript, and all formats on Keccak blocks have it on.

B3 uses the prover's [sponge mode](../../shared/cell-prototype/prover/src/sponge.rs). Each input ends in a tag that names the network, the format and its place in the proof, and the trees are 4-ary.

The code needs what `cell-prototype` needs, including AVX-512 with VPCLMULQDQ and GFNI.

    sh run.sh          # rewrites bits.out, rounds.out, sizes.out and tests.out
    sh run.sh times    # and proof_times.out and seal_times.out, in about 10 GB of memory

`sizes.out` counts the verifier's calls as BLAKE3 compressions, or Keccak permutations for B3. The program `search` lists shapes that trade bytes for proving time, and those of `shapes.txt` are from its lists. A comment at its top gives the arguments. `seal_times.out` is for blocks of 512 payments.

## Tests

- The block and the sponge agree with the `tiny-keccak` crate. Every bit of a block is constrained, and the first state and control word determine the rest.
- Faults planted in each kind of wire (links, control words, tag, padding, capacity, selection in a tree) and inside a block are refused. For each kind of wire, the circuit without that check accepts a forgery: another digest, a second nullifier or a note outside the tree.
- False cells, quorums, keys and signatures are refused, and so is a proof of PK with any one word changed.
- A block proof over PK and AK is refused for another list, a zero digest, a false hint or an altered wallet proof.
- Set-up refuses formats that break rule L3 or L4.
- For two witnesses of one $d$, we solve for masks that give the same view.

## Where it stops

The formula for round errors leaves out the rounds of AK's lanes. Sample keys, witnesses and prover seeds come from fixed seeds. Provers expand their randomness with BLAKE3, in B3 too. Only the native verifier runs the sponge mode.
