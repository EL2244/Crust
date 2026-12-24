# aggregate-digest

This crate is an implementation of the extractable digest of ML-DSA-65 signatures that the [specification](../../../specs/extractable-digest.md) defines. The [page](../../../ideas/aggregate/extractable-digest.md) describes how the construction works. As a linear hash, the digest combines as many as 4,096 signatures into one short string by summing them. Inside a security proof the public matrices can be set up with a trapdoor that extracts from the digest the signature of one chosen key, and Module-LWE hides which key was chosen. The crate covers the honest digest as well as the trapdoor that the proof uses.

## Usage

These commands run the example and the tests:

    cargo run --release -p aggregate-digest --example demo
    cargo test -p aggregate-digest

## Correspondence with the specification

The table pairs the steps of the specification with the functions that implement them.

| Specification | Function |
|-|-|
| Address, MatrixOf | `address`, `stream`, `matrix_of` |
| Pack, Unpack | `pack`, `unpack` |
| Digest | `Sum::add`, `Sum::round` |
| The relation | `is_opening` (`in_range`, `Sum::opens`) |
| Plant, Encrypt, Fits | `plant`, `Trapdoor::encrypt`, `Trapdoor::fits` |
| The test of a trapdoor, Decode | `Trapdoor::extract` (`Trapdoor::decode`) |

## Assumptions

Decoding needs no assumption and is correct on any opening of the digest. Hiding needs decisional Module-LWE of rank 16 over $`\mathbb{Z}_P[X]/(X^{256}+1)`$ and a random-oracle model of SHA-512. On its own a digest authenticates nothing. A proof has to show that valid signatures open it.

It is up to the caller to:

- keep a digest to 4,096 keys or fewer, with pairwise distinct addresses;
- refuse keys whose address maps to no matrix and keys that `mldsa` does not expand;
- hand `encrypt` uniform coins that are fresh for each address.

## Verification

Translated to Lean, the Rust code refines the [model](../../../lean/Digest/Statement.lean). [lean/ties/Refine/Digest](../../../lean/ties/Refine/Digest/Statement.lean) holds the theorems, each of which also states that its call returns without panicking.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| public constants | `refines` (Constants) | $`P`$, $`\Lambda`$, $`\rho`$, the limit, lengths, bounds |
| `KeyMatrix`, `matrix_of`, `plant` | `refines` (Matrices), `entry` | matrix sums and entries, MatrixOf, Plant |
| `Sum`, `Digest` | `refines` (Digests) | exact sums, rounding, bytes |
| `Trapdoor` | `refines` (Trapdoors, Extraction) | how K is drawn, Encrypt, Fits, Decode |
| `stream` | `refines` (Streams) | the framing, with any function in place of SHA-512 |
| `stream` | [`raw`](../../../lean/ties/Refine/Digest/MainRaw.lean) | with one uniform function in place of SHA-512, the streams at all addresses form the uniform table that the games draw |
| `address`, `in_range`, `pack`, `unpack` | `refines` (Signatures, RoundTrip) | Address, Pack, Unpack, on FIPS 204's SHAKE, with SampleInBall stopped at [256 bytes](../../../lean/BOUNDS.md#s4) and each entry of ExpandA at 336 candidates |
| `is_opening`, `Trapdoor::extract` | `refines` (Checked) | the relation, and decoding of each opening |
| the calls above, in the reductions | `games` | the [bounds on aggregates](../../../lean/Aggregate/Statement/Module.lean) |

Outside the proofs lie the compiler, the translators and their models of the standard library, SHA-512 in `ext.rs`, stack and heap sizes, and timing. `mutants.tsv` records the one-line changes with which `tools/mutants.py` tests the proofs. A change marked kill causes a proof to fail, and a harmless change leaves the proofs intact.

## Limitations

- `is_opening` leaves unchecked the number of keys and whether their addresses are distinct. A caller must not compare digests byte for byte, as one opening opens many strings.
- Unlike its counterpart in the model, which checks neither, `unpack` rejects digits outside the range and keys not 1,952 bytes long, as the theorem Signatures shows.
- The calls do not run in constant time and do not wipe memory: honest inputs are public, and no party holds a trapdoor.
- Only the module form is implemented. The arithmetic is portable and single-threaded.
