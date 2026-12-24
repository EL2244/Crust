# The sieve cascade: a demo and size calculations

These programs go with [the sieve cascade](../../../notes/recursion/sieve-cascade-extraction.md).

## The demo

`cascade.c` implements the sieve's prover, verifier and extractor, along with malicious provers that log junk or use too few columns.

    gcc -O3 -march=native cascade.c -o cascade -lm
    ./cascade m 16 20 20    # a whole cascade on a 4 MiB word; the arguments are log2 k, log2 n and w
    ./cascade t             # toy provers, compared with the predicted rates

The output of both is in `cascade.out`. The first keeps the full query log, a few GB, in memory. For a small run of the same experiments, use `./cascade m 6 12 15`. Query counts and times are printed to stderr. For the first command, run on one core of a Xeon Platinum 8375C, they are saved in `cascade_times.out`.

Each line of the first run says whether the verifier accepted, whether the claims are true, and whether extraction succeeded.

| Line | The prover | Extraction |
|-|-|-|
| `mode 0` | Is honest | Succeeds |
| `mode 3` | Logs junk before and after the fold is drawn | Succeeds |
| `mode 2 ordered 0` | Logs junk after the fold is drawn, and the extractor reads it | Fails, as in Proposition 1(b) |
| `mode 4` | Makes a certificate from columns that are not its word's | Fails. The certificate is valid, but its claims are false |
| `mode 24` | Logs a second encoding of every column | Succeeds with the rule of one encoding, and fails without it, as in Proposition 1(c) |

The demo is a variant of the sieve on the page. It works over a quadratic extension of a 64-bit prime field, and has 256-bit tags, no level or identifier in its query types, a published tail, and a decoder that uses at most $k+128$ positions.

## The calculations

Each script runs as `python3 NAME.py`, and its output is in `NAME.out`.

- `first_layer.py` searches for the shape of the first layer, checks its round errors in exact rationals, and counts its bytes, its body and the hash calls of its check. It takes a few minutes. The size of the circuit and the time per wallet proof are those of [the seal's programs](../flat-block-seal).
- `sieve.py` computes the errors, bytes, encoded volume, queries and extraction time of each sieve, and the share of its queries that read a column at random. The shapes of the levels are inputs.
- `tower.py` searches a grid for the shortest upper layers, at about a minute per plan. The witness of layer 2 and the charges for tails are inputs, taken from the two outputs above.
- `tower_errors.py` computes the first-round and last-round errors, encoded volume and extraction time of the plans in `tower.out` that have 512-bit digests.
- `bits.py` reads these outputs, adds up the block proof, evaluates the security bound and estimates the times.

The price that `first_layer.py` puts on Keccak permutations comes from `keccak_rate.c`, which times them in batches of eight. Compile it with `gcc -O3 -march=native` on a processor that has AVX-512. The run in `keccak_rate.out` was on the same processor as above.
