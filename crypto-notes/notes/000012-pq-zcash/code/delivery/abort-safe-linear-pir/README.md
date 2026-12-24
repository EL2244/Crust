# Code for "Mask, then shift"

This folder holds the prototype, byte models and small experiments behind [the page on abort-safe linear PIR](../../../notes/delivery/abort-safe-linear-pir.md).

The prototype measures sizes, times and verdicts. Client and server share one process, so messages are counted and not sent. Tables hold uniform symbols modulo 61,441, seeds are fixed test constants, the trees call BLAKE3's compression function with our own flags, and the code is not constant-time. A lying server that needs a linear form of the mask is handed it.

## The prototype: `box/`

Build with `sh build.sh`. It needs clang and a processor with AVX-512 IFMA and VNNI. Each program describes its arguments in its first lines.

| Program | What it runs |
| --- | --- |
| `code_rows` | Row reads checked by Lemma 3, and unchecked reads. It also offers a longer code over the quadratic extension, which the lemma does not cover |
| `code_rows_lies` | Lying servers and malformed roots against that check |
| `two_level` | Row reads checked by Lemma 3' |
| `self_checking_rows` | Lemma 4, with the server's own test of R' |
| `power_sums` | Family (b) under Lemma 4, with a witness |
| `keywords` | Keyword tables with the chained cells of Lemma 5. It stops if two keywords share a cubic. A list entry holds a salted 64-bit hash of the keyword and a position |
| `rules` | What leaks when one rule of the protocol is dropped |
| `mask_law` | Chi-square tests that the mask is uniform and independent of the low part |
| `noise` | Decryption noise, and a bound on failure per digit |

The headers hold the modulus and error distribution (`arith.h`, on `shared/box-arithmetic`), the tables (`table.h`), the box (`box.h`) and the compression function (`blake3.h`).

These commands give the stored outputs:

    bash bytes.sh | sed -f untimed.sed    # bytes.out: session sizes and storage
    bash lies.sh | sed -f untimed.sed     # lies.out: lying servers
    bash noise.sh                         # noise.out
    bin/mask_law                          # mask_law.out
    bash times.sh                         # times.out: one row of 1,024 MiB, on one core

The largest tables of `bytes.sh` take 24 GB of memory. `T` controls how many workers run, and setting `NCK=1` picks the box without circular keys. In `bytes.out`, `k` is the number of secrets in a session with circular keys, and the other box has seven. The filter deletes the running times. For `code_rows`, `times.out` lists the server's time in seconds for its three replies after `S`, and the client's time in milliseconds after `C A`; each is the minimum over four sessions. The other two programs report means over three sessions. The core-seconds after `encode` and `hash`, or after `commit`, are spent on a root, and those after `prep` on the packing data, which `code_rows` reports per block.

In `lies.out`, "asked" and "not" say whether the client wanted the item that the server targets, so a gap beyond sampling noise is a leak. Lines marked "control", "C" or "MUTANT" drop a rule or use few samples on purpose. The "mixed root" lines commit to a second keyword table at one sixth of the points. A sample then passes about five times in six for the first table and one in six for the second, which illustrates why Lemma 5 asks for a true root.

## Models: `models/`

Run each as `python3 NAME.py`. Loads are assumed, and `levelled` means no circular keys.

| Script | What it computes |
| --- | --- |
| `error_terms` | The terms of Theorem 1, and the block size of the lattice instance |
| `sessions` | Figures derived from `box/bytes.out`: row lengths, digits, error terms, the bytes for challenges sent in full, the saving from the late share, and the comparison with verifiable ReinsPIRe |
| `side_terms` | Terms for redrawing, seeds, samplers and hashes, the sessions and the work at which the bound of Theorem 1 ends, keyword rates with the cost of listing whole keywords, and decryption failures per session |
| `row_shapes`, `keyword_shapes` | The table shapes that send the fewest bytes |
| `keyword_bytes` | Keyword sessions by load, the cost of deliberate overflow, and the error terms of Lemma 5 |
| `degree_one_points` | Unchecked keyword reads with points of the base field in place of cubics |
| `record_bytes` | A wallet's daily record reads with a witness, which [the exact linear test](../exact-linear-test/) uses. The measured sessions in `box/bytes.out` are about 2% larger |

## Small experiments: `experiments/`

These are in C, or in Python with numpy. Every "best" advantage is the best that a local search found.

| Command | What it does |
| --- | --- |
| `sh malleable_box.sh` | Searches for the best liar on an ideal malleable box with small p. Mode 0 is the protocol, and modes 1 to 3 each drop a rule |
| `clear_masks_exact.py a`, then `b` | Computes the bias of families (a) and (c) exactly, then searches for a late guess |
| `power_sums_bias.py` | Does the same for family (b) |
| `false_sums.c` | Measures how often false sums pass beside true answers, by the number of spare coefficients |
| `keyword_lies.py 1`, then `2` | Runs honest sessions, lies and dropped rules for keywords on unpacked LWE, with J = 1 and 2 |
| `power_sums_lies.py` | Does the same for family (b) |

The keyword model (`keyword_session.py`, `keyword_tables.py`) has two spare coefficients and hashes a keyword directly to its bin. Its "stash" is the public list of exceptions. The two runs share their tables and seeds, and these lies already fail at J = 1, so their outputs nearly coincide.
