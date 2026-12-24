# Stateless sums and balance among strangers

Prototypes of [the three constructions](../../../notes/commitments/stateless-sums-balance.md), and the scripts behind their parameters. Each `run.sh` rewrites the `.out` files beside it.

## Construction 1: the lattice edge

This is in [`edge/`](edge/README.md).

## Construction 2: one-message balance

This is in [`one-message-balance/`](one-message-balance/), and needs Python with numpy and scipy, PARI/GP and a C++ compiler. `sh run.sh` takes about a quarter of an hour on one core.

- `scheme.py` holds the two parameter sets, and derives the widths, radii and moduli of Sections D.2 and D.3. `inner.py` reads the inner edges from `edge/`.
- `sets.py` prints the norm $N_g$, bound (F), the moduli, the verifier's bounds, the counting bounds and the BKZ block sizes. `prime.gp` proves that both norms are prime.
- `search.py` searches the ranks, rows and dropped bits of the two commitments for the fewest bits read by the verifier.
- `bounds.py` evaluates Theorem 2 for each set and inner edge: the statistical terms, and the Module-LWE terms with their losses and running times, in two models of the advantage. It ends with the limits set by 256-bit keys and digests and by a chosen seed for the setup.
- `sizes.py` computes the sizes of Section D.5, those of the setup string, and the gates that open $C$ in the early proof. Its output ends with the bytes of the advert and the answer for 2 to 16 parties.
- `failures.py` computes the rates of wrapped coefficients, of failed closes and of giving up.
- `long_edge.py` runs the longer edge of Section D.1 over an ideal inner edge, with and without planted wraps.
- `balance.cpp` implements the advert, the answer, the close and the verifier. It runs honest closes and altered ones, and shows that a verifier without the layout rule lets the finisher create value. For each norm bound, each canonical encoding and each rule on rosters it also makes closes that fail only that test, and for each condition of the early proof an opening that breaks it. `sh run.sh time` writes `balance_times.out`.

In `balance.cpp` the edge and the early proof are ideal, messages are uncompressed, digests and keys have 256 bits, and the setup matrices and the parties' seeds come from fixed strings. The samplers, the rejection step and the test for the challenge set use double precision. Since the spectral test keeps a relative margin of 10^-12, above its rounding error, every challenge that it admits passes the exact test. The verifier compares integer sums with integer bounds, which it computes from exact fractions and `balance.out` lists. The code is not constant-time.

## Construction 3: two-flow balance

This is the Rust crate in this folder. It uses a VOLE-in-the-head proof and ML-KEM-1024, and needs AVX-512. `src/proof.rs` is the late proof of Section F.1, `src/adder.rs` the adder of Lemma F4, and `src/scheme.rs` the scheme of F.3. `sh run.sh` writes these files.

| File | What it holds |
|-|-|
| `kat.out` | The hash and the generators against other implementations, the crate `xoofff` among them, and a published vector, and the adder on all inputs of small widths and on samples of 64 bits |
| `attacks.out` | Altered closes, proofs of false statements, true proofs for contexts that Ver must refuse, refusals, and the two attacks of F.3: the filler under the lock, and two counters on one root |
| `sizes.out` | For each parameter set and number of parties, the witness bits, the bytes per party of the advert, the closing proof, the answer and the first flow, and the mean Keccak calls per party to answer and to verify, without those of the KEM |
| `counts.out` | The size formula of Section F.4 for five generators, checked against `sizes.out`, the sizes for wider keys and challenges, and those of committed pads under the same proof system (G.4) |
| `swoosh.out` | The numbers of parties up to which Constructions 1 and 2 upload less than Swoosh (G.4), from the saved sizes in the subfolders, and the block sizes of Swoosh's instance at its dimension and at twice that |
| `bounds.out` | Parts (b) and (c) of Theorem 4 in numbers (F.3), for the generator and the three sets of ML-KEM |

`sh run.sh times` prints the mean times per party on one core, and `close_times.out` holds the medians of three such runs. The cargo feature `count` adds the verifier's field multiplications to the sizes.

A set such as `S16-s` names the generator $G$ (S for SHAKE128, T for TurboSHAKE128, X for Xoofff), the degree of its constraints, and the seed trees (`s` for 11 trees of depth 11, `f` for 16 of depth 8). Keys have 128 bits, and the parties' seeds come from fixed strings. The early proof is ideal: `ver` leaves it out, and the runs check its relation in the clear. The code is not constant-time.

The prototype and Section F differ on these points.

- The commitment's matrix is a Hankel matrix $M=H(pp,\alpha)$. The union in Lemma F2(a) then runs over $kQ$ values of $\alpha$, and its bound becomes $kQ2^{-332}$.
- The code passes the corrections of F.1 through a linear map and rejects the challenge $\Delta=0$.
- The code first hashes the labels of $G$, the statement and the input of $ch_3$ to 256-bit digests.
- Each PRF is a keyed hash, and $H$ runs the Keccak permutation for as many rounds as $G$ uses, or for 12 rounds when $G$ is Xoofff.
- The nonce is a 64-bit index.
- A party reads only its own incoming posts and a table of $k^2$ digests of posts, which is made before the timed answer.

## Committed pads as a late proof

This is in [`committed-pads/`](committed-pads/README.md).
