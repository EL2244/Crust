# Merging at any depth with encrypted witnesses and keels

These programs size [the construction](../../../notes/recursion/keeled-escrow-nodes.md), time the steps that it adds to a wallet proof and a block proof, and try two of its pieces over small fields. Run each Python script in this folder with `python3`. Its output is stored under the same name, with the ending `.out`.

## Sizes and bounds

- `parameters.py` searches for wallet-proof parameters at which the bound $B(p)$ of Theorem 1 gives 100 or 120 bits, and writes the five sets of Section H to `sets.json`. It then sizes keels and bodies, counts rounds, and prints the bytes and time per transaction.
- `covers.py` evaluates $B(p)$ term by term for the five sets, and at lower query counts. It also prints keel errors, list sizes, and the sizes and times of covers of one to eight leaf nodes.
- `figures.py` adds up the times of the wallet, of admission and of validators, and prints the other figures of Sections F to H.

The bits are for the proof layer and classical attackers, with the extractor's time estimated at $2^{93}$. The aggregator's times use [the base page's cost model](../registered-escrow-leaves/costs.py).

## Timings

`rates.c` times 2.9 million tags and their tree, a try of each kind of grind, the encoding and hashing of tree 2, one of its subtrees, the encoding and hashing of a keel of $2^{25}$ columns, a single hash call and a product in $GF(2^{256})$. It checks its encodings against direct evaluation. As a stand-in for the oracle it runs the twelve-round Keccak permutation twice, which has the cost of one SHAKE256 call. The encodings use the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458). It needs AVX-512, GFNI, VPCLMULQDQ and about 5 GB of memory.

`rates.py` builds and runs it, runs the wallet proof of [`shared/escrow-ledger-seal`](../../shared/escrow-ledger-seal), which is the prototype of Section I, and prints the medians, which the other scripts read from `rates.out`. Build that crate first.

## Toy models

- `toy_keel.py` runs a keel and Vis, the extractor's step that reads it from the query log (Section E), with the rest of the node treated as an ideal proof. It prints how often the verifier accepts while the extractor reads the wrong data. Three rules are switched off in turn: the early evaluation that picks one member of the decoded list (the pin), fixing the data before the challenge, and fixing the roots of the keel's trees (the cap) before the challenge.
- `toy_key_lanes.py` is a wallet proof with the rows that prove the shares, a lane that expands the key, and a lane for the simulation trapdoor. It accepts honest and simulated proofs and refuses one that omits the shares. It also shows why the disclosed array `v` must be zero in those two lanes: in the runs marked "unpinned", it is not, and forgeries are accepted.
