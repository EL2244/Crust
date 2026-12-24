# Code for subset-closed stamps and the fee ladder

These programs go with [the page on subset-closed stamps and the fee ladder](../../../notes/recursion/subset-closed-stamps.md). The scripts need Python 3, and the tests need pytest. Each `.out` file is the output of the program of that name.

## Trees and chains

- `cut_counts.py` computes the expected cuts and bytes of a projected stamp and the node hashes of a compaction, the cost of a normalization (Section D), and the losses and query counts for extraction (Section G).
- `tree_ladder.py` traces leaves back through random honest derivations of joins, tolls and trims (Lemmas 2 and 3). It checks Lemma 4 exhaustively on perfect trees of up to 16 leaves, simulates the cuts in a tree of 1,024, and tests Lemma 5(a) with 1-byte digests, so that collisions do occur.

## Real proofs

The crate `prover` runs the stamps of [our BLAKE3 proof system](../../shared/blake3-proof), at round error $2^{-132}$. It merges 16 wallet proofs of a sample circuit, then eight copies of that merge and eight copies of the next, for 1,024 leaves with a toll at the top. From this stamp it drops about half of the leaves, and separately it shrinks the stamp. After the first shrinking step it also drops 32 leaves and trims those cuts with one more proof. The times in `prover.out` are from one core of a Xeon Platinum 8375C. Sizes vary by a kilobyte between runs, and proving times by tens of percent, with the luck of grinding. It needs AVX-512:

    cd prover
    RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 cargo run --release

The crate encodes a full subtree of leaves in 1.5 bytes, so its openings can be shorter than the simple encoding of Section D. Each of its trims removes one node.

## A model ledger

The folder `model` runs stamps and ladders inside a toy ledger. Its hashes are real BLAKE2. Its proofs, signatures, issuance, and checks of inclusion and exclusion are ideal, and it models no privacy game.

- `model.py` is the ledger, with its wallets and signing devices. `bus.py` has four ways for the parts of a transaction to show that their hidden amounts balance, by [a masked sum at a random point](../../../notes/commitments/masked-sum-balance.md).
- `attacks.py` holds scripted attacks on this ledger. Each is run twice, with the check that should stop it on and then off. Where an attack names several checks, the others are off in both runs. The last line of the output lists the named checks (those that a test can switch off) for which we wrote no attack.
- `test_all.py` holds the tests, and `fuzz.py` lets a malicious computer drive the devices at random. `run.sh N` runs the tests and N such schedules (240 by default) under each of the three rule sets below.
- `tolls.py` reuses and splits tolls under rule (F2), and then with the height or the sum deleted from that rule.
- `base_reuse.py` uses one seed at two fee bases, as in Section G.

By default the model names notes by position, records a toll once per occurrence, and leaves the fee base out of the start of the chain. Two switches, tested separately, bring in the page's rules. `RECORD=1` applies (F2), names notes by their records and rejects repeated records. `BASE=1` hashes the base into the start of the chain.

Under every rule set, a trim removes one node at a time. The model also records coinbase notes and notes paid from the transparent pool (`mints` in the code) in public mode, which (F2) reserves for tolls.

The head of `model.py` defines the toy ledger's other features, such as multi-part transactions and covenants. Many of the scripted attacks test the checks on these features.
