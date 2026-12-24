# Figures for the tower theorem

These programs go with [the tower theorem](../../../notes/recursion/tower-theorem.md). The scripts need only Python 3, and each `.out` file is the output of the program of that name.

`bounds.py` evaluates the bounds. It prints the number of queries at which those on supply integrity and theft reach 1/2 (Sections 0, 5 and 8), and at which the bound of Assumption PP, on two notes that share a key in a tree of old nullifiers, reaches 1 (Section 2). Every hash is given the strength of a random function, and the heuristic steps are taken to lose nothing. The terms for the signature come from Section F of [the ladder hypertree](../../../notes/signing/ladder-hypertree-signatures.md). For quantum attackers, the script shows how much of the budget is left after paying to extract every part, and how far it goes when it also pays for honest mining, proving and scanning. It checks how many calls of the signing devices leave the figures as they are (Sections 5 and 8). It also gives the round error of the sumcheck that combines a merge's deferred claims (Lemma F0), and the room in the ledger's trees (Lemma L).

`costs.py` is the cost model of Section 2. It counts the bit operations of a simulated query and of one extraction, the hash calls of one attempt at a wallet proof (Section 7), and the calls per child in the second layout of that sumcheck's transcript (layout C of Section 1).

`decode.py` runs the extractor's interpolation on small codes over $\mathrm{GF}(2^{64})$, and checks that it takes the number of multiplications that `costs.py` charges.

`registry` builds the table of circuits of [the design's prototype](../../systems/registry-specification), and lists each circuit's proof parameters, its verifier's hash calls and multiplications, and the nonzero entries of its matrices. `costs.py` reads these from `registry.out`. It needs AVX-512:

    cd registry
    RUSTFLAGS="-C target-cpu=native" cargo run --release
