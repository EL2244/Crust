# Code for unlinkable re-proofs

These programs go with the main text of [Unlinkable re-proofs for any hash](../../../notes/zero-knowledge/unlinkable-reproofs.md). In the code, a "keyed leaf" is a coset leaf, "coins" are the prover's randomness and a circuit's "rows" are its constraints. Each `NAME.out` is the output of the program of that name.

## Scripts

The Python scripts need numpy, and run without arguments.

- `figures.py` computes the advantage bounds, salt lengths, amounts of randomness and verifier costs, the price of a flawed source and the cost of searching for a seed, for the main text and Appendices C, F and G. It also estimates the size of the Ligero variant of Section 6 at 128 bits, for a hash call assumed to take 300 products.
- `keyed_leaf.py` checks Lemma 2 and Theorem 3 by exact enumeration over toy fields.
- `lower_bound.py` computes the exact advantage of the test in Theorem 5(a), and compares it with the lower and upper bounds. The test tries every salt, so it needs an unbounded adversary.
- `tree_generator.py` computes the exact divergence of the tree generator on toy trees, where the bound of Theorem 6 is loose.
- `ligero_instance.py` checks that the Ligero variant hides perfectly at every challenge over a field of five elements, for three of the nine witnesses. Its second line is a control that opens more points than the masks cover, so the views are expected to differ. The script also checks Lemma 13 on random spaces, padded challenges and hedged draws.
- `toy_recursion.py [cube|const|last|zero]` builds a toy circuit that holds two of its own verifiers, checks condition (S) on it, and re-proves and merges under four toy hashes. It tests structure rather than security. The last three hashes are not binding at all, so some damaged children are expected to pass under them. What must hold under every hash is that an admitted child satisfies the circuit.

`generator.c` times the tree generator alone at full size, with arity 2 or 8. Its header has the command that compiles it, and its times are in `prototype/bench.out`.

## The prototype

`prototype/` is the padded-challenge variant of Section 7. It is a recursive prover over $\mathrm{GF}(2^{64})$ and BLAKE3, with coset leaves, admission by the circuit's own constraints, the tree generator and hedged attempts. It shares its prover and recursive step with [the padded-message variant](../statistical-unlinkability/), and takes its field and hash from `../../shared/blake3-proof`. The application is a toy: a hash call, a hidden path and a hashed merge. The hedging key and the code identifier are test constants.

- The binary `run` times and tests it. With `DET=1`, it prints only a digest of two objects made on a constant tape.
- `sh checks.sh` runs both, and keeps the lines that do not vary between runs.
- `sh bench.sh` prints the times and sizes of Section 7 on one thread, and names the processor.
- The binary `bits` prints the round-by-round soundness of a shape, for ideal challenges. Its argument is what follows the last colon in the one below.

`structure-check/` tests condition (S). It builds the same circuit with each wire tagged by what it reads, and prints counts, flows and degrees (`check.out`).

Both crates need a processor with AVX-512, carry-less multiplication and a hardware random source. Run either one in its folder, with `--bin run` after `--release` for the prototype:

    RUSTFLAGS="-C target-cpu=native" cargo run --release -- 1:2:1:0:20:12,51,1,1,9,0,480,6,12,56,19,5,12,28,18

The argument describes the circuit with two slots for children.
