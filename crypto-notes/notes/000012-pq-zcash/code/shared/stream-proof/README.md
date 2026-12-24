# A toy library for streaming proofs

This library proves a run of a deterministic computation, by the protocols in [incremental proofs from a random oracle](../../../notes/recursion/random-oracle-incremental-proofs.md) and [small-space provers](../../../notes/short-proofs/small-space-provers.md). It works over $\mathrm{GF}(2^{16})$, with shrunken parameters and SHA-256 as the oracle.

The Python modules load their arithmetic kernels from this folder, so build those first.

    gcc -O2 -shared -fPIC kernels.c -o kernels.so

- `batch.py` has the batch protocol's verifier, and a prover that holds all the tables.
- `circuits.py` expresses the prover's messages as queries to a stream, and assembles nested proofs.
- `round_verifier.py` has the fragments of the batch protocol (the sumchecks, Base and the folding rounds) for steps with general gates, and `round_prover.py` a prover for them that holds all the tables. The tuned protocol for small-space provers is built from these.
- `round_queries.py` expresses that prover's messages as queries to a stored run.

The tests, with honest and cheating provers, are in the folders for [incremental proofs](../../recursion/random-oracle-incremental-proofs/) and [small-space provers](../../short-proofs/small-space-provers/). The table `RIG` in `batch.py` programs the oracle, so that a test can force a bad challenge.
