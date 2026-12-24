# Code for row carry

A prototype, a toy model and two cost scripts for [row carry](../../../notes/sets/row-carry-set-polynomials.md).

## Scripts

Each runs as `python3 NAME.py`, and `NAME.out` is its output.

- `protocol_model.py` runs the protocol of Section B over a 16-bit field with ideal oracles. It shows completeness, the forgeries that appear when a rule is removed, and how often cheats pass.
- `closed_step.py` estimates the size of a recursive step on closed proofs, and of steps on open proofs that carry sets.
- `prices.py` computes the error terms, the price of each operation in a circuit, the size of the recursive step and the probability that a bucket overflows. Prices count hash calls and field multiplications only, and are those of a circuit on paper.

## The prototype

`prover/` is a Rust crate with the prover, the verifier, the check for taking over an open proof, tail steps and export. It uses BLAKE3 and a 256-bit binary field, with a 16-bit field for measuring error rates. It needs an x86-64 processor with AVX-512 and carry-less multiplication.

It is built to count and time the set operations, and differs from Section B in the ways that H.6 lists. There is no circuit: the trace is a synthetic matrix with three linear claims, and a loop stands in for recursion. Query points are stratified, and steps take no digests. Transcripts are seeded with a hash of Rust's `Debug` text for the parameters, so proofs are specific to this crate.

`link.rs` shares its field and hash code. It ties a committed row to a tree of its own, and is also a prototype of a variant of [stored polynomials](../../../notes/short-proofs/stored-polynomial-oracle.md), with store, load, exact load and canonical load, for a proof that has one row. Its trees are binary or ternary, and Theorem 1 of that page does not cover the ternary ones.

In `prover/`, `sh run.sh` writes three files.

- `tests.out` has the test results. Many tests remove one rule from our protocol to show that it is needed. The "link rate" lines compare each measured rate with the bound for the full protocol. Every line that exceeds the bound is such a weakened variant, including "fixed point of the leaf", which checks the same symbol of every leaf, and "unequal strata", which queries one stratum more often than the other.
- `counts.out` has the verifier's hash calls and multiplications, and the sizes in bytes, at rates 1/64, 1/32 and 1/16.
- `links.out` has the costs of each shape of link. The two "bits" are the query and pin error terms, with 999 where there is no pin term. A cost such as `443+1203m = 467/491` is 443 hash calls and 1,203 multiplications, with a multiplication priced at 0.02 and at 0.04 of a call. Its "KB" is 1,024 bytes.

`sh times.sh` reports times in milliseconds on one core with a warm heap, and `times.out` records one run. On each line, `after-trace` is how long the prover spends after the trace is committed, and `takeover` is the time to check an open proof that came from a stranger.
