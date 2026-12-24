# The judge world, simulated

`python3 simulate.py` runs the *sibling* of Appendix A of [the one-proof design](../../../../notes/systems/one-proof-design.md) classically, from signatures up to a cover, in about two minutes. Its output is `simulate.out`. It needs numpy.

Keyed BLAKE2b stands for the ideal cipher $E$, whose calls go on the record, and for $O_1$ and $O_2$. The formats are small stand-ins with the design's wiring: a signature with no gates, a wallet proof with four signature checks, a batch of eight, a block proof with hidden cuts and a fingerprint, and a cover. Each is a Ligero proof over $\mathrm{GF}(2^{16})$ with four opened columns, so they give no security. A verifier is written once, as constraints that a parent proves and a validator evaluates, and it defers the values of its tables to the last validator. The code in the hash circuits is a linear map.

`world.py` has the field, the oracles and circuits, and `proof.py` the prover, the verifier, the judge and the extractor, which reads only the record. The tests of forgeries come with controls: a judge that trusts its caller, a judge that skips the link, and a validator that does not evaluate the tables.

The simulation has no device, ledger, masks, grinding or inverse calls, it keeps callers from the judge's oracle only by convention, and it does not evaluate whether the record is bad.
