# Bounds for simulation and extraction beside honest proofs

`bounds.py` evaluates Theorem T1 of [the page on simulation and extraction](../../../notes/quantum-proofs/closing-atomic-runs.md). For each part of the theorem it prints $\log_2$ of the number of queries at which the error reaches 1, with $2^{40}$ honest proofs, for true and for seeded randomness. It also prints part (b) with no honest proofs, the term $\mathsf{halt}$, and the factor $c_B$ by which the simulator multiplies the attacker's work. Last come the quantum rows again under Corollary (v), with $2^{52}$ free calls, and then, at P1, the error of (a) at $2^{64}$ queries and the simulator's added work and memory.

Run it with `python3 bounds.py`. Its output is in `bounds.out`.

The inputs are the page's limits on the shape of a proof (Section 1), and these values for [the three profiles](../../../notes/quantum-proofs/quantum-oracle-kit.md).

| | P1 as specified | P2 as specified | Wide PD |
|-|-:|-:|-:|
| Round error $\varepsilon$ | $2^{-132}$ | $2^{-264}$ | $2^{-197}$ |
| Bits of a digest, $n$ | 256 | 392 | 360 |
| Bits of a seed, $k_c$ | 256 | 384 | 256 |
| 64-bit words of a leaf's salt, $\mathrm{sg}$ | 8 | 11 | 10 |
| Bits of the field $F$ | 192 | 320 | 256 |
| Probability of an abort, $`p_{\rm ab}`$ | $2^{-184}$ | $2^{-311}$ | $2^{-247}$ |
| Calls that derive the prover's seed, $c_9$ | $2^{15}$ | $2^{15}$ | $2^{15}$ |

The round errors and digests, and the seeds at P1 and P2, are those of Section 12 of [the registry design's specification](../../../notes/systems/registry-specification.md). Wide PD has keys of 256 bits. The salts are those of the shapes in Section 9 of [the one-layer bounds](../../../notes/quantum-proofs/one-layer-fold-quantum.md). The abort probability is $2^8/\vert F\vert$ at P1 and $2^9/\vert F\vert$ otherwise, by Lemma 7 and Section 3.5 of [the proof system](../../../notes/zero-knowledge/hiding-binary-iop.md).
