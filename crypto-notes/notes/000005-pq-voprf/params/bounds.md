# Error terms of the parameters

This page gives the error terms of every suite, derived from the parameters, together with the estimated costs of attacks on Module-LWE. The key proof and the client proof each have an error near 2^-202 per query. Setting aside the terms in the number T of hash calls, the claims put the privacy terms of a session at 2^-93 to 2^-97. The bound on the decryption noise reaches at most 98.5% of q/2. Across the three cost models of the second table, attacks on Module-LWE cost 44 to 59 bits more than attacks on ML-KEM-768. security_table.py generates both tables, from suites.json for the error terms and from check.out for the estimates.

## Error terms

Errors are rounded up and entropies down. Rows with a unit or a ratio show no logarithms.

[The paper](../sylvanite.pdf) derives the terms; CL, L, Bd and Wd are as in SPEC.md. The distance of one attempt of Blind from a dummy attempt is at most the sum of 2 eps_smp (samplers), 4 Dm eps1 (smoothing), d_0 and d_1 (the chance that a projection matrix stretches the secrets too far). eps_att adds the chance that the client's norm test fails, and eps_ses is the term per session. eps_prj is the error of a projection, eps_pk that of the key proof, and p_max the error probability of the check slots.

Lean's kernel checks every entry except the Rényi order, which is an input (claim `correct`; Spec/Math/Numbers/Rows.lean states what each row claims). The rows are tied to the theorems as follows.

- The rows for projections, degree tests and queries are stated with the definitions that the theorems on the proof systems use.
- Witness/RowTerms.lean ties the rows for sumcheck, batching, rank, smoothing, d_0, d_1, samplers and p_max, and the norm behind the Rényi loss, to the theorems where they occur.
- The row for eps_att and eps_ses is proved as two bounds: on the view of one attempt and, over typed random oracles (a separate oracle for each use of the hash), on the distance of clients from simulated clients. The bounds of the claims ([SOUNDNESS.md](../SOUNDNESS.md)) use eps_ses = 2^-simBits, where simBits is a constant of the suite in Spec/SuiteId.lean; this exceeds the entry for sessions by no more than one bit.

From the entry for sessions, Witness/RowSession.lean derives the privacy of one session over the same oracles. A server that makes at most 2^80 classical hash calls for each of its key, its reply and its guess, and that sees the number of attempts, the request and the verdict but neither outputs nor traces, tells two choices of inputs apart with advantage at most 2^-92. The honest server is one such server, and except with probability 2^-78 its key validates and its reply is accepted.

<!-- BEGIN bounds -->
| log2 of | P192T | V192 | V192T | B192 |
|---|---|---|---|---|
| eps_prj, client / key | -202.0 / -202.0 | -202.0 / -202.0 | -202.0 / -202.0 | -202.0 / -202.0 |
| client proof: degree / sumcheck / queries | -223.4 / -215.9 / -202.1 | -203.4 / -238.9 / -202.3 | -203.2 / -238.9 / -202.3 | -206.2 / -238.9 / -202.2 |
| client proof error | -202.0 | -202.0 | -202.0 | -202.0 |
| key proof: degree / batching / queries | -218.3 / -216.9 / -202.1 | -223.3 / -239.9 / -204.0 | -223.3 / -239.9 / -204.0 | -223.3 / -239.9 / -204.0 |
| eps_pk | -202.0 | -202.0 | -202.0 | -202.0 |
| eps_rank | -213.4 | -236.4 | -236.1 | -235.9 |
| leaf min-entropy, client / key (bits) | 3006 / 6695 | 5423 / 21023 | 6095 / 39551 | 12959 / 36671 |
| 4 Dm eps1 / d_0 / d_1 | -100.3 / -100.5 / -100.1 | -100.2 / -101.5 / -100.1 | -100.3 / -101.2 / -100.1 | -100.3 / -101.5 / -100.1 |
| eps_smp | -100.7 | -98.7 | -97.9 | -96.1 |
| eps_att / eps_ses over typed oracles, without eps_zk and T terms (b of the claims is simBits) | -97 / -97 | -96 / -96 | -95 / -95 | -94 / -94 |
| p_max | - | -39.0 | -39.0 | -42.2 |
| decryption margin: (CL Bd/L + Wd)/(q/2) | 0.937 | 0.982 | 0.971 | 0.985 |
| Renyi loss at 2^-202 (bits), order a | 3.00, 112 | 0.49, 674 | 0.69, 477 | 0.49, 673 |
<!-- END bounds -->

In either proof system a false statement can agree with a codeword on as many positions as the degree allows, d of the D positions. For uniform positions, a nonce passes g bits of grinding and opens l positions among these d with probability C(d, l) / (2^g C(D, l)), so searching nonces takes 2^202.1 to 2^204.5 Keccak calls at one call for each nonce. `repair_<S>`, one theorem per suite, evaluates the ratio, and `ProofNumbers.nonce` proves the lower end for the samplers of both proof systems.

## Estimates

Both the log2 costs of attacks on Module-LWE and the simulated acceptance rates below are estimates, read from check.out. The costs are those of the lattice estimator (evidence/mlwe/levels.out).

<!-- BEGIN estimates -->
| | P192T | V192 | V192T | B192 |
|---|---|---|---|---|
| MLWE (S,E): primal beta, core-SVP ; best cl, qu, MATZOV | 788 230 ; 224.1 204.1 247.4 | 809 236 ; 232.1 211.2 255.8 | 809 236 ; 232.1 211.2 255.8 | 809 236 ; 232.1 211.2 255.8 |
| MLWE (P_r;P_u,P_v): primal beta, core-SVP ; best cl, qu, MATZOV | 788 230 ; 224.1 204.1 247.4 | 809 236 ; 232.1 211.2 255.8 | 809 236 ; 232.1 211.2 255.8 | 809 236 ; 232.1 211.2 255.8 |
| accept keygen, tag, blind (sim.py) | 0.951 0.95 1.0 | 0.965 - 1.0 | 0.971 1.0 1.0 | 0.973 - 1.0 |

ML-KEM-768, same estimator: 624 182; 174.3 160.0 196.4
<!-- END estimates -->
