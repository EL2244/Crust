# Third-party material

The following material in this note comes from others.

| Item | Place | Source |
|-|-|-|
| Test cases named wycheproof | [cases.txt](../code/common/mldsa/vectors/cases.txt), [Vectors.lean](../lean/Fips204/Witness/Vectors.lean) | [C2SP Wycheproof](https://github.com/C2SP/wycheproof), copyright The Wycheproof Authors, as the crate wycheproof 0.7.0 carries it; selected and written in another format in 2026 |
| Test cases named acvp | the same files | [NIST's ACVP-Server](https://github.com/usnistgov/ACVP-Server) 1.1.0.40; selected and written in another format in 2026 |
| Test cases named keccak | [cases.txt](../code/common/mldsa/vectors/cases.txt) | The Keccak team's known answers and, in one cSHAKE case, NIST's sample 3 for SP 800-185, as the crate sha3 0.10.9 carries them |
| Known answers for TurboSHAKE | [Statement.lean](../lean/Fips204/Witness/Statement.lean), [keccak-more.txt](../lean/run/keccak-more.txt) | The crate sha3 0.10.9 |
| Samples for cSHAKE and KMAC | [sponge.rs](../code/common/mldsa/tests/sponge.rs), [Statement.lean](../lean/Fips204/Witness/Statement.lean), [keccak-more.txt](../lean/run/keccak-more.txt), [sponge.py](../code/common/mldsa/vectors/sponge.py), [tests.rs](../code/moulin/majority-full/src/tests.rs), [test_reference.py](../code/rime/reference/test_reference.py), [nilas.py](../specs/reference/nilas.py), [Met.lean](../lean/ties/Refine/MoulinCore/Statement/Met.lean), [BaseWitnessSpec.lean](../lean/ties/Refine/MoulinMajorityFull/Main/BaseWitnessSpec.lean), [SpongeKnownAll.lean](../lean/ties/Refine/MoulinMajorityFull/Proof/SpongeKnownAll.lean) | NIST's examples for SP 800-185, in part as the crate tiny-keccak 2.0.2 carries them |
| The AES-128 example, and one lane of the known answer on Keccak's zero state | tests in [code/aggregate](../code/aggregate) | FIPS 197, and the Keccak team |
| Vectors of FROST and TurboSHAKE | [rfc9591-e1.txt](../code/yardsticks/vectors/rfc9591-e1.txt), [sponge.rs](../code/common/mldsa/tests/sponge.rs) | RFC 9591 and RFC 9861, copyright 2024 and 2025 IETF Trust and the documents' authors |
| Two covering designs, on 13 and 25 points | [shared_keys_rows.py](../code/calc/variants/shared_keys_rows.py), [_stateless_seeded_covering.txt](../code/calc/variants/_stateless_seeded_covering.txt) | The [La Jolla Coverings Repository](https://zenodo.org/records/19735294), version 1.2, by Daniel M. Gordon, whose site credits the design on 25 points to Dietmar Pree; the first written as bit masks in 2026, the second as [its page](https://ljcr.dmgordon.org/cover/show_cover.php?v=25&k=16&t=8) lists it |
| Outlines of letters in the figures | [figures/](../figures/) | [Inter](https://github.com/rsms/inter) 4.0, copyright The Inter Project Authors |
| Outlines of formulas in the figures | the same folder | [MathJax](https://github.com/mathjax/MathJax-src) 3.2.2 (the package mathjax-full), copyright The MathJax Consortium, with the shapes of its TeX fonts, copyright Design Science, Inc. |
