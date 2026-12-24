# Comparison with VCVio

The theorems of this Lake project relate definitions under the claims to those of the Lean library [VCVio](https://github.com/Verified-zkEVM/VCVio), namely oracle programs, the random oracle, query bounds, the Module-LWE and PRF advantages, and Merkle openings. No claim depends on them. They are evidence that our definitions match the established ones in meaning, within the limits given under T1 in [SOUNDNESS.md](../SOUNDNESS.md#4-trusted-base).

The file `lock` gives the theorems, each with a hash of its statement; `mutants` lists changes to definitions that must break their proofs. Run in the note's folder, `tools/references.py [selftest]` checks both.
