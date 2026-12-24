# Quantum bounds for the delivery KEMs

`bounds.py` evaluates the terms of [the quantum proofs for the cell design's delivery KEMs](../../../notes/delivery/delivery-kem-quantum.md), and prints the figures of that page. Its first table gives the number of queries at which each term reaches 1. Its second gives the value of a term at a fixed number of queries. At the design's counts a term is doubled, as Theorem 5 of [the design's privacy proof](../../../notes/zero-knowledge/cell-privacy-theorem.md) doubles it, unless its row says otherwise.

    python3 bounds.py > bounds.out

The failure rates are inputs. Those of L34 and L35 come from [the diversified KEM's page](../../../notes/delivery/lwe-diversified-addresses.md), and assume exact sampling. Those of ML-KEM come from FIPS 203. The rooted Module-LWE term is priced by the reduction's time over the quantum core-SVP cost, at block sizes from [the diversified KEM's estimates](../lwe-diversified-addresses/sizes.out) and, for ML-KEM-512, [the labeled KEM's](../cell-labeled-kem/terms.out).
