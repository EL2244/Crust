# Sizes of the batch arguments from LWE

`sizes.py` computes the figures in Section J of [Batch arguments from LWE, with one matrix product as the hash](../../../notes/short-proofs/coinless-lwe-batching.md). For each of Theorems 1 to 5, it iterates the conditions on the parameters to a fixed point, and prints the sizes of the proof and the reference string in bits, the verifier's work in modular operations, and the reduction's loss. For Theorem 2, it searches a grid for the smallest batches whose proofs are a half and a sixth of the witnesses. For Theorems 4 and 5, it estimates the merge circuit at four wires and four constraints for each bit added.

Run `python3 sizes.py`. It needs only the standard library, and its output is in `sizes.out`.
