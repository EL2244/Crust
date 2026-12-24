# Figures for the short tower

These scripts compute the figures of [the page on the short tower's block proof](../../../../notes/short-proofs/short-tower-block.md) that need no prover. They need only Python, and each `.out` file is the output of the script of the same name.

| Script | What it computes |
|-|-|
| `bits.py` | The classical sums of the main text, the bits of Lean's bounds in Appendix D, two rates in the load of Appendix A, the term of Theorem 2, the tries that land a message under a one-time key, and the figures beside Theorem E.3, from [the signer's output](../../../signing/stateless-hash-signer/figures.out) |
| `hiding.py` | The distances and amounts of randomness in Appendix C |
| `blocks.py` | The size of the product tree for live bits, the load of 50,000 payments a second from [the table of costs](../table.out), the payments in a block, the comparison with [Tachyon's sizes](../../../shared/tachyon-sizes/README.md), the range of times per payment and the memory of a wallet proof |
