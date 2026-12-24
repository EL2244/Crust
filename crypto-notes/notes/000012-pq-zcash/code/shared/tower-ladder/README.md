# The quantum bound for a tower of proofs

`tower_ladder.py` evaluates the bound in [Section 6 of the short tower](../../../notes/recursion/short-proof-tower.md#6-time), a fixed stack of one to three levels of proofs over a ledger's payments. It starts from the attacker's budget of gates, and enlarges it at each level by the cost of that level's reduction. That cost includes the *load*, the honest proving, checking and decoding in 50 years of the ledger, which the reduction must repeat. The loads are the counts in Section 4 of [the supplement on recording queries](../../../notes/recursion/short-proof-tower-recording.md#4-loads-for-theorem-3). [`ladder_bits.py`](../../recursion/short-proof-tower/ladder_bits.py) shows how to call the library. A call of `graded` switches it to the errors and loads of [graded towers](../../../notes/recursion/graded-proof-towers.md).

## The price of a hash call

The bound assumes that a hash call costs the attacker at least $g$ gates, and no such lower bound is known. The code takes $g=g_0/2^{\mathtt{sc}}$, where $g_0$ is the size of a textbook circuit: $2^{17.65}$ gates for BLAKE2b, $2^{15.85}$ for BLAKE3 and $2^{17.22}$ for Keccak-f. The pages use four values.

| Price | `sc` | What it stands for | Bits at depth 1, 2, 3 |
|-|-|-|-|
| $g_0$ | 0 | The textbook circuit. It is too high, since [in-place circuits](../../recursion/graded-proof-towers-proofs/cipher_circuits.py) for both BLAKEs take $0.83g_0$ | 64.6, 63.5, 60.7 |
| The first price | 0.42; 0.15 for Keccak-f | $0.75g_0$ and $0.9g_0$, a little below the circuits that we know for general inputs | 64.4, 63.1, 59.9 |
| $g_0/2$ | 1 | A margin for inputs with few free bits | 64.1, 62.4, 58.7 |
| The low price, $g_0/4$ | 2 | A wider margin | 63.4, 60.9, 55.9 |

The bits are $\log_2$ of the budget, in Keccak calls, at which the bound reaches 1, in the hardest case: the attacker may call the cipher or permutation inside each hash, in both directions, and below the wallet proofs there is a further level that proves that a note has stayed unspent. `prices.py` computes them, with the other cases and with prices down to $g_0/8$ (`prices.out`). In the case shown, a halving of the price down to $g_0/4$ costs at most 0.8 bit at depth 1, 1.6 at depth 2 and 2.9 at depth 3. At $g_0/8$ the bound is vacuous at depth 3.

`sparse_inputs.py` shows what an attacker saves by fixing most of the input. With 64 free input bits and 64 wanted output bits, folding constants and dropping unused gates leaves 0.72 of the textbook circuit for BLAKE2b, 0.67 for BLAKE3 and 0.91 for Keccak-f (`sparse_inputs.out`). So the first price is too high for both BLAKEs on such inputs, and $g_0/2$ lies below all three counts. The script needs the blake3 package. It checks the whole circuits against library hashes, and the shrunken ones against the whole.
