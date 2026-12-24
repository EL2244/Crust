# Scans, approvals and larger payments in set W

`other_work.py` adds wallets' scans, or $2^{64}$ approvals, to the honest work in Theorem E, and prints the number of queries at which the bound then reaches 1/2. It counts this work by its calls of the circuits' hash, purpose by purpose. Each line gives $\log_2q$ for the hash bounds R, Y and M. The hash terms take the values that they would have for an ideal hash, as [the overview](../../../notes/quantum-proofs/flat-ledger-quantum-variants.md) explains. The count by time is in [the folder on honest work](../quantum-ledger-reductions-set/honest-work/).

`larger_payments.py` computes set W's upload for 2, 4, 8 and 16 inputs, and its on-chain bytes for up to 8, from the format of the wallet proof and the size model of the block proof.

`key_search.py` prints the success of Grover's search for one key. The overview sets it beside the bound, and uses it to value the signature scheme's term. It also prints the KEM's term.

Run each with `python3 NAME.py`. The first two use the modules in [code/shared](../../shared/), and `NAME.out` is the output.
