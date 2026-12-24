# Programs for light wallets that do not scan

These programs go with [Exact records for light wallets, and the price of not scanning](../../../notes/delivery/delivery-and-authority.md). The scripts in this folder need only Python 3. Run `python3 costs.py`, and likewise for the others. The `.out` file of the same name is the output.

- `costs.py` is the cost model of Appendix D: daily reads, restores, the servers' work, spam, sizes and waits. It takes the sizes of lattice PIR from [the shared programs for private reads](../../shared/wallet-reads/), and runs for about a minute.
- `figure.py` draws the page's figure from that model: `python3 figure.py > ../../../notes/delivery/figures/delivery-and-authority-1.svg`.
- `hash_calls.py` counts the hash calls of the value proof and of the receipt, and the bytes of the responder's token (Appendix B.1 and B.2).
- `window_test.py` evaluates the two error bounds of the committee's window test (Appendix B.4), and bounds the probability that honest randomness exceeds the norms that they assume.
- `committee.py` estimates what one member of the committee sends for each cell (Appendix B.4).
- [`many-key-kem/`](many-key-kem/) implements the many-key KEM in C, with tests, times and the bounds of Lemma (no miss) (Appendix B.5).
- `sizes.py` gives the sizes, scan volumes and link rate of the many-key KEM (Appendix B.5).
- `salted_dealing.py` bounds the probability that a three-server read needs a second pass, for each size class (Appendix F.1).
- [`receipt/`](receipt/) proves the receipt and checks it on an emulated Cortex-M4 (Appendix B.2).
