# A wallet's daily reads

`python3 reads.py` prints `reads.out`: the figures of [the comparison of daily reads](../../../notes/systems/daily-reads.md). It needs only Python 3.

The channel wallet's tables and the price of a checked private read come from [`wallets/file-keeping-wallet`](../../wallets/file-keeping-wallet/). The script lays out the baseline wallet's tables in the same way, and prices the rows of the transaction-id tree. For the light wallet it takes the measured day in [`day.out`](../../wallets/seed-chain-payment-recovery/reader/day.out) and reprices the private reads.

The mix of traffic, the sizes of rows and the five addresses on which the baseline wallet awaits a first payment are inputs.
