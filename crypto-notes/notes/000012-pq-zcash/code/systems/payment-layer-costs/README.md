# What a payment costs

`python3 costs.py` prints `costs.out`: the body sizes, daily reads, break-even points and costs of junk in [the costs of a payment](../../../notes/systems/payment-layer-costs.md). It needs only Python 3.

The reads come from the wallets' own cost models: the channel wallet's in [`wallets/file-keeping-wallet`](../../wallets/file-keeping-wallet/), and those of the baseline, two-action and fee-note wallets in [`shared/wallet-reads`](../../shared/wallet-reads/). The baseline's checked reads, with and without dust, are from [`systems/daily-reads`](../daily-reads/). The memo sizes are inputs, and the traffic mix is assumed. Tachyon's sizes come from [`shared/tachyon-sizes`](../../shared/tachyon-sizes/).
