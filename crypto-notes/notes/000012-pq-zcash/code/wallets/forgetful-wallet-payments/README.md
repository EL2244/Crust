# Code for the two-action wallet

These scripts go with [two zero-value actions](../../../notes/wallets/forgetful-wallet-payments.md), and use the model in [shared/wallet-reads](../../shared/wallet-reads).

- `costs.py` prints the daily traffic and its parts, the variants, restores, the server's storage and time, the sizes of payments, the Poisson estimates of section B.3 of the note, the trials of labels, the tables that a restore reads and the margins of the hypotheses in section B.4. Its output is `costs.out`.
- `figure.py` writes the page's figure.
