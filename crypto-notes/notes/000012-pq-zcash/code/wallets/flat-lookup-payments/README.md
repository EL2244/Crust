# Leaks and floods in the wallet with eight-byte tags

These scripts compute figures in Section 4 and Appendix A of [Finding payments from the seed with an eight-byte tag](../../../notes/wallets/flat-lookup-payments.md). They need only Python 3, run as `python3 NAME.py`, and have their output saved beside them. The page's daily reads come from [the lookup's cost model](../../delivery/private-batch-lookup/costs/daily.py).

| Script | What it computes |
|-|-|
| `keys.py` | How often addresses share a KEM key, and how many keys a requester of addresses collects, exactly and by running the rule |
| `look.py` | The probability that tagged entries crowd a receipt out of a look |
| `flood.py` | The bytes that a row of debt costs, and the number of rows at which downloading the window is cheaper. It imports the lookup's table shapes |
