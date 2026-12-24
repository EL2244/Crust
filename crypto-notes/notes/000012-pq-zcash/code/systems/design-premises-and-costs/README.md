# The five designs side by side

These scripts go with [What five ledger designs assume, and what a payment costs in each](../../../notes/systems/design-premises-and-costs.md). Run each as `python3 NAME.py`; `NAME.out` is its output. They need only Python 3.

| Script | What it prints |
|-|-|
| `tables.py` | The page's tables of bytes on chain and of costs at the wallet, the times for old notes, the loads on miners, validators and relays, and the two tables of [Chapter 11](../../../11-designs.md) |
| `bounds.py` | The page's figures in bits, against classical and quantum attackers |

Neither script measures anything. Each reads its inputs from the saved outputs of the designs' own programs, so a new measurement carries through by a rerun. The constants at the top of `tables.py` are fields of the formats, and the conversion of a device's cycles to seconds: 64 MHz with a margin of 12%, and 1.6 times as long on slow flash where a firmware's own factor is not measured.
