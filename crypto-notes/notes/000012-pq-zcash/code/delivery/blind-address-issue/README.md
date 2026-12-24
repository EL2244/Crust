# Scripts for the bounds on stateless addresses

These scripts compute the figures in [Stateless addresses from hashes must trade privacy against scanning work](../../../notes/delivery/blind-address-issue.md). Each needs only Python 3. Run it as `python3 NAME.py`; its output is stored in `NAME.out`.

- `holder_tokens.py` evaluates Theorem 1: how many tokens of one address the holders must see, and how many queries they make. For comparison, it also gives their advantage against the class-key and column schemes of Section 3. Its last line is the testers' budget in Theorem 8.
- `string_thresholds.py` finds the least number of addresses at which each two-token bound of Theorem 5 becomes positive, and the least at which it reaches half its limit. It prints base-2 logarithms.
- `two_token_cells.py` simulates the two-lines scheme of Section 3 at small $p$, with ideal functions. It estimates how often $t$ holders can compute the target's secret pair from their own, averaged over 200 random sets of holders, and prints the bound of Proposition 6 beside it. It also computes the address sizes of the labels and two-lines schemes, and the number of quantum queries at which the bounds of Proposition 6 become void.
