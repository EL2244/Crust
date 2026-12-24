# Figures for the prime design

The script `figures.py` recomputes the arithmetic behind [the prime design](../../../notes/systems/prime-design.md) and [its device rules](../../../notes/systems/prime-device-spec.md). It covers the break-even point with Tachyon, the throughput caps, the fee cap for a scanning wallet, the cost of dust coins, the published alternatives to scanning (scaled to ten payments per second and a million wallets), and a comparison of sizes with the recursive design's. Every published figure comes with its source. The stamp length is taken from [the count of bytes](../prime-measured-costs/bytes.out) and the fullest block from [the ledger's](../prime-design-rules/bytes.out). Tachyon's sizes come from [the shared script](../../shared/tachyon-sizes/).

Run it with `python3 figures.py`. It needs only the standard library, and `figures.out` is its output.
