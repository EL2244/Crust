# Code for the hash-node design

[`prototype/`](prototype/) implements [the hash-node design](../../../notes/systems/hash-node-design.md), and [`shapes/`](shapes/) computes the sizes and round errors of its proofs. The scripts here compute the page's other figures. Each needs only Python's standard library, runs as `python3 NAME.py`, and prints `NAME.out`.

| Script | What it computes |
|-|-|
| `loads.py` | Sizes of bodies and addresses, the caps of rules K0 and K1, the cost of a read, and what wallets, validators and relays read and keep at three loads |
| `windows.py` | The default anchor and expiry at every tip: which releases, bumps and renewals pass for each life $G$ of a version, and when an approval dies |
| `waits.py` | The proofs between a request and its release for the slowest wallet, priced at the prototype's times |
| `schedule.py` | The binary counter of the sync schedule (Section BS.3). It tests the formula for the steps of a session and the first inequality of Lemma K(b), for up to 130 units |
| `sync_costs.py` | Those steps, priced at the prototype's times (Section BS.4) |
| `ranks.py` | The longest chain of each workflow of Theorem R(c), tested against bands and slots |
| `bounds.py` | Theorems T, P0 and P in bits (Sections B.4 to B.7 and BP.7), with the formulas of [`../cell-transfer-bounds`](../cell-transfer-bounds/) and [`../cell-standard-blake3-mode`](../cell-standard-blake3-mode/) |
| `volume.py` | With the formulas of `bounds.py`: the point at which the bound of Theorem B(e) reaches 1 for quantum queries, Theorem T with scanning or mining counted as honest work (Section B.5), and the cap on step W0 (Section B.7) |
| `privacy_terms.py` | With the counts of `bounds.py`: the terms of Section BP.7 for enrollment and for the two KEMs, and the floors of part (b) of Theorem P |
| `compare.py` | The tables of Appendix C and the bar charts of the main text, from `prototype/times/`, which also times the cell design, and from [the lattice-node design's times](../lattice-node-design/times/) |
| `backlog.py` | The queue of unmined payments under the cap of rule K0, and the price of spam (Appendix D) |
| `scan_and_spam.py` | From measured times: the scan (Section BS.4 and Appendix C), remaking a block proof, and eviction and proving under spam (Appendix D). Also the slots of a wrongly padded suffix tree (Section E.3) |
| `child_price.py` | The prices in Section E.2, from the outputs in `shapes/` |
