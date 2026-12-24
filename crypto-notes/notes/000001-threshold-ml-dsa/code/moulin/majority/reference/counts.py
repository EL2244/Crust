#!/usr/bin/env python3
"""The bytes that tests/costs.rs of moulin-majority and moulin-helped hold as literals, from the closed count.

Run: python3 counts.py FILE   for one of these files. Each printed line lists words that stand in a row in FILE, and
tools/reference.py looks for them there. The count is calc/moulin/_majority_model.py without the sealed layer.
It follows the message formats of the specifications and shares no code with the crates.
"""
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[3] / "calc" / "moulin"))
import _majority_model as m

m.SEALED = False
if Path(sys.argv[1]).resolve().parents[1].name == "majority":
    for t, n, f in ((3, 5, 1), (7, 10, 3)):
        batch = m.Run(t, n, f, t, 4, pack=False).sent[0]
        print(t, n, m.key_generation(f, n), m.resharing(f, t, f, n)[0], batch, sum(m.six_rounds(f, t, 1)))
    print("Offline", m.Run(7, 10, 3, 10, 4).sent[0])
else:
    print("batch", *m.Run(3, 5, 2, 5, 4, helped=True).sent)
    print("reshare", m.key_generation(2, 5, helped=True), m.four_rounds(3, 1), *m.helped_resharing(2, 3, 2, 5))
