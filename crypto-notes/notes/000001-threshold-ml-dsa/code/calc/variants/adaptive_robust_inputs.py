"""The robust forms under falls, over epochs and with public blame: parties take messages and make the tests of Tables A and B (proofs/adaptive-robust.md) and of this script.

Run: python3 adaptive_robust_inputs.py
Models: a stateless signer, moves on seeds and among four, a beacon on a chain, and small engines with dealt shares for robust packed signing and the pipeline, with verdicts and judges,
among four and seven parties (five or eight in some plays), over a prime field of 31 bits. Real: sharings, products, masks, pads, counts and the tests of the tables.
Ideal: KEM, signatures, links, hashes, consensus, the rounding circuit and the making of seeds. A response is a nonce plus a challenge times a key of one or two values. Places are read at the start,
between epochs or at the end. Callers approve each description and message that a play hands them, so the plays on tests of such words show what follows from a false word.
A play wins with the outcome that its row names: most often the key, a false share, a second or early value, a lost round, a liar that goes free, honest parties that count as silent, a run that stays open, or a judge that names a party which never fell.
On seeds the rank of the view decides whether a value shows. In the dealt engines the key is computed and compared. A liar goes free if its lie is used or kills the run, it discloses where a disclosure is asked, and no proof names it.
"""
import sys

import _adaptive_robust_beacon as beacon
import _adaptive_robust_dealt as dealt
import _adaptive_robust_move_plays as moves
from _inputs_kit import Net, controls

mark = lambda name, rows: [(r, name + ", " + t, p) for r, t, p in rows]
parts = (("moves", moves), ("beacon", beacon))
TABLE = [x for n, m in parts for x in mark(n, m.ROWS)] + mark("dealt", dealt.ROWS)
IDLE = [x for _, m in parts for x in m.IDLE] + dealt.IDLE
HONEST = [x for _, m in parts for x in m.HONEST] + dealt.HONEST

done = []
def check(text, ok):
    done.append(ok)
    print("ok  " if ok else "FAIL", text, flush=True)

controls(check, TABLE, IDLE, HONEST)
for text, plays, without in moves.LIMITS:
    won, lost = (sum(bool(p(Net(i))) for i, p in enumerate(x)) for x in (plays, without))
    check("under all rules, %s: %d of %d, and %d without the move" % (text, won, len(plays), lost), won == len(plays) and lost == 0)
print("rows with a play: %d; plays: %d; idle: %d; all checks pass: %s" % (len(TABLE), sum(len(p) for _, _, p in TABLE), len(IDLE), all(done)))
sys.exit(not all(done))
