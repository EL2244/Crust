"""Outside servers and helpers under falls (proofs/outside-adaptive.md): parties that take messages, and one play for each tested row of Table B and of the helper rules.

Run:  python3 outside_adaptive_inputs.py   (under two minutes)

Table B runs on the parties of exact_outside_toy.py, and the plays on the helper rules (section 8, Helpers on cores) run on those of outside_cores_inputs.py. Their own tests run too, and have their rows there.
Real: values at full size, runs of the servers on points, pads and Verdict, channels on ML-KEM-1024, and the hand-off and signing of helpers and holders.
Ideal: set-ups, batches, key generation but for the opening of t, and the KEM of fresh runs and of the helpers. Plays on Table B pick messages on which the attempt signs.
Honest runs sign for OpenSSL's verifier. A play reads messages, corrupt parties and what a fall shows. Where the gain is a lost simulation, the play asks for the event itself:
the term of one honest party shows, or a value opens without the party that is to carry the shift. Two plays begin on stored keys of a hostile dealer, who lies outside the game. Each play fails under all rules and works with the rule of its row dropped.
Idle rows hold moves for a term, a pad or an open Top that fail also with the rule dropped. Table 2 of proofs/seed-engine-adaptive.md has other moves on some of these rules.
"""
import sys

import _outside_adaptive_asks as B
import _outside_adaptive_helpers as C
from _inputs_kit import controls

done = []
def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
pick = lambda rows: [r for r in rows if len(sys.argv) < 2 or any(a in r[0] or a in r[1] for a in sys.argv[1:])]
for name, part in (("B", B), ("C", C)):
    controls(check, pick(part.TABLE), pick(part.IDLE), part.HONEST if len(sys.argv) < 2 or "honest " + name in sys.argv else (), part.Rig)
    print("Table %s: %d rows with %d plays, %d idle rows with %d plays" % (name, len(part.TABLE), sum(len(x[2]) for x in part.TABLE), len(part.IDLE), sum(len(x[2]) for x in part.IDLE)))
print("servers: %(forms)d honest forms, %(asks)d asks and %(attempts)d attempts, %(chains)d of them on chains, gave %(signed)d signatures, each the standard's on its nonce; %(looks)d looks at a server showed no pad of a sent message" % B.tally)
print("helpers: %(forms)d honest forms gave %(signed)d signatures in %(attempts)d attempts, each a stock pass on the same nonce" % C.tally)
print("%d of %d checks hold" % (sum(done), len(done))); sys.exit(not all(done))
