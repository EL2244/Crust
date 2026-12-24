"""What the tests add to the text: fixed seeds, the digest of all messages, and the comparison with a file of vectors."""
import hashlib
import os
import sys

sys.path.append(os.path.dirname(os.path.abspath(__file__)) + "/../../../../specs/reference")
import glaze_joined as J
from glaze_joined import le

KEYGEN, OFFLINE, ONLINE = 0, 1, 2
digest = lambda b: hashlib.shake_256(b).hexdigest(32)


def seeds(label):
    """The seeds of code/common/harness under a label."""
    return lambda purpose, party, counter, size: hashlib.shake_256(b"harness/seed" + le(counter, 8) + f"{label}/{purpose}/{party}".encode()).digest(size)


class Meter:
    """Hashes and counts messages as the meter of code/common/harness does."""

    def __init__(m, n): m.hash, m.phase, m.step, m.rounds, m.sent = hashlib.shake_256(), KEYGEN, 0, 0, [0] * n
    def begin(m, phase): m.phase, m.step = phase, 0
    def note(m, back, party, message): m.hash.update(bytes([m.phase, back]) + le(m.step, 8) + le(party, 8) + le(len(message), 8) + message)
    def local(m): m.step += 1
    def transcript(m): return m.hash.hexdigest(32)

    def round(m, parties, requests, step=None):
        """One request for each party. step(place, request) gives the reply, and with no reply this is a delivery."""
        for i, x in zip(parties, requests):
            m.note(0, i, x)
        replies = [step(p, x) for p, x in enumerate(requests)]
        if replies[0] is not None:
            m.rounds += m.phase == ONLINE
            for i, x in zip(parties, replies):
                m.note(1, i, x)
                m.sent[i] += len(x) * (m.phase == ONLINE)
        m.step += 1
        return replies


class Judge:
    def __init__(j, path): j.lines, j.seen, j.bad = J.vectors(path), set(), 0

    def say(j, name, ok):
        print("pass" if ok else "FAIL", name, flush=True)
        j.bad += not ok

    def line(j, name, value):
        j.seen.add(name)
        j.say(name, j.lines.get(name) == value)
