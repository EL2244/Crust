"""Rime: a committee that the adversary holds publishes the gid of a protected key (proofs/second-committees-rime-nunatak.md, section 1).

Command, from code/: python3 calc/security/second-committees-rime-gid.py   (about ten seconds)
One machine stands at place 1 of a protected 2 of 3 and at place 1 of a committee that the adversary holds. Parties run the Python reference with bound sessions.
The application approves a message for the second committee alone. The play must work where words are filed by a gid that comes from the group, and fail on the two hosts that keep a form of the rule.
"""
import importlib
import sys
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "rime" / "reference")]
fips, core, keygen, sign, suites = map(importlib.import_module, "fips core keygen sign suites".split())
Abort = core.Abort

fresh = lambda label, size=32: fips.shake256(b"play/" + str(label).encode()).read(size)


def make(name, seeds):
    d = keygen.describe(suites.params(suites.suite_of(129), 2, 3), name, [keygen.identity(s)[0] for s in seeds])
    for again in range(20):
        try:
            ps = {i + 1: keygen.Party(s, d, fresh(f"run/{i}/{again}")) for i, s in enumerate(seeds)}
            co, ms = keygen.Coordinator(d), {i: p.message() for i, p in ps.items()}
            for _ in range(4):
                rs = co.replies(ms)
                ms = {i: p.step(rs[i]) for i, p in ps.items()}
            return d, co.recovery_data(ms)
        except Abort:
            continue


M, H, X, Y, Z = (fresh("seed/" + n) for n in "MHXYZ")
d1, data1 = make(b"protected", [M, H, X])
d2, data2 = make(b"second", [M, Y, Z])
g1, g2 = keygen.check(data1), keygen.check(data2)


class Host:
    """One seed and two descriptions. Each group publishes a gid for its description, and a word names gid, set, context and message."""

    def __init__(self, rule):
        self.rule, self.words, self.published = rule, {}, {}
        self.proc = {a.g.gid: sign.Signer(a) for a in (keygen.recover(M, d1, data1), keygen.recover(M, d2, data2))}

    def take(self, pid, gid):
        if not self.rule.startswith("tests") or (gid in self.proc and self.proc[gid].g.d.pid == pid):
            self.published[pid] = gid

    def key(self, pid, gid, S, ctx, msg):
        return ((pid,) if self.rule == "files words by description" else ()) + (gid, tuple(S), ctx, msg)

    def say(self, pid, channel, S, ctx, msg):
        gid = self.published.get(pid) if self.rule.endswith("its store") else channel
        self.words[self.key(pid, gid, S, ctx, msg)] = 50

    def approves(self, gid, S, ctx, msg):
        pid = self.proc[gid].g.d.pid
        return self.published.get(pid) == gid and self.words.get(self.key(pid, gid, S, ctx, msg), 0) > 0


def play(rule, named, word_for):
    """The second group publishes the gid named, and the application approves for the description word_for. Returns whether the protected key signed."""
    h, msg = Host(rule), b"a message"
    try:
        h.take(g1.d.pid, g1.gid)
        h.take(g2.d.pid, g2.gid)
        h.take(g2.d.pid, named)
        h.say(word_for, named if word_for == g2.d.pid else g1.gid, (1, 3), b"", msg)
        xs = {1: h.proc[g1.gid], 3: sign.Signer(keygen.recover(X, d1, data1))}
        hd = {i: x.offer(fresh(f"{rule}/offer/{i}", 48)) for i, x in xs.items()}
        for n in range(20):
            co = sign.Session(g1, hd)
            asks = co.commit_requests({i: fresh(f"{rule}/salt/{i}/{n}") for i in xs})
            hd = co.take_commitments({i: xs[i].commit(b, fresh(f"{rule}/next/{i}/{n}", 48)) for i, b in asks.items()})
            op = {i: xs[i].reveal(b, h.approves if i == 1 else (lambda *_: True)) for i, b in co.reveal_requests(b"", msg).items()}
            sig = co.finish({i: xs[i].sign(b) for i, b in co.sign_requests(op).items()})
            if sig:
                return bool(fips.verify(LEVEL, g1.pk, b"", msg, sig))
    except Abort:
        pass
    return False


LEVEL = 65
ok = True
for rule, wanted in (("files words by gid", True), ("files words by description", False), ("tests the published gid, with words that name the gid of the group's channel", True),
                     ("tests the published gid, with words that name the gid of its store", False)):
    attack, honest = play(rule, g1.gid, g2.d.pid), play(rule, g2.gid, g1.d.pid)
    ok &= attack == wanted and honest
    print(f"a host that {rule}: a word for the second committee signs under the protected key: {attack}; control, a word for the protected key signs: {honest}")
sys.exit(0 if ok else 1)
