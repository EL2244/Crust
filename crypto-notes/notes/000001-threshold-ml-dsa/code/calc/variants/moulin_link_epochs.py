"""Link keys across committees, on the toy of moulin_hosts_inputs.py (proofs/moulin-majority-hosts.md, the frame "public key").

Run:  python3 moulin_link_epochs.py   (seconds)

The operator takes the key of its line from a frame under the link key in the naming, and the network carries this frame. Nobody is controlled.
A read shows the stored shares and the link key of a machine, and the signing key of its words where this lies on the machine. The judge counts, for each committee, the machines that are read while they hold keys or a share of it.
"""
import sys

from _moulin_hosts_more import *

RULE, HAND, OFF = "a new link key for each naming", "the hash of the key by hand", "signing keys off the machine"


class Framed(Operator):
    @step("named", "line", "old?")
    def ask(s, named, line, old=None):
        chan, n = s.host.hello()
        ek = s.say(s.host.draw, "draw", named["order"], order=named["order"])
        frames = s.net.carry(s.name, chan, n) + [(ek, s.net.sign(s.host.link, "public key", chan, n, ek))]
        ek = next(k for k, sig in frames if s.net.valid(named["lines"][line][2], sig, "public key", chan, n, k) and (k == ek or not s.keeps(HAND)))
        s.own[named["id"], line] = ek
        return ek, s.net.sign(s.sk, "key", whole(s, named), line, ek)


class Epochs(World):
    def __init__(w, net):
        super().__init__(net)
        w.stolen, w.words_of, w.count = {}, {}, {}
        net.carry = lambda m, chan, n: [(k, net.sign(sk, "public key", chan, n, k)) for sk in w.stolen.get(m, []) for k in [w.stray()]]

    def name(w, lines, *a, **k):
        for m in lines:
            o = w.op.setdefault(m, None) or w.op.update({m: Framed(w.net, w.I, m, w.form)}) or w.op[m]
            if o.keeps(RULE):
                o.host.link, o.host.lk = w.net.pair("sig")
        return super().name(lines, *a, **k)

    def read(w, m):
        h = w.op[m].host
        w.stolen.setdefault(m, []).append(h.link)
        if not w.op[m].keeps(OFF):
            w.words_of[m] = w.op[m].sk
        w.net.show([x["point"] for x in h.share.values()])
        for order in {x["desc"]["order"] for x in h.share.values()} | {k["order"] for k in h.keys.values()}:
            w.count.setdefault(order, set()).add(m)


def play(lines, T, first, second, seed, drop):
    """It gives: whether the move ended and all old shares went, the most reads in the life of one committee, and whether the key shows."""
    w = Epochs(Net(seed, drop))
    on = w.make(w.name(lines, T, 0))
    file = w.file(on)
    [w.read(m) for m in first]
    new = w.name(lines, T, 1)
    w.allow(on, new, file)
    got = w.move(on, new)
    w.hand(w.file(got))
    ended = gone(w, on["desc"])
    [w.read(m) for m in second]
    return ended, max(map(len, w.count.values()), default=0), w.shows()


def words(lines, T, seed, drop):
    """One machine is read in the life of each committee, T in all. After one more move the network gives approvals with the signing keys that it has read."""
    w = Epochs(Net(seed, drop))
    on = w.make(w.name(lines, T, 0))
    for k, m in enumerate(lines[:T]):
        file, new = w.file(on), (w.read(m), w.name(lines, T, k + 1))[1]
        w.allow(on, new, file)
        on = w.move(on, new)
        w.hand(w.file(on))
    body = dict(desc=dh(on["desc"]), tr=tr(on["pub"]), form=0, ctx=b"c", msg=b"m", set=[])
    for m, sk in w.words_of.items():
        chan, n = w.op[m].host.hello()
        w.op[m].host.approve_message(sig=(n, w.net.sign(sk, "word", m, chan, n, "sign", *body.values())), **body)
    return max(map(len, w.count.values())), bool(w.forged(on, w.sign(on, M(b"m"), S=range(1, T + 1)), b"m"))


if __name__ == "__main__":
    bad = 0
    for lines, T, first, second in (("abc", 3, "a", "b"), ("abcde", 3, "a", "b"), ("abcdefg", 5, "ab", "c"), ("abcdefghij", 7, "abc", "d")):
        f = (T - 1) // 2
        rows = (("a lasting link key", first, second, [RULE, HAND], True), (RULE, first, second, [HAND], False), ("a lasting link key and " + HAND, first, second, [RULE], False),
                ("a lasting link key, no read before the move", "", (first + second)[:f], [RULE, HAND], False), ("a lasting link key, no read after it", first, "", [RULE, HAND], False))
        for text, a, b, drop, want in rows:
            out = [play(lines, T, a, b, s, drop) for s in range(5)]
            ok = all(e and c <= f and k == want for e, c, k in out)
            bad += not ok
            print("ok  " if ok else "FAIL", "%d of %d, f = %d, %s: %d reads before and %d after the move, at most %d in one committee; the move ends in %d of 5, the key shows in %d of 5"
                  % (T, len(lines), f, text, len(a), len(b), max(c for _, c, _ in out), sum(e for e, _, _ in out), sum(k for _, _, k in out)))
    for lines, T in (("abc", 3), ("abcdefg", 5)):
        for text, drop, want in (("signing keys of words on the machine", [OFF], True), (OFF, [], False)):
            out = [words(lines, T, s, drop) for s in range(5)]
            ok = all(c <= 1 and k == want for c, k in out)
            bad += not ok
            print("ok  " if ok else "FAIL", "%d of %d, %s: one read in each of %d committees; a forgery in %d of 5" % (T, len(lines), text, T, sum(k for _, k in out)))
    sys.exit(1 if bad else 0)
