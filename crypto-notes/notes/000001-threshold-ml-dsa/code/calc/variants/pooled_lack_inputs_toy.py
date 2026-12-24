"""A toy on messages for the rows of the plain rule that no crate runs: a file for each pool and a dealt key on small groups.

Run: python3 pooled_lack_inputs_toy.py   (about three minutes)
Each play fails under all rules and works with the rule of its row dropped. A judge outside the parties reads the key, the rests and the sums of the desk.
"""
import sys

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _inputs_kit import Net, controls
from _pooled_lack_inputs import *

good, count = [], dict(nonces=0, over=0, signed=0, valid=0, other=0, passed=0)


def check(name, holds):
    good.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def make(seed, drop):
    n = Net(seed, drop)
    n.desk, n.nonce, n.opened = Desk(n), {}, {}
    return n


def short_file(rng):
    """Eight offsets with one small entry each."""
    x = np.zeros((8, 256, 3), np.uint8)
    x[np.arange(8), rng.integers(0, 256, 8), 0] = rng.integers(1, 128, 8)
    return x.tobytes()


class Group:
    """A deal, and the coordinator with the cheaters."""

    def __init__(g, net, corrupt=(1, 2), rows=(1,), sets=(), change=None):
        g.net, g.dealer = net, Dealer(net, "dealer")
        g.all = [Signer(net, i, i in corrupt) for i in range(N)]
        try:
            strings = g.dealer.deal({n: dict(LINES[n], **(change or {})) for n in rows}, list(sets))
        except Refused as e:
            net.refused.append(("dealer", "deal", e.args[0]))
            strings = None
        g.held = strings is not None and None not in [p.take(**x) for p, x in zip(g.all, strings)]

    def ask(g, name, **msg):
        out = [getattr(g.all[i], name)(**msg) for i in g.S]
        return None if any(x is None for x in out) else out

    def pool(g, S=(0, 1, 2), row=1, nonces=12, file=None, late=None):
        g.S, g.file = S, file or short_file(g.net.rng)
        if not g.held or (x := g.ask("start", row=row, S=S, count=nonces, file=g.file)) is None:
            return False
        listed = g.ask("list", nonces=x)
        secrets = g.ask("open", listed=listed)
        if g.ask("toss", secrets=secrets, **({"file": late(secrets)} if late else {})) is None:
            return False
        g.id, g.pk, g.line = g.all[S[0]].id, g.dealer.pk, g.all[S[0]].line
        return g.ask("check") is not None

    def nonce(g, n, message=b"m", late=None, lie=False):
        """One nonce up to the answers. late names a file once the seeds are open, and lie reports 1 as the verdict."""
        for i in g.S:
            g.all[i].approved.add(message)
        sent = g.ask("commit", n=n)
        total = sum(x[0] for x in sent) % 2048
        seeds = g.ask("reveal", n=n, total=total, pledges=[x[1] for x in sent], message=message)
        g.cells = ((total - sum(g.all[i].pad(n, i, x) for i, x in zip(g.S, seeds))) % 2048).tobytes()
        g.mu = ML.message_rep(g.pk, message)
        g.used = late() if late else g.file
        if g.ask("steer", n=n, seeds=seeds, **({"file": g.used} if late else {})) is None or (g.id, n) not in g.net.desk.seen:
            return None
        g.seen = seen = g.net.desk.seen[g.id, n]
        g.z = g.ask("answer", n=n, k=seen["k"], b=1) if seen["k"] is not None and (seen["b"] or lie) else None
        g.c, g.seeds = g.all[g.S[0]].nonces[n]["c"], g.net.opened.get((g.id, n))
        return seen

    def modulus(g, rule): return SHORT if rule in g.net.drop else Q
    def lock(g, n, i): return ring(g.modulus("the lock in the ring of the shares"), "lock", g.id, n, i, g.seeds[g.S.index(i)])

    def combine(g, n):
        move, kept = rule(g.pk, g.used, g.mu, g.cells, len(g.S), g.line["L"])
        w1, ct, c = kept[g.seen["k"]]
        z = ML.centre(sum(g.z) - sum(g.lock(n, i) for i in g.S) + move)
        r = (image(g.pk, z % Q) - times(c, g.dealer.t1) * 2**13).reshape(-1) % Q
        hb, r0 = ML.high_bits(r), ML.centre(r, 2 * ML.G2)
        h, r0 = hb != w1, np.where(r - r0 == Q - 1, r0 - 1, r0)
        fits = (np.where(h, (hb + np.where(r0 > 0, 1, -1)) % 16, hb) == w1).all() and h.sum() <= 55 and abs(z).max() < ML.G1 - ML.BETA
        return ML.sig_encode(ct, z, h.reshape(6, 256)) if fits else None

    def bare(g, n, points):
        """The answer of party 0 less all that the cheaters know: their masks, and the part of its share that their shares give."""
        k, S, known = g.seen["k"], g.S, [g.all[x - 1].key for x in points]
        label, weight = H(g.seen["view"], k), lagrange([i + 1 for i in S])[0]
        part = sum(w * x["share"] % Q for w, x in zip(lagrange([0] + points, 1)[1:], known)) % Q
        masks = sum(ring(g.modulus("masks in the ring of the shares"), "mask", x["pairs"][0], label) for x in known if x["me"] in S)
        return (g.z[0] - masks - timesq(g.c[k], weight * part % Q)) % Q


def verify(pk, msg, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
        return True
    except InvalidSignature:
        return False


def honest(S, corrupt, sets):
    def play(net):
        g, signed = Group(net, corrupt, sets=sets), 0
        for _ in range(2):
            assert g.pool(S, nonces=20)
            for n in range(20):
                msg = b"m %d" % signed
                seen = g.nonce(n, msg)
                count["nonces"] += 1
                count["over"] += bool(seen and seen["over"])
                if seen and g.z and (sig := g.combine(n)):
                    signed += 1
                    count["signed"], count["valid"], count["other"] = count["signed"] + 1, count["valid"] + verify(g.pk, msg, sig), count["other"] + verify(g.pk, msg + b"x", sig)
        return signed > 4 and count["valid"] == count["signed"] and not count["other"]
    return play


def overflows(g, late=None):
    """The sum of the intervals passes the line on four or more of ten nonces."""
    return sum(bool((seen := g.nonce(n, late=late and (lambda: late(n)))) and seen["over"]) for n in range(10)) >= 4


def short_line(net):
    g = Group(net, change=dict(R=6.5))
    return g.pool() and overflows(g)


def ground_challenges(net):
    """With the seeds open, the coordinator tries 600 files and names the one under which the cheaters' part of the line is longest."""
    g = Group(net)
    assert g.pool()
    latent, gam = sum(net.desk.sealed[g.id, i][0] for i in (1, 2)), sum(net.desk.sealed[g.id, i][1] for i in (1, 2))

    def best(n):
        worth = lambda got: scores(g.line, np.array([x[2] for x in got[1]]), latent[n], gam)[1].sum() if got else 0
        return max((short_file(net.rng) for _ in range(600)), key=lambda f: worth(rule(g.pk, f, g.mu, g.cells, T, g.line["L"])))
    return overflows(g, best)


def ground_toss(net):
    """With the secrets open, the coordinator tries files until ten values of a cheater lie in the upper half."""
    g = Group(net)

    def best(secrets):
        me = g.all[1]
        for _ in range(2**14):
            f = net.rng.bytes(FILE)
            if ((me.index[0, :10] + shifts(H("toss", H(me.view, secrets), H(f)), 1, me.count)[0, :10]) % 2**BITS >= 2**(BITS - 1)).all():
                return f
    return g.pool(nonces=1, late=best) and (g.all[1].g[0, :10] > 0).all()


def parted(g, count, how=all):
    """Two honest parties hold equal views and unlike blocks, on each nonce or on some."""
    for n in range(count):
        g.nonce(n)
    pairs = [(g.all[0].nonces[n], g.all[1].nonces[n]) for n in range(count)]
    return how("c" in a and "c" in b and a["view"] == b["view"] and not np.array_equal(a["c"], b["c"]) for a, b in pairs)


def unlike_files(net):
    g = Group(net, corrupt=(2, 3))
    g.S, files = (0, 1, 2), [short_file(net.rng), short_file(net.rng)]
    x = [g.all[i].start(row=1, S=g.S, count=6, file=files[min(i, 1)]) for i in g.S]
    if g.ask("toss", secrets=g.ask("open", listed=g.ask("list", nonces=x))) is None or g.ask("check") is None:
        return False
    g.id, g.pk, g.line, g.file = g.all[2].id, g.dealer.pk, LINES[1], files[0]
    return parted(g, 6)


def other_tables(net):
    """The list holds lines at L = 1.9 and 1.8. The coordinator starts party 0 alone on the first, and then runs a pool on the second with the same file."""
    g, file = Group(net, corrupt=(2, 3), rows=(1, 3)), short_file(net.rng)
    return g.all[0].start(row=1, S=(0, 1, 2), count=10, file=file) is not None and g.pool(row=3, nonces=10, file=file) and parted(g, 10, any)


def other_file(net):
    """The coordinator starts party 0 alone on one file, and then runs a pool on another."""
    g = Group(net, corrupt=(2, 3))
    return g.all[0].start(row=1, S=(0, 1, 2), count=6, file=short_file(net.rng)) is not None and g.pool(nonces=6) and parted(g, 6, any)


def verdicts(rows, sets, row, S):
    """On twelve keys the coordinator reads the verdict on the rest of party 0 from its reply to a start. Both verdicts must occur."""
    def play(net):
        seen = []
        for _ in range(12):
            g = Group(net, rows=rows, sets=sets)
            true = design(rest(g.dealer.seeds, g.dealer.salt, 0, S), LINES[row]["m"])[1]
            seen.append((true, g.all[0].start(row=row, S=S, count=1, file=short_file(net.rng)) is not None))
        return all(a == b for a, b in seen) and len(set(seen)) == 2
    return play


def residues(S, corrupt, factor, by):
    """One release, times a small denominator, gives c s_1 modulo it at all 1,280 places."""
    def play(net):
        g = Group(net, corrupt)
        if not g.pool(S):
            return False
        n = next(n for n in range(12) if g.nonce(n) and g.seeds)
        x = ML.centre(by * (g.bare(n, [i + 1 for i in corrupt]) - g.lock(n, 0)))
        return ((x - factor * times(g.c[g.seen["k"]], g.dealer.s[:5])) % by == 0).all()
    return play


def refused_response(net):
    """After a false verdict the seeds stay shut. The answer is held against the refused response."""
    g = Group(net)
    while g.pool(nonces=40):
        for n in range(40):
            if (seen := g.nonce(n, lie=True)) and g.z and not seen["b"]:
                assert g.seeds is None
                true = net.nonce[g.id, n, 0][:5] + times(g.c[seen["k"]], g.dealer.s[:5])
                return np.corrcoef(((g.bare(n, [2, 3]) + SHORT) % Q).ravel(), true.ravel())[0, 1] > 0.14


ONE = [(0, 1, 2)]
TABLE = [
    ("whole line at the dealer, whole line at the holder", "a list with a shorter line: the intervals pass it", [short_line] * 2),
    ("the check of this file at the deal", "a listed rest that the dealer did not check: its verdict shows", [verdicts((2,), ONE, 2, (0, 1, 2))] * 2),
    ("listed row", "a row off the list: the verdict shows", [verdicts((1,), ONE, 2, (0, 1, 2))] * 2),
    ("listed set", "a set off the list: the verdict shows", [verdicts((2,), ONE, 2, (0, 1, 3)), verdicts((2,), ONE, 2, (0, 2, 3))]),
    ("size of the set", "a set of T - 1: c s_1 modulo 3", [residues((0, 1), (1, 2), 2, 3)] * 2),
    ("no file at the toss", "a file after the secrets: ten chosen bits of the toss", [ground_toss] * 2),
    ("no file at the rule", "a file after the seeds: the intervals pass the line", [ground_challenges] * 2),
    ("the digest in the task, the digest as a part of the toss", "unlike files: unlike blocks under equal views", [unlike_files] * 2),
    ("tables are filed under the row", "tables of another row: unlike blocks under equal views, on some of ten nonces", [other_tables] * 2),
    ("tables are filed under the digest", "tables of another file: the same, on some of six nonces", [other_file] * 2),
    ("masks in the ring of the shares", "masks modulo 2^20 - 3: c s_1 modulo 2", [residues((0, 1, 2), (2, 3), 3, 2)] * 2),
    ("the lock in the ring of the shares", "a lock modulo 2^20 - 3: a refused response shows through it", [refused_response] * 2),
]
IDLE = [
    ("whole line at the dealer", "the dealer's test of a line alone", [short_line]),
    ("whole line at the holder", "the holder's test of a line alone", [short_line]),
    ("verdict at Keys", "the verdict at Keys (no listed rest fails, so no play meets it)", [verdicts((2,), ONE, 2, (0, 1, 2))]),
    ("the digest in the task", "the digest in the task alone", [unlike_files]),
    ("the digest as a part of the toss", "the digest in the toss alone", [unlike_files]),
]

if __name__ == "__main__":
    controls(check, TABLE, IDLE, [honest((0, 1, 2), (), ()), honest((0, 1, 3), (3,), ()), honest((1, 2, 3), (1, 2), [(1, 2, 3)])], make)
    check("a stock verifier accepts %(valid)d of %(signed)d signatures from %(nonces)d nonces, and %(other)d on another message; %(over)d nonces pass the line" % count, count["over"] <= 3)
    g = Group(make(7, ()))
    g.pool(nonces=30, file=g.net.rng.bytes(FILE))
    runs = [(seen, g.z and g.combine(n)) for n in range(30) if (seen := g.nonce(n))]
    check("under a file of random bytes %d of 30 nonces pass, %d pass the line and %d sign" % (sum(a["b"] for a, _ in runs), sum(a["over"] for a, _ in runs), sum(bool(b) for _, b in runs)),
          sum(a["b"] for a, _ in runs) > 10 and sum(a["over"] for a, _ in runs) <= 1 and not any(b for _, b in runs))
    print("%d of %d checks hold" % (sum(good), len(good)))
    sys.exit(0 if all(good) else 1)
