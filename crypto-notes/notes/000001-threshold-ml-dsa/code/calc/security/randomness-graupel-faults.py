"""A value fault in a decryption share of Graupel, as printed and with a loader in the pair-key form (security/randomness-faults.md: the rows on Graupel, and spare parties).

Run:  python3 randomness-graupel-faults.py   (about two minutes)

The parties are those of _graupel.py at full size, whose head says what is real and what is ideal. The key is 3 of 4. Parties 1 and 2 and the coordinator are corrupt.
The fault: in R3 an honest party forms its share on ct_z plus K times the signing-key row, while its pad and noise read the true ciphertext. It strikes in a series of sessions of one batch, each with a K that the adversary picks from the responses so far.
The loader adds a sharing of zero from the lasting pair keys to the share of the opening key at P3, on the task and the list of commitments, which holds the party's own fresh one. It stands against value faults alone, since the party keeps its share and keys.
"The key" means that the recovered s1 signs a message that nobody approved, for the verifier of the package cryptography.
"""
from multiprocessing import Pool

from _graupel import *

DEAL = Deal(3, 4, "faults")
R, ROW = DEAL.ring, DEAL.loaded.rows["signing-key"][0]
THREE, FOUR, BOUND = [1, 2, 3], [1, 2, 3, 4], 480000 / q
residues = lambda x: np.array([x % p for p in QS[:6]]).reshape(6, 1, 1)


def zero(i, keys, name):
    """The pads of party i toward these parties, in evaluation form."""
    pad = lambda o, k: np.array([uniform(s, p, R.n).reshape(R.c, 256) for s in [PRF(k, "zero", min(i, o), max(i, o), name)] for p in QS[:6]])
    return R.ev(sum((1 if i < o else -1) * pad(o, k) for o, k in keys.items()) % MODS)


class Member(Party):
    loader, least, K, struck = False, 0, 0, None

    def name(self):
        return Hash("load", self.b["tid"], self.b["cms"])

    def share(self, ct):
        b, S = self.b, self.b["S"]
        if "ok" not in b:
            if len(S) < self.least and self.i > 2:
                raise Refuse("the size of S, by the loader of party %d" % self.i)
            moved = R.mul(zero(self.i, {o: self.pair[o - 1] for o in S if o != self.i}, self.name()), residues(pow(lagrange(self.i, S), -1, Q))) if self.loader else 0
            b["ok"] = (self.ok + moved) % MODS
        if ct is self.struck:
            ct = add(ct, tuple(R.mul(h, residues(self.K)) for h in ROW))
        return share_of(R, b["ok"], lagrange(self.i, S), self.i == min(S), ct)

    def ct_z(self, c):
        self.struck = super().ct_z(c)
        return self.struck

    def unlock(self, *a):
        self.uk = super().unlock(*a)
        return self.uk


def fraction(x):
    """The first 1,280 values of an element in evaluation form, over Q."""
    return np.array([int(v) / Q for v in crt(R.co(x)[:, :5]).ravel()])


class Batch:
    def __init__(b, S, name, blocks=4, **form):
        b.S, b.co, b.free, b.form = S, Coordinator(DEAL.group), list(range(7 * blocks)), form
        b.p = {i: DEAL.party(i, kind=Member, source=Source("%s %d" % (name, i))) for i in S}
        [vars(p).update(form) for p in b.p.values()]
        prepare(b.co, b.p, blocks)

    def read(b, i, scale):
        """scale times the weighted share of party i on the signing-key row, over Q and modulo 1. Each opened response narrows it, and the next K is larger. Pads toward corrupt parties come off."""
        guess, width, used = np.zeros(1280), None, 0
        while width is None or width > 1 / (16 * q):
            K = 1 if width is None else int((0.5 - BOUND) / width)
            b.p[i].K, j = K * scale % Q, b.free.pop(0)
            _, sent = session(b.co, b.p, [j], b"approved %d" % j)
            b.p[i].K = 0
            if j in b.co.picked:
                lock, z = b.co.sums(j, sent)
                strings = decode(lock, len(b.S))
                if strings[0] == b.p[1].uk:
                    seen = (b.co.unmask(j, z, strings).ravel() / q - K * guess + 0.5) % 1 - 0.5
                    guess, width, used = guess + seen / K, BOUND / K, used + 1
        known = zero(i, {c: b.p[c].pair[i - 1] for c in (1, 2)}, b.p[1].name()) if b.form.get("loader") else 0 * ROW[1]
        return guess - fraction(R.mul(R.mul(ROW[1], known), residues(scale))), used


def key(S, read):
    """s1 from the first half of the row, the shares of corrupt parties under the weights of S, and what was read."""
    own = sum(R.mul(R.mul(ROW[1], DEAL.party(c).ok), residues(lagrange(c, S))) for c in (1, 2))
    s1 = centred(np.rint(q * ((fraction((ROW[0] + own) % MODS) + read) % 1)).astype(np.int64), q).reshape(5, 256)
    return forges(DEAL.pk, s1), int((s1 == DEAL.secret["s"][:5]).sum())


def one(S, **form):
    try:
        x, used = Batch(S, "one", **form).read(3, lagrange(3, THREE) * pow(lagrange(3, S), -1, Q))
    except Refuse as e:
        return False, "refused on %s" % e
    got, right = key(THREE, x)
    return got, "%d responses, %d of 1280 coefficients right" % (used, right)


def two(same, **form):
    first = Batch(FOUR, "first", 7, **form)
    (x, m), (y, n) = first.read(3, 1), (first if same else Batch(FOUR, "second", **form)).read(4, 1)
    got, right = key(FOUR, x + y)
    return got, "%d responses, %d of 1280 coefficients right" % (m + n, right)


def honest(**form):
    b = Batch(FOUR, "honest", 1, **form)
    _, sent = session(b.co, b.p, b.free, b"approved")
    good = sum(bool(s) and stock_accepts(DEAL.pk, b"approved", s) for s in (b.co.finish(j, sent) for j in b.co.picked))
    return good > 0, "%d signatures of 7 attempts" % good


ROWS = (("play", "no fault, with the loader", lambda: honest(loader=True), ("signs", "fails")),
        ("play", "as printed: faults at party 3 in a set of four", lambda: one(FOUR), None),
        ("control", "with the loader: the same", lambda: one(FOUR, loader=True), None),
        ("play", "with the loader: the coordinator names a set of T", lambda: one(THREE, loader=True), None),
        ("control", "with a loader that refuses fewer than T + 1: the same", lambda: one(THREE, loader=True, least=4), None),
        ("play", "with the loader: faults at parties 3 and 4 in one batch", lambda: two(True, loader=True), None),
        ("control", "with the loader: at party 3 in one batch and at party 4 in another", lambda: two(False, loader=True), None))


def run(n):
    return ROWS[n][2]()


if __name__ == "__main__":
    with Pool(4) as pool:
        for (kind, text, _, words), (got, remark) in zip(ROWS, pool.map(run, range(len(ROWS)), 1)):
            report(kind, text, got, [w + "; " + remark for w in words or ("the key", "no key")])
