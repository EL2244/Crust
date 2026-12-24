"""Graupel: one noise vector of the lock on two attempts gives the lock secret g_4, which opens later rejected responses.

Run: python3 randomness-graupel-lock.py   (about two minutes)
The parties are those of _graupel.py (specs/graupel.md on messages at its sizes, with an ideal evaluation). All signers
but the first are corrupt. They follow the steps, and the adversary reads their lock shares and pads. The source of
the honest signer gives its string again, and the coordinator sends the old task. The corrupt signers draw new openers,
so blocks, nonces, challenges and matrices of the second batch are new.
The base form draws noise and unlock string of R3 on the view. OnTask draws the noise on the task alone. Pooled draws
both on the task and shuffles the noise by the coordinator's bytes fb.
The other changes of the pooled form (coin root, the pools of the other values and all commitments to pools, guard
bits, the 24 values of the second lock) are left out, since the move reads none of them.
Controls: the base form under the same repeat; a new string; a later batch under another secret.
"""
from _graupel import *

MSG, EXTRA = b"approved", 24


class Bytes:
    def __init__(self, data):
        self.data = data

    def read(self, n):
        out, self.data = self.data[:n], self.data[n:]
        return out


def shuffle(fb, tid, j, i, n):
    """Signs and places of the shuffle: value s takes sign[s] times draw place[s]."""
    stream, place = G("ia-shuffle", fb, tid, j, i, "lock"), np.arange(n)
    sign = 1 - 2 * np.unpackbits(np.frombuffer(stream.read(-(-n // 8)), dtype=np.uint8), bitorder="little")[:n].astype(np.int64)
    for k in range(n - 1):
        l = k + int(uniform(stream, n - k, 1)[0])
        place[[k, l]] = place[[l, k]]
    return sign, place


class OnTask(Party):
    def lock_noise(self, j, view3, src, v):
        return self.draw("pool", j, self.b["tid"], "lock")


class Pooled(OnTask):
    fb = None  # from the request of P2

    def unlock(self, j, view3, src):
        return self.draw("unlock", j, self.b["tid"], NONE).read(32)

    def lock_noise(self, j, view3, src, v):
        """A value is 20 draws of 16 bytes, and the lowest bit of a draw is its sign."""
        n = lock_shape(len(self.b["S"]))[1] * len(self.b["S"]) + EXTRA
        sign, place = shuffle(self.fb, self.b["tid"], j, self.i, n)
        words = np.frombuffer(super().lock_noise(j, view3, src, v).read(320 * n), dtype=np.uint8).reshape(n, 20, 16)[place].copy()
        words[sign < 0, :, 0] ^= 1
        return Bytes(words.tobytes())


class Corrupt(Party):
    """Follows the steps, and keeps its lock share and its pad."""

    def lock_value(self, j, v):
        value, src = super().lock_value(j, v)
        self.b.setdefault("kept", {})[j] = value
        return value, src

    def pad(self, label, view, j, src, M, n, others=None):
        out = super().pad(label, view, j, src, M, n, others)
        if label == "pad-lock":
            self.b.setdefault("pads", {})[j] = out
        return out


class Batch:
    """One batch. The adversary holds co and the corrupt parties. Only truth() reads the honest side."""

    def __init__(self, deal, kind, string, name, blocks=1, fb=bytes(32)):
        self.deal, self.n, self.fb = deal, deal.T, fb
        app = Application()
        app.approve(Hash("key", deal.group), range(1, deal.T + 1), b"", MSG)
        self.parties = {1: deal.party(1, kind=kind, source=Source(string, stuck=True), application=app)}
        self.parties[1].fb = fb
        self.parties.update({i: deal.party(i, kind=Corrupt, source=Source(f"{name} {i}")) for i in range(2, deal.T + 1)})
        self.co = Coordinator(deal.group)
        self.cm = prepare(self.co, self.parties, blocks)[0][1]  # it returns if the string does
        self.y = {j: sum(p.b["att"][j]["y"] for p in self.parties.values()) for j in range(7 * blocks)}

    def run(self, j):
        """A session on attempt j with the true v. Gives the matrix B_4, the honest lock message with the exact corrupt
        shares and all pads added, whether the lock stayed shut, and the sums of R3. None if the pick fails."""
        co, corrupt = self.co, [p for i, p in self.parties.items() if i > 1]
        v, sent = session(co, self.parties, [j], MSG)
        if j not in v:
            return None
        bits, own = lock_shape(self.n)
        exact = sum(p.b["kept"][j] for p in corrupt) % Q
        y = (co.parts(j, sent[1])[0] + sum(p.b["pads"][j] for p in corrupt) + ((exact << 41) // Q).astype(float) / 2**30) % LOCK_MOD
        shut = np.abs(centred(y[own:], LOCK_MOD)).max() > 64
        B = lock_rows(EXACT.matrices(co.bid, j, co.picked[j][2], v[j], self.n)[4], 60, own * self.n)
        return dict(B=B, y=y, shut=shut, sums=co.sums(j, sent), v=v[j], pick=co.picked[j])

    def truth(self, j, run):
        """For the judge: the verdict of the test and the response."""
        cell = self.parties[2].b["block"][j // 7]["attempts"][j % 7]["cell"]
        cs = np.array([block.negmul(run["pick"][3], s) for s in self.deal.secret["s"][:5]])
        return block.accepts(run["v"], cell), centred(self.y[j].reshape(5, 256) + cs + samplers.offset(run["pick"][0]), q)


def equations(one, two, j, a, b, pooled):
    """Pairs the places that hold one draw and subtracts. Places of the honest string count only if it cancels."""
    n, own, tid = len(a["y"]), lock_shape(one.n)[1], Hash("task", one.co.task(one.co.a // 7, one.co.S))
    plain = np.ones(n, dtype=np.int64), np.arange(n)
    (s, p), (s2, p2) = (shuffle(x.fb, tid, j, 1, n + EXTRA) if pooled else plain for x in (one, two))
    at, at2 = np.argsort(p), np.argsort(p2)
    use = (at < n) & (at2 < n) & (((at >= own) & (at2 >= own)) | (pooled and one.fb == two.fb and one.cm == two.cm))
    at, at2 = at[use], at2[use]
    rows = s[at, None] * a["B"][at] * a["shut"] - s2[at2, None] * b["B"][at2] * b["shut"]
    return rows, np.rint((s[at] * a["y"][at] - s2[at2] * b["y"][at2]) * P / LOCK_MOD).astype(np.int64)


def solved(rows, values):
    """The secret, if all rows agree. Each system here has full rank and spare rows."""
    rank, agree, x = solve(rows, values, P)
    assert rank == 960 < len(rows)
    return centred(x, P) if agree else None


def pair(deal, kind, first, runs, string="stuck", fb=bytes(32), name="second"):
    """A further batch, run on attempts that the first one rejected until one is rejected again."""
    batches = (Batch(deal, kind, string, f"{name} {n}", fb=fb) for n in range(9))
    second, j, b = next((x, j, b) for x in batches for j in runs if runs[j]["shut"] for b in [x.run(j)] if b and b["shut"])
    assert not first.truth(j, runs[j])[0] and not second.truth(j, b)[0]
    rows, values = equations(first, second, j, runs[j], b, kind is Pooled)
    return len(rows), solved(rows, values)


def opened(batch, runs, g):
    """The coordinator takes B_4 g / P off the sum of the lock and unmasks the sum of z. It reads no state of a signer.
    The judge counts the attempts that the test rejects, and those among them whose true response comes out."""
    good = total = 0
    for j, r in runs.items():
        batch.co.picked = {j: r["pick"]}
        lock = r["sums"][0] - np.rint(LOCK_MOD * (r["B"] @ g % P) / P).astype(np.int64)
        z = batch.co.unmask(j, r["sums"][1], decode(lock % LOCK_MOD, batch.n))
        accepted, true = batch.truth(j, r)
        good, total = good + (not accepted and (z == true).all()), total + (not accepted)
    return good, total


def every(batch):
    return {j: r for j in range(batch.co.a) for r in [batch.run(j)] if r}


deal = Deal(17, 17, "lock, seventeen")
right = lambda x: x is not None and bool((x == deal.secret["g"][4]).all())
words = ("g_4", "no solution")
print("17 signers, 16 corrupt, one attempt that is rejected in both batches")
found = None
for kind, name in ((OnTask, "noise on the task, strings on the view"), (Pooled, "noise and string on the task"), (Party, "the base form")):
    first = Batch(deal, kind, "stuck", "first")
    runs = every(first)
    count, x = pair(deal, kind, first, runs)
    report("control" if kind is Party else "play", f"{name}, the string repeats: {count} equations", right(x), words)
    assert kind is not Party or x is None
    if kind is Pooled:
        found = x
        count, x = pair(deal, kind, first, runs, fb=bytes([1] * 32), name="third")
        report("play", f"the same under another shuffle: {count} equations", right(x), words)
        count, x = pair(deal, kind, first, runs, string="new", name="fourth")
        report("control", f"the same with a new string: {count} equations", x is not None, words)

for kind, name in ((Party, "the base form"), (Pooled, "the form with pools")):
    later = Batch(deal, kind, "sound", "later", fb=bytes([2] * 32))
    runs = every(later)
    good, total = opened(later, runs, found)
    report("play", f"a later batch of {name}, new string: g_4 opens {good} of {total} rejected responses to the coordinator", good == total > 0)
    good, total = opened(later, runs, np.roll(found, 1))
    report("control", f"the same under another secret: {good} of {total}", good > 0)

print("3 signers, 2 corrupt, all attempts of two batches of which at least one is rejected")
deal = Deal(3, 3, "lock, three")
for kind, name in ((OnTask, "noise on the task, strings on the view"), (Pooled, "noise and string on the task"), (Party, "the base form")):
    one, two = Batch(deal, kind, "stuck", "first", 2), Batch(deal, kind, "stuck", "second", 2)
    a, b = every(one), every(two)
    parts = [equations(one, two, j, a[j], b[j], kind is Pooled) for j in a if j in b and (a[j]["shut"] or b[j]["shut"])]
    rows, values = np.vstack([r for r, _ in parts]), np.concatenate([v for _, v in parts])
    x = solved(rows, values)
    report("control" if kind is Party else "play", f"{name}: {len(rows)} equations from {len(parts)} pairs of attempts", right(x), words)
    assert kind is not Party or x is None
