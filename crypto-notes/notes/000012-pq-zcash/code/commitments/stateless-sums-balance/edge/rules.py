"""Each binding of the edge switched off and on, at the smaller row of degree 2,048: wins in 10 runs.
A run has fresh keys; the tests on widths and on the setup matrix ask up to 32 sessions."""
from edge import *

ROW, RUNS, SESSIONS = 'smaller-2048', 10, 32


def partner(pp, run):
    return Public(pp, pp.uniform((1, 1), 'partner', run))


def twice(omit, run, **change):
    """One seed and nonce under two parameter sets."""
    p0, p1 = Params(ROW, omit), Params(ROW, omit, **change)
    return p0, p1, Key(p0, run, 0), Key(p1, run, 0), partner(p0, run)


def encoding(omit, run, r):
    """The second encoding shifts the list by one place; equal pads leave the encoding of r at j < 63."""
    p0, p1, k0, k1, pk = twice(omit, run, shift=1)
    y = (p1.unpack(edge(k1, pk, 0, r)[0])[2] - p0.unpack(edge(k0, pk, 0, r)[0])[2]).reshape(-1, 64) % p0.q
    y[:, 63] = 2 * y[:, 62] % p0.q
    return p0.dec(y) == r


def widths(omit, run, r):
    """Sampler widths 1% apart; a win is a second short preimage of one target."""
    p0, p1, k0, k1, pk = twice(omit, run, scale=1.01)
    for sid in range(SESSIONS):
        w = (p0.unpack(edge(k0, pk, sid, r)[0])[0] - p1.unpack(edge(k1, pk, sid, r)[0])[0])[0]
        if w.any() and abs(p0.centre(p0.mul(k0.pk.f, w))).max() < 4 * p0.P:
            return True
    return False


def setup(omit, run, r):
    """Two setup matrices; equal perturbations give x2 - x2' = T2 (z - z'). A win is the trapdoor."""
    p0, p1, k0, k1, pk = twice(omit, run, setup=1)
    for sid in range(SESSIONS):
        w = p0.fft(p0.unpack(edge(k0, pk, sid, r)[0])[0] - p1.unpack(edge(k1, pk, sid, r)[0])[0])[0]
        t2 = np.rint(p0.ifft(w[0] / w[1])).astype(np.int64)[None]
        t1 = -k0.pk.B1[0] - p0.mul(p0.fa, t2)
        t1[0, 0] += p0.P
        if (np.vstack([p0.centre(t1), t2]) == k0.T[:, 0]).all():
            return True
    return False


def second_digest(omit, run, r):
    """a answers b; b answers only a malformed key, which shows its s. A win is the input of a."""
    pp = Params(ROW, omit)
    a, b = Key(pp, run, 0), Key(pp, run, 1)
    sg, c = sign(0, a.pk.dig, b.pk.dig), 2 ** 16
    while True:
        B1 = np.zeros((1, 1, pp.d), dtype=np.int64)
        B1[0, 0, 0] = c
        bad = Public(pp, B1)
        if sign(0, b.pk.dig, bad.dig) == -sg:
            break
        c += 1
    wa, da, ya = pp.unpack(edge(a, b.pk, 0, r)[0])
    wb, db, _ = pp.unpack(edge(b, bad, 0, 0)[0])
    sb = np.rint(pp.centre(db[1:]) / c).astype(np.int64)
    ba = (pp.target(0, a.pk.dig, b.pk.dig) - pp.mul(a.pk.f, wa[0])) % pp.q
    return pp.dec((ya - sg * (pp.dot(ba, sb, 'tjd,jd->td') + pp.dot(da, wb, 'jd,tjd->td'))) % pp.q) == r


def refuses(f, *args):
    try:
        f(*args)
    except ValueError:
        return True
    return False


for name, test in (('encoding', encoding), ('widths', widths), ('setup', setup), ('partner', second_digest)):
    wins = [sum(test(omit, run, int(words(1, name, run)[0])) for run in range(RUNS)) for omit in ((name,), ())]
    print('%-8s off %d of %d, on %d of %d' % (name, wins[0], RUNS, wins[1], RUNS), flush=True)

pp = Params(ROW)
a, b = Key(pp, 0, 0), Key(pp, 0, 1)
m = edge(a, b.pk, 0, 1)[0]
print('refused: own key', refuses(edge, a, a.pk, 0, 1),
      '; keys out of range', refuses(Public, pp, b.pk.B1 + pp.q), refuses(Public, pp, b.pk.B1 - pp.q),
      '; messages a byte longer and shorter', refuses(pp.unpack, m + b'0'), refuses(pp.unpack, m[:-1]))
