"""Sizes and lies that tables_robust_toy.py, tables_robust_inputs.py and tables_robust_moves.py share."""
from functools import reduce

from _robust_lead import *

SIZES = {4: (1, 3, 5, 3, 1, 4, 4, 12), 7: (2, 5, 5, 3, 2, 5, 7, 12), 10: (3, 7, 5, 3, 2, 7, 9, 12), 13: (4, 9, 5, 3, 2, 8, 11, 12), 25: (8, 17, 5, 3, 4, 13, 19, 12), 50: (16, 34, 8, 4, 4, 25, 34, 13), 100: (33, 67, 8, 4, 8, 50, 67, 13)}
group = lambda N, seed, *drop, **k: Lead(N, *SIZES[N], seed, drop, key=1 + seed % 3, **k)
QUICK = "--quick" in sys.argv


# ---- lies of cheaters beside an honest coordinator
def flip(x, at=0, bit=1):
    x = np.array(x)
    x.reshape(-1)[at] ^= x.dtype.type(bit)
    return x


def part(step, i, fn): return lambda g: lambda st, j, x, v: x[:i] + (fn(g, j, x[i], v),) + x[i + 1:] if st == step and isinstance(x, tuple) else x
def whole(step, fn): return lambda g: lambda st, j, x, v: fn(g, j, x, v) if st == step and x is not None else x
def field(step, name, fn): return whole(step, lambda g, j, x, v: Box(**{**vars(x), name: fn(g, j, getattr(x, name), v)}) if getattr(x, name, None) is not None else x)
def both(*plays): return lambda g: (lambda fs: lambda st, j, x, v: reduce(lambda y, h: h(st, j, y, v), fs, x))([p(g) for p in plays])
def one(play): return lambda g: (lambda h: lambda st, j, x, v: h(st, j, x, v) if j == min(g.cheats & set(g.live())) else x)(play(g))
honest = lambda g, v: next(i for i, l in enumerate(v.S) if l not in g.cheats)
row = lambda g, j, x, v: flip(x, g.B * honest(g, v) + j)
rows = lambda g, j, x, v: x ^ raw(x.size, "junk", j, v.a.name).reshape(x.shape)
silent = lambda step: whole(step, lambda g, j, x, v: None)
other = lambda g, j, sub, label, pick=min: {l: H(k, "other") if l == pick(set(sub) - g.cheats) else k for l, k in sub.items()}


def keyed(use, claim, gate):
    """A cheater uses another subkey toward the highest honest party, so that its own gate is asked first. It opens the subkey, and signs its mark or the true one."""
    def play(g):
        g.gates = 0
        def lie(st, j, x, v):
            if st == "subkeys" and v[0] == use: return other(g, j, x, v, max)
            if st == "claim" and claim:
                m = g.KS.mark(j, v[0], v[1], H(g.KS.sub(j, *v), "other"))
                return m, g.KS.sign(j, v[0], v[1], m)
            g.gates += st == "gate"
            return gate if st == "gate" and gate != 1 else x
        return lie
    return play


def shift(g, v, slots=None, most=False):
    """For each bundle a polynomial of degree d_z with zeros at N - 2f honest holders, if d_z admits so many, or at d_z of them (most), members of S first."""
    if not hasattr(v, "shift"):
        hon = sorted((j for j in range(g.M) if j not in g.cheats), key=lambda j: j not in v.S)[:g.dz if most else min(g.M - 2 * g.f, g.dz)]
        free = g.dz + 1 - len(hon)
        w = qweights([g.qp[j] for j in hon] + g.qs[:free], g.qp)[:, len(hon):]
        v.shift = w @ (g.rng.integers(1, q, (free, 1280 // g.kz)) if slots is None else slots) % q
        assert all(v.shift[j].any() for j in g.cheats)      # the shift moves the point of each cheater
    return v.shift


concert = both(part("release", 2, lambda g, j, x, v: (x + shift(g, v)[j]) % q), whole("witness", lambda g, j, x, v: (x + shift(g, v)[j]) % q))
closest = both(part("release", 2, lambda g, j, x, v: (x + shift(g, v, most=True)[j]) % q), whole("witness", lambda g, j, x, v: (x + shift(g, v, most=True)[j]) % q))
audit = lambda name, fn: part("audit", 1, lambda g, j, x, b: {i: Box(**{**vars(y), name: fn(g, j, getattr(y, name))}) for i, y in x.items()})
votes = lambda step: whole(step, lambda g, j, x, v: {l: flip(m) if l % 2 else m for l, m in x.items()})
coin, lock = whole("list", lambda g, j, x, v: flip(x, j)), part("release", 0, row)
refusal = part("release", 3, lambda g, j, x, v: flip(x, j))
