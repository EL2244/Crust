"""The model behind the prices of proofs/lower-bounds/memory-rules.md: B from the key check at one pair of widths, scaled, one block at a time, and no ledger, lane or slot."""
import _glaze_sized as gs
from _memory_rules import *
from math import exp, log, log2, prod

failed, T, N, M, Q, SETS = [], 17, 25, 9, 2.0 ** 44, C(25, 17)
seen = lambda r: (float(r.variances[0]), float(r.variances[1]) + 4092 ** 2 / 12)  # the noise of a look, where a coalition sees cells of the image only


def check(good, text):
    failed.extend([] if good else [text])
    print(("ok    " if good else "FAIL  ") + text, flush=True)


class Fit(gs.Sized):
    """A row whose field rho holds the widths of a rest."""
    __slots__ = ()
    rest = 1.0


@cache
def scale(rho, signers):
    r = gs.Sized(0, gs.F65, T, N, signers, 130000, 30000, 55000, 0, 150, 0, 64, 0, 0, 0, 8, 0, 0, rho, 0, 44.0, 1)
    mean = sum(a * w for a, w in gs.gamma_weights(r))
    a = gs.keyed(r._replace(b5=round(1e5 * sqrt(1.45 * 49 * mean))), 20000)
    return a.big_b ** 2 * (1 - float(a.omega2)) / (1 + a.wide) / mean, r.rest


@cache
def level(signers, lq, most, j):
    """Level and chain at the point j of a grid of values of B."""
    r = Fit(0, gs.F65, T, N, signers, 130000, 30000, 55000, round(3000 * 1.08 ** j), 150, 0, 64, 0, 0, 0, 8, 0, 0, (1, 1), 0, lq, 1)
    return gs.levelled(gs.slacked(r._replace(m1=round(r.b5 / 1e5 * (2 * log(r.most / most)) ** 0.8 / sqrt(signers) * 215))), most)


def fit(rho, factors, units, signers=T, most=0.32, pool=None):
    """The cheapest row for these factors of the two parts and this count of attempts at the least number of honest signers, on blocks of the mean count for a pass, one at a time."""
    base = Fit(0, gs.F65, T, N, signers, 130000, 30000, 55000, 0, 150, 0, 64, 0, 0, 0, 8, 0, 0, tuple(w * sqrt(f) for w, f in zip(rho, factors)), 0, log2(units / M), 1)
    big = lambda r: sqrt(scale(rho, signers)[0] * sum(a * w for a, w in gs.gamma_weights(r)) / (1 - float(r.omega2)) * 1.0008)
    table = [level(signers, base.lq, most, round(log(big(base) / 0.03) / log(1.08)) + j) for j in range(-1, 3)]
    grid = [y.b5 / 1e5 for y in table]
    found = []
    for d1, d2, d0 in ((a, b, c) for a in range(112500, 140001, 2500) for b in range(26000, 32501, 500) for c in (50000, 55000, 60000)):
        r = base._replace(dev1=d1, dev2=d2, dev0=d0)
        if grid[0] <= big(r) <= grid[-1] and r.omega2 < 0.096:
            r = r._replace(b5=round(1e5 * big(r)), level=float(np.interp(big(r), grid, [y.level for y in table])), chain=round(float(np.interp(big(r), grid, [y.chain for y in table]))))
            p = gs.hints(gs.F65, gs.RULE, d2, d0) * prod(gs.boxes(gs.F65, d1))
            found.append((1.55 * exp(r.level / 1000) * (3.1 + 0.085 * r.chain) / p ** 0.8 + 30 / p, r))
    priced = [(x["sent"], x, r) for _, r in sorted(found, key=lambda y: y[0])[:30] for k in [max(2, round(1.03 * exp(r.level / 1000)))]
              for x in [gs.price(r, k, 1, size=pool and pool // k * k)]]
    return min(priced, key=lambda y: y[0])[1:]


def settled(rho, looks, units, h=M, least=seeds, **more):
    """Factors and row that agree: looks(D) gives the releases on one set of each level, for D attempts a release."""
    factors, spare = (2.3, 2.3), 0.99 if least is seeds else 1.0
    for _ in range(4):
        x, r = fit(rho, factors, units, **more)
        lam = [sets_with(T, N) * looks(x["attempts"] / x["calls"]) * 49 * (w / 1000) ** 2 / float(v) / levels(T, N) / spare for w, v in zip(rho, r.variances if least is seeds else seen(r))]
        factors = tuple((least(T, N, h, y) if least is seeds else least(T, N, y))[0] / spare for y in lam)
    x, r = fit(rho, factors, units, **more)
    return x, r, factors, looks(x["attempts"] / x["calls"])


line = lambda x, r: "%s | level %.2f, %.0f attempts, %.0f a release" % (gs.show(x), r.level / 1000, x["attempts"], x["attempts"] / x["calls"])
