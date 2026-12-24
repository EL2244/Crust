"""The search of rime_earned_costs.py at any pair of widths, price and loss."""
import _rime_earned as RE
import rime_earned_costs as EC


def row(pr, P, L, T, N, how):
    fm = 87 if P > 215 else 65
    k = dict(ratio=1.25, check="none" if how[0] in "ng" else "sample")
    if N > T:
        m0, piece = EC.SHARE[T, N]
        k.update(m0=m0, wide=EC.comb(N, T - 1)*(piece + 1/(12*pr[1]**2)) if piece else 320)
    if how[0] == "g": k.update(m0=EC.GROUPS[T, N, int(how[-1])], wide=320)
    k.update(dict(filters=RE.FILTERS[1:4], admit=(.96,)) if k["check"] == "none" else dict(n=10**8 if fm == 87 else 10**9, filters=RE.FILTERS[:2], admit=(.987,)))
    r = RE.price(fm, T, N, 44, ((tuple(pr), L),), P, **k)
    return RE.price(fm, T, N, 44, ((tuple(r["pair"]), r["L"]),), P, **dict(k, filters=[tuple(r["filt"])], only=tuple(r[x] for x in ("s1", "sa", "sb", "sr", "m")), fine=r["chi"]))


def name(j): return "%g|%g|%g|%g|%d|%d|%s" % (*j[0], *j[1:])
def one(j): return name(j), {k: float("%.6g" % v) if isinstance(v, float) else v for k, v in row(*j).items() if k not in ("tot", "sv")}
