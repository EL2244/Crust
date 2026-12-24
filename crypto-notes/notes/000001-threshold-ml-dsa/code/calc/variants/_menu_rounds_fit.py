"""The search that found the rows with widths of their own in _menu_rounds.py, which are priced only.
Run: python3 _menu_rounds_fit.py ROW:ROUNDS ...   (about ten minutes for each, and half an hour for a row on a grid)"""
from menu_rounds_rows import *


def settled(r, count=20000):
    for _ in range(2):
        r = sized.padded(menu.keyed(r, count))
    r = r._replace(slack=10 ** 6 * least(100, 4294, lambda x: miss(r, x * 10 ** 6)[0] <= -90.35 - log2(r.units)))
    return menu.barred(sized.levelled(r, r.opt.mu))


def counted(r):
    """The row with the bytes of a grid that meets the leaf condition at its own widths, and the counts of this grid. The condition on the tries of a host is not tested."""
    cells = () if r.opt.noise is None else gridded.counted(r)[0]
    return (lift(r, cells=gridded.row_bytes(cells)) if cells else r), cells


def search(no, rounds):
    base, seen, cells = TWINS[no], {}, {}
    def at(d):
        if d not in seen:
            y = base._replace(dev1=d[0], dev2=d[1], dev0=d[2])
            f = sqrt(menu.mean_gamma(y) / menu.mean_gamma(base))
            y, cells[d] = counted(settled(y._replace(b5=round(base.b5 * f), m1=round(base.m1 * f))))
            ks = [y._replace(k=k) for k in {max(2, round(base.k * exp((y.level - base.level) / 1000) * g)) for g in (0.8, 1, 1.25)}]
            seen[d] = min((sum(blend(sweep(x, True, FULL._replace(nodes=(2,)), links=(4,), step=0.25), rounds)["cost"]), x) for x in ks if sized.padded(x).d0 <= x.d0)
            print("  ", d, "%.0f" % (seen[d][0] / 1e3), seen[d][1].level, seen[d][1].k, cells[d], flush=True)
        return seen[d]
    d = base.dev1, base.dev2, base.dev0
    while True:
        near = [(d[0] + a * 5000, d[1] + b * 1000, d[2] + c * 5000) for a, b, c in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (0, 0, -1), (-1, 0, 0), (0, -1, 0))]
        best_ = min(near, key=lambda x: at(x)[0])
        if best_ == d:
            return settled(at(d)[1], 60000), cells[d]
        d = best_


if __name__ == "__main__":
    for word in sys.argv[1:]:
        no, rounds = word.split(":")
        r, cells = search(int(no), float(rounds))
        print("    (%s, %s, %r, %r)," % (no, rounds, tuple(int(y) for y in r[5:17]), cells), flush=True)
