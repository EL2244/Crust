"""All levers of proofs/glaze-menu.md on one row: the row classes, the search and the listed rows.
Run: python3 _glaze_menu_join.py MENU:SIZES[:MU[:COLUMNS[:CHANGES]]] ...   (the search that found the rows, about five minutes for each)
COLUMNS is a tuple of columns as in LISTED, whose widths the search keeps, or () for none. CHANGES are pairs such as rule=(24,16),shape=False for begin(). Both hold Python literals only."""
import _glaze_menu as menu
import _glaze_menu_sharing as sharing
import _glaze_menu_constants as constants
import _glaze_menu_host as host
import _glaze_menu_steer as steer
import _glaze_menu_engine as eng
import _glaze_menu_grid as gridded
from _glaze_menu import *
from _glaze_menu_constants import FINER, Con, Fine

constants.goal_f, _shaped = sized.goal_f, constants.shaped
constants.shaped = functools.cache(lambda fmt, v: max(_shaped(fmt, v), Fraction(ceil(4096 * 1200 ** 2 / v[1]), 4096)))
eng.wired.COMBS[60] = eng.wired.COMBS[64]
host.host_bytes, eng.counts = functools.cache(host.host_bytes), functools.cache(eng.counts)
samples.parts = functools.cache(samples.parts)
_programs = eng.programs
eng.programs = functools.cache(lambda n, c, e: _programs(n, c, e) + [(x, a, q, None, rounds) for x in ("tree", "line") if c == 60 for a, q, _, rounds in [constants.coin(n, c, x == "tree", True)] if q // 2 <= a])
eng.use()


class Both(namedtuple("Both", Menu._fields + ("con", "share", "leaves")), host.Hosted, Fine):
    __slots__ = ()


# format, h, tuning, steering, omega^2 from the row's own diagonal, a grid for 17 and 18 signers, and share and leaves of a host by size
KINDS = {"F": (F65, 9, "17+kept", (22, 14), True, False, {}),
         "G": (F65, 9, "17+kept", (22, 14), True, True, {17: (1.5, 18), 18: (1, 14)}),
         "H": (F65, 9, "mix+kept", (22, 14), True, True, {17: (1.5, 18), 18: (1, 14)}),
         "L": (F65, 9, "17+kept", (24, 16), True, True, {17: (1.5, 18)}),
         "K": (F87, 6, "17", (20, 12), True, False, {})}


def begin(kind, size, mu=MOST, no=0, **change):
    fmt, h, tune, rule, shape, grid_, hosts = (lambda x: [change.get(k, v) for k, v in zip(("fmt", "h", "tune", "rule", "shape", "grid", "hosts"), x)])(KINDS[kind])
    grid_ = grid_ and size <= 18
    r = start(no, fmt, size, h, tune, mu=mu, **(dict(noise=256, cells=round(352 * fmt.k * 0.9)) if grid_ else {}))
    r = steer.steered(r._replace(dev2=r.dev2 + (2500 if fmt == F65 else 2000)), *rule) if rule else r
    con = Con(shape=shape, **(FINER if size == 17 and fmt == F65 and change.get("finer", True) else {}))
    return Both(*r, con, *hosts[size]) if size in hosts else Fine(*r, con)


def search(kind, size, mu=MOST, **change):
    r = fit(begin(kind, size, mu, **change), combs=change.get("combs", (60, 128)))
    if r.opt.noise is None:
        return r, ()
    cells, _ = gridded.counted(r)
    return blocked(lift(r, cells=gridded.row_bytes(cells))), cells


def again(kind, size, mu, cols, **change):
    """The same search at given widths: comb, B, level, block and counts."""
    r = begin(kind, size, mu, **change)._replace(**dict(zip(Sized._fields[5:17], cols)))
    r = min((blocked(settle(r._replace(comb=c, d0=0, m1=round(r.m1 * f)))) for c in change.get("combs", (60, 128)) for f in ((1,) if c == 128 else (0.9, 1, 1.1))), key=menu.both)
    if r.opt.noise is None:
        return r, ()
    cells = min((gridded.counted(r._replace(no=i))[0] for i in (0, 1)), key=gridded.row_bytes)
    return blocked(lift(r, cells=gridded.row_bytes(cells))), cells


def made(no, kind, size, mu, cols, cells, **change):
    r = begin(kind, size, mu, no, **change)._replace(**dict(zip(Sized._fields[5:17], cols)))
    return lift(r, cells=gridded.row_bytes(cells)) if cells else r


# number, menu, size, mu, columns (deviations, B, m_1, slack, comb, D_0, level, chain, block, bar), counts of the grid
LISTED = [
    (451, "F", 17, 0.32, (125000, 33000, 60000, 13542, 182, 970000000, 60, 0, 4077, 17, 12, 902), ()),
    (452, "F", 18, 0.32, (122500, 32500, 60000, 10945, 135, 1650000000, 60, 0, 3386, 15, 6, 928), ()),
    (453, "F", 19, 0.32, (120000, 32000, 55000, 9707, 135, 1479000000, 60, 0, 3061, 15, 8, 954), ()),
    (454, "F", 20, 0.32, (120000, 31500, 55000, 8835, 104, 1360000000, 60, 0, 2845, 14, 4, 966), ()),
    (455, "F", 21, 0.32, (117500, 31500, 55000, 8173, 86, 1270000000, 60, 0, 2691, 13, 5, 970), ()),
    (456, "F", 23, 0.32, (120000, 31000, 60000, 7183, 72, 1139000000, 60, 0, 2457, 13, 4, 974), ()),
    (457, "F", 25, 0.32, (117500, 31000, 55000, 6543, 63, 1056000000, 60, 0, 2323, 12, 4, 980), ()),
    (461, "G", 17, 0.32, (125000, 33000, 60000, 13307, 228, 974000000, 60, 0, 3884, 17, 8, 902), (788, 813, 859, 982, 1227, 574)),
    (462, "G", 18, 0.32, (122500, 32000, 55000, 10998, 148, 1684000000, 60, 201, 3308, 15, 10, 948), (820, 859, 912, 1004, 1274, 644)),
    (463, "L", 17, 0.55, (125000, 33500, 60000, 13176, 204, 967000000, 60, 0, 3811, 17, 12, 910), (788, 813, 859, 935, 1196, 586)),
    (471, "H", 17, 0.32, (125000, 33000, 60000, 13519, 205, 986000000, 60, 0, 3945, 17, 9, 902), (788, 813, 859, 982, 1227, 574)),
    (472, "H", 18, 0.32, (122500, 32000, 55000, 10659, 160, 1637000000, 60, 201, 3206, 15, 9, 948), (820, 859, 912, 1004, 1274, 644)),
    (473, "H", 19, 0.32, (120000, 31500, 55000, 9295, 112, 1423000000, 60, 0, 2933, 14, 5, 966), ()),
    (474, "H", 20, 0.32, (117500, 31000, 60000, 8392, 86, 1300000000, 60, 0, 2714, 13, 5, 978), ()),
    (475, "H", 21, 0.32, (117500, 31500, 55000, 7582, 79, 1192000000, 60, 0, 2494, 13, 4, 970), ()),
    (476, "H", 23, 0.32, (120000, 31000, 60000, 6599, 63, 1063000000, 60, 0, 2258, 12, 4, 974), ()),
    (477, "H", 25, 0.32, (112500, 30000, 55000, 6211, 50, 1013000000, 60, 0, 2205, 12, 3, 1000), ()),
    (481, "K", 17, 0.32, (102500, 27000, 50000, 5248, 62, 893000000, 128, 142, 1604, 10, 3, 1004), ()),
    (482, "K", 18, 0.32, (105000, 27000, 50000, 4104, 53, 760000000, 128, 100, 1274, 9, 2, 1004), ()),
    (483, "K", 19, 0.32, (100000, 26000, 50000, 3815, 47, 729000000, 60, 118, 1207, 9, 2, 1014), ()),
    (484, "K", 20, 0.32, (97500, 26000, 50000, 3458, 32, 692000000, 60, 102, 1117, 9, 2, 1014), ()),
    (485, "K", 21, 0.32, (97500, 26000, 50000, 3181, 26, 665000000, 60, 91, 1048, 9, 2, 1014), ()),
    (486, "K", 23, 0.32, (97500, 25500, 50000, 2804, 25, 631000000, 60, 77, 961, 8, 2, 1016), ()),
    (487, "K", 25, 0.32, (97500, 25500, 55000, 2485, 20, 604000000, 60, 67, 883, 8, 2, 1016), ()),
]
JOINED = {"F": (451, 452, 453, 454, 455, 456, 457), "G": (461, 462, 453, 454, 455, 456, 457), "L": (463, 462, 453, 454, 455, 456, 457), "H": tuple(range(471, 478)), "K": tuple(range(481, 488))}
# steps toward row 461 and past it, priced and listed in no menu: name, then as above with the changes of begin()
STEPS = [
    ("and sums", "F", 17, 0.32, (127500, 31000, 55000, 14230, 217, 2111000000, 64, 0, 4308, 18, 14, 836), (), dict(rule=None, shape=False, finer=False)),
    ("and steering", "F", 17, 0.32, (127500, 33000, 60000, 13588, 206, 2020000000, 64, 0, 4117, 18, 10, 894), (), dict(shape=False, finer=False)),
    ("451 on a grid", "G", 17, 0.32, (125000, 33000, 60000, 13442, 186, 965000000, 60, 0, 4045, 17, 9, 902), (788, 829, 879, 982, 1227, 584), dict(hosts={})),
    ("461 at (24; 16)", "G", 17, 0.32, (125000, 33500, 60000, 13176, 207, 967000000, 60, 0, 3847, 17, 10, 910), (788, 813, 859, 935, 1196, 586), dict(rule=(24, 16))),
    ("461 at (20; 12)", "G", 17, 0.32, (125000, 33000, 60000, 13307, 228, 974000000, 60, 0, 3884, 17, 9, 852), (788, 813, 859, 982, 1227, 574), dict(rule=(20, 12))),
    ("461 at mu = 0.55", "G", 17, 0.55, (125000, 33000, 60000, 13307, 205, 974000000, 60, 0, 3848, 17, 8, 902), (788, 813, 859, 982, 1227, 574), {}),
    ("451 at mu = 0.55", "F", 17, 0.55, (125000, 33000, 60000, 13542, 202, 971000000, 60, 0, 4035, 17, 9, 902), (), {}),
]
wide = lambda r: cells_of(r, first=(16, 18, 22, 26, 35), later=(7.5, 10, 14))
text = lambda x: "%s | %s | %s" % ("; ".join(map(show, x["again"])), show(x["sure"][0]), "; ".join(map(show, x["often"])))

if __name__ == "__main__":
    import ast
    for word in sys.argv[1:]:
        parts = word.split(":", 4)
        kind, sizes, mu, cols, change = parts + ["0.32", "()", ""][len(parts) - 2:]
        cols, change = ast.literal_eval(cols), {k.arg: ast.literal_eval(k.value) for k in ast.parse("dict(%s)" % change, mode="eval").body.keywords}
        for s in map(int, sizes.split(",")):
            r, cells = again(kind, s, float(mu), cols, **change) if cols else search(kind, s, float(mu), **change)
            print("    (%r, %d, %g, %r, %r, %r),  # %s" % (kind, s, r.opt.mu, tuple(int(y) for y in r[5:17]), tuple(cells), change, text(wide(r))), flush=True)
