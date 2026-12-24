"""usage: values.py SCRIPT [main]

Most terms of a bound are too small to move a printed figure. This program makes a change to any of
them visible. It evaluates a script's formulas at a handful of points and prints, for each formula,
log2 of its first value and a hash of all its values to 400 digits. With main, it runs the script
and adds a hash of the unrounded figures.
"""

import hashlib
import importlib
import sys
from itertools import product

from mpmath import mp, mpf, nstr

from parameters import SETS, TWO, lg, threshold

SOME = [p for p in SETS if p.name in ("128s", "192f", "256s", "EM-128f", "EM-192s", "EM-256f")]
POINTS = [(TWO**q, TWO**qs) for q, qs in ((3, 0), (40, 1), (20, 41), (60, 64))]


def pin(name, values, digits=400):
    values = [mpf(x) for x in values]
    digest = hashlib.sha256(" ".join(nstr(x, digits) for x in values).encode()).hexdigest()
    print(f"{name:52}{lg(values[0]) if values[0] > 0 else 0:9.2f} {digest[:16]}")


def at_points(name, f, points=POINTS):
    pin(name, [f(p, q, qs) for p in SOME for q, qs in points])


def parameters(m):
    for field in vars(SETS[0]):
        if field not in ("name", "d"):
            pin(field, [getattr(p, field) for p in SETS])
    pin("d", [d for p in SETS for d in p.d])
    pin("blocks", [m.blocks(bits) for bits in (129, 128, 127, 0)])
    pin("threshold", [m.threshold(lambda t: t, TWO**s, start) or 0 for s in (7, 299.5, 400) for start in (0, 7)])


def paper(m):
    for tex_file, label in (("rom.tex", "tab:ours"), ("spec-issues.tex", "tab:specbounds"), ("checks.tex", "tab:params")):
        print(m.by_set(tex_file, label))
    print(m.summary(), m.summary(lean=True))
    for computed, printed in (({1: "a"}, {1: "b"}), ({1: "b"}, {1: "a"}), ({1: "a"}, {}), ({}, {1: "a"})):
        try:
            m.compare("of this test", computed, printed)
        except SystemExit as stop:
            print(stop)


def rom(m):
    # The later points reach the branches for many key tests.
    near = lambda p: [(TWO ** (p.lam - e), TWO) for e in (7, 4.5, 4, 3.1, 3, 2.9, 2)]
    for f, key, hiding in product((m.bound, m.strong_bound), ("A0", "A1"), ("A2*", "A2", "PRP")):
        values = [f(p, t, qs, key, hiding) for p in SOME for t, qs in POINTS + near(p)]
        pin(f"{f.__name__} {key} {hiding}", values)
    pin("small_terms", [x for p in SOME for x in m.small_terms(p, TWO**64)])


def qrom(m):
    options = [{}, {"test_cost": 3}, {"a3": m.a3_proven}, {"guess": TWO**-8}]
    options += [{name: True} for name in ("prp", "strong", "extended", "at_once", "oracles")]
    options += [{"prp": True, "database": True}]
    for mode, more in product(m.MODES + ("secret",), options):
        name = f"theorem {mode} {' '.join(more)}"
        at_points(name, lambda p, q, qs: m.theorem(p, q, qs, mode, **more))
    for mode in m.MODES + ("secret",):
        at_points(f"bound {mode}", lambda p, q, qs: m.bound(p, q, qs, mode), POINTS + [(TWO**70, TWO**64)])
    for charged in (True, False):
        at_points(f"specification {charged}", lambda p, q, qs: m.specification(p, q, qs, charged))
    points = POINTS + [(TWO**200, TWO), (1, TWO**40), (1, 1), (1, 2)]
    at_points("a3_proven", lambda p, q, qs: m.a3_proven(p, q, qs * p.W), points)
    at_points("a4", lambda p, q, qs: m.a4(p, q, qs * p.W, qs, p.L), points)
    at_points("sharing", lambda p, q, qs: sum(m.sharing(p, qs)), points)
    pin("sponge_calls", [m.sponge_calls(p) for p in SETS if p.lam == 128])


def specification(m):
    points = POINTS + [(TWO**300, TWO)]
    for charged in (False, True):
        at_points(f"rom {charged}", lambda p, t, qs: m.rom(p, t, qs, charged), points)
    for more in ({}, {"tests": 3}, *({name: True} for name in ("charged", "repaired", "by_iv", "joint"))):
        at_points(f"qrom {' '.join(more)}", lambda p, t, qs: m.qrom(p, t, qs, **more), points)
    at_points("rho_cma_exponent", lambda p, t, qs: m.rho_cma_exponent(p, qs))


def multi_user(m):
    for f in (m.signatures, m.queries):
        pin(f.__name__, [f(p, a) for p in SETS for a in (20, 64)])
    pin("separation", [x for p in SETS for x in m.separation(p)])
    pin("forced_loss", [m.forced_loss(p, 64, T) for p in SOME for T in (3, 2**200)])
    at_points("attack_error", lambda p, q, qs: m.attack_error(p, 3, qs))
    pin("no_counter", [m.no_counter()])
    pin("repetitions", [m.repetitions(p, 2**k) for p in SOME for k in range(0, 50, 2)])
    pin("stale_calls", [m.stale_calls(lam, TWO**e) for lam in (2, 128) for e in range(5, -40, -4)])
    m.threshold = lambda f, level, start: pin(f"{f.__name__} from {start}", [f(TWO**e) for e in (0, 64, 133, 140)])
    for p in SOME:
        m.random_iv_levels(p)


def lean_rows(m):
    for game, mode, strong in product(("rand", "det", "once"), ("tree", "mu", "prp"), (False, True)):
        a = [TWO**-e for e in (70, 90, 100, 110, 120)]
        at_points(f"bound {game} {mode} {strong}", lambda p, q, qs: m.bound(p, q, qs, game, mode, strong, *a))
    at_points("bound, large", lambda p, q, qs: m.bound(p, q, qs, "rand", "tree", False, 0, 1, 1, 1, 1))
    for i, game in product(range(4), ("rand", "det")):
        at_points(f"ideal {game} {i}", lambda p, q, qs: m.ideal(p, q, qs, game)[i])
    at_points("assumed", lambda p, q, qs: m.assumed(p, {"lqs": 5}, 3, q))
    rows, calls = m.read_rows(), []
    print(*rows, sep="\n")
    # The arguments with which the rows evaluate the bound.
    m.bound = lambda p, q, qs, game, mode, *more: calls.extend((p.L, q, qs, ord(game[0]), ord(mode[0]), *more)) or 0
    for row, lam in product(rows, m.LEVELS):
        m.holds(row, lam, 7)
    m.ideal_level(rows[0], 128)
    pin("arguments", calls)


def ideal_cipher(m):
    m.row = lambda name, f, below, sets=SETS: pin(f"{name} < {[round(b, 1) for b in below]}", map(f, sets))
    m.span = lambda name, f: pin(name, map(f, SETS))
    figures = []
    m.lg = lambda x: figures.append(x) or lg(x)
    for part in (m.classical, m.quantum, m.heuristics, m.guessing):
        part()
    pin("other figures", figures)
    at_points("inj_a", lambda p, q, qs: m.inj_a(p, q))
    at_points("inj_b", lambda p, q, qs: m.inj_b(p, q, qs))


def whole(m):
    figures = []
    m.lg = lambda x: figures.append(x) or lg(x)
    m.threshold = lambda f, level, start=0: figures.extend((level, start, f(TWO**start))) or threshold(f, level, start)
    m.main()
    pin(f"{len(figures)} figures", figures, 60)


if __name__ == "__main__":
    script = importlib.import_module(sys.argv[1])
    if sys.argv[2:] == ["main"]:
        whole(script)
    else:
        mp.prec = 1500
        globals()[sys.argv[1]](script)
