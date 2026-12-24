"""Ideal parts for graupel_hosts_inputs.py: the built runs of Graupel as far as a host sees them, and a disk with faults.

The opening key is one linear form, and shares are points of forms. The engine of key generation, the tests of shares and signing are ideal calls.
A signature arises from releases on true shares and the true table, or from a view that fixes the key.
"""
from _inputs_kit import *

ZERO, TOP, STEP, CAP = bytes(32), 2 ** 64 - 1, 2 ** 32, 12


def ev(poly, x): return sum((c * x ** k for k, c in enumerate(poly)), Lin(0))
def com(d): return H("committee", d["T"], len(d["keys"]), d["order"], d["keys"])
def kid(gk): return H("key", gk)
def key_of(gk): return (gk["pk"], gk["th"])
def form(report): return b"\xff" + H("report", report)
def nobody(T): return H("committee", T, 0, 0, [])


def at(points, x):
    """The value at x of the polynomial through the points, a dict from places to forms."""
    out = Lin(0)
    for j, y in points.items():
        w = 1
        for k in points:
            if k != j:
                w = w * (x - k) * pow(j - k, -1, PRIME) % PRIME
        out = out + y * w
    return out


def weight(j, S): return at({k: Lin(int(k == j)) for k in S}, 0).c.get(0, 0)


class Crash(Exception):
    """A cut write."""


class World(Net):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.gsk, w.val, w.tab, w.eng, w.lists, w.rel, w.hosts, w.runs, w.wrote, w.early, w.relayed = {}, {}, {}, {}, {}, {}, [], {}, set(), {}, set()
        w.silent = set()      # operators that name and approve nothing
        w.timed = False       # the timers of honest hosts fire before each late read

    def key(w, own=False):
        sk, pk = w.pair("sig")
        w.gsk[pk], w.val[pk], w.tab[pk] = sk, Lin(7) if own else w.secret(1)[0], w.rng.bytes(40)
        if own:
            w.tell(sk)
        return pk

    def both(w, a, b, *label):
        """A value that needs two secrets."""
        out = flow(32, "both", a, b, label)
        w.rule((a, b), out)
        return out

    def mask(w, sid, d, j, a): w.eng.setdefault(sid, dict(d=d, a={}))["a"][j] = a

    def open(w, sid):
        """Rounds 0 to 23. Once all parties have joined, the key is made and opens less all masks."""
        e = w.eng.get(sid)
        if e and len(e["a"]) == len(e["d"]["keys"]):
            if "pk" not in e:
                e["pk"] = w.key()
            return w.show(dict(o=w.val[e["pk"]] - sum(e["a"].values(), Lin(0)), pk=e["pk"], table=w.tab[e["pk"]]))

    def listed(w, run, i, point): w.lists.setdefault(run, {})[i] = point

    def fits(w, run, d, pk, table):
        """K1 to K6, or R3 to R5: all parties have listed true points of this key."""
        p = w.lists.get(run, {})
        first = {i: p[i] for i in sorted(p)[:d["T"]]}
        return len(p) == len(d["keys"]) and w.tab.get(pk) == table and at(first, 0) == w.val[pk] and all(at(first, i) == y for i, y in p.items())

    def release(w, bid, i, point, table, m): w.rel.setdefault((bid, m), {})[i] = (point, table)

    def finish(w, bid, S, pk, m):
        r = w.rel.get((bid, m), {})
        if set(r) == set(S) and all(t == w.tab.get(pk) for _, t in r.values()) and at({i: y for i, (y, _) in r.items()}, 0) == w.val[pk]:
            return w.sign(w.gsk[pk], m)

    def read(w, *hosts):
        """The adversary reads disk and memory."""
        for h in hosts:
            w.show([list(h.disk.d.values()), h.disk.old, h.memory()])

    def shows(w, pk):
        """Whether the view fixes this key. Corrupt hosts are read, and other keys count as unknown."""
        w.read(*[h for h in w.hosts if h.corrupt])
        if w.gsk[pk] in w.close():
            return True
        mine, keep, var = list(w.val[pk].c), w.keyvars, w.var
        w.keyvars, w.var = mine, dict(var, **{})
        w.var.update({(b"other key", "", v): v for v in keep if v not in mine})
        out = w.fixes() > 0
        w.keyvars, w.var = keep, var
        return out

    def forge(w, pk, m): return w.sign(w.gsk[pk], m) if w.shows(pk) else w.rng.bytes(32)
    def holds(w, key, file): return key_of(file["report"]["gk"]) == tuple(key) and w.valid(key[0], file["sig"], form(file["report"]))


class Disk:
    """Entries with a check. A play can cut the next write of a kind (before, after, or torn at its tail or by a hole), let one read fail, or damage an entry so that each read fails. A reader of the disk sees the value of an entry that is damaged or torn at its tail."""

    def __init__(s, copies): s.d, s.old, s.cut, s.flaky, s.copies = {}, [], {}, set(), copies

    def write(s, a, v):
        how, v = s.cut.pop(a[0], None), wire(v)
        if how == "before":
            raise Crash
        if how == "hole":
            v = dict(v, point=Lin(0)) if isinstance(v, dict) and "point" in v else b""
        s.drop(a)
        s.d[a] = (v, how not in ("tail", "hole"))
        if how:
            raise Crash

    def read(s, a, check=True):
        """The value, or None if it is missing or fails its check."""
        if a in s.flaky:
            s.flaky.discard(a)
            return None
        v, ok = s.d.get(a, (None, False))
        return wire(v) if ok or not check else None

    def stands(s, a): return a in s.d
    def fails(s, a): return a in s.d and not s.d[a][1]
    def damage(s, a): s.d[a] = (s.d[a][0], False)
    def all(s, kind): return sorted((a for a in s.d if a[0] == kind), key=repr)

    def drop(s, a):
        if a in s.d and s.copies:
            s.old.append(s.d[a])
        s.d.pop(a, None)

    def wipe(s, a):
        if s.cut.pop("wipe " + a[0], None):
            raise Crash
        s.drop(a)


def act(*fields):
    """A public step of a host. The network sees its reply, and a crash clears the memory."""
    def mark(f):
        inner = step(*fields)(f)

        @functools.wraps(f)
        def run(s, **msg):
            if not s.up:
                return None
            try:
                return s.net.show(inner(s, **msg))
            except Crash:
                return s.clear()
        return run
    return mark
