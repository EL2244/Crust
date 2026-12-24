"""The world of resets_links_inputs.py: forms with products, ideal set-ups, the moves of the game, and the judge of a play."""
import copy
from itertools import combinations

from _inputs_kit import *


def lagrange(xs, j):
    """The weight at 0 of holder j, who has the point j + 1."""
    out = 1
    for l in xs:
        if l != j:
            out = out * (l + 1) * pow(l - j, -1, PRIME) % PRIME
    return out


def phi(U, j):
    out = 1
    for u in U:
        out = out * (u - j) * pow(u + 1, -1, PRIME) % PRIME
    return out


def number(*a): return int.from_bytes(H("number", *a)[:8], "little") % (PRIME - 1) + 1
def sum32(xs): return functools.reduce(xor, xs, bytes(32))


class World(Net):
    def __init__(n, seed=0, drop=(), strict=False):
        super().__init__(seed, drop)
        n.strict = strict                                        # later steps also test the part of the print that covers the link
        n.mono, n.pids, n.holds, n.names, n.fallen, n.stores, n.procs = {}, 0, {}, {}, set(), {}, {}
        n.secret, n.formed, n.ended, n.copied, n.started, n.unsigned, n.released, n.key, n.cache = set(), {}, set(), set(), {}, [], set(), None, None

    def one(n, key, *label): return n.stream(key, 1, *label)[0]

    def times(n, x, y):
        """A product of two forms. Each pair of variables gets a variable of its own."""
        out = {}
        for a, u in x.c.items():
            for b, v in y.c.items():
                if a and b:
                    k = n.var.setdefault((b"product", (min(a, b), max(a, b)), 0), len(n.var) + 1)
                    n.mono[k] = min(a, b), max(a, b)
                else:
                    k = a or b
                out[k] = (out.get(k, 0) + u * v) % PRIME
        return Lin(out)

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)                      # as in ML-KEM, the receiver also gets the coins
        return ct, ss

    def basis(n):
        """The view in echelon form, on hidden variables. A hidden value that the view fixes becomes a known factor in products."""
        known = n.close()
        stamp = len(known), len(n.forms), len(n.var)
        if n.cache and n.cache[0] == stamp:
            return n.cache[1:]
        seen = {v for (k, _, _), v in n.var.items() if k in known}
        while True:
            pivots = {}
            for form in n.forms:
                r = n.rest(form, seen, pivots)
                if r:
                    lead = max(r)
                    inv = pow(r[lead], -1, PRIME)
                    pivots[lead] = {k: v * inv % PRIME for k, v in r.items()}
            new = {a for pair in n.mono.values() for a in pair if a not in seen and a not in n.mono and not n.rest(Lin({a: 1}), seen, pivots)}
            if not new:
                n.cache = stamp, seen, pivots
                return seen, pivots
            seen |= new

    def rest(n, form, seen, pivots):
        r = {}
        def add(k, v):
            if k in n.mono and (n.mono[k][0] in seen or n.mono[k][1] in seen):
                a, b = n.mono[k] if n.mono[k][0] in seen else n.mono[k][::-1]
                add(b, v * number(a))
            elif k and k not in seen:
                r[k] = (r.get(k, 0) + v) % PRIME
        for k, v in form.c.items():
            add(k, v)
        r, left = {k: v for k, v in r.items() if v}, {}
        while r:
            lead = max(r)
            t = r.pop(lead)
            if lead not in pivots:
                left[lead] = t
                continue
            for k, v in pivots[lead].items():
                if k != lead:
                    r[k] = (r.get(k, 0) - t * v) % PRIME
                    if not r[k]:
                        del r[k]
        return left

    def can(n, form): return not n.rest(form, *n.basis())
    def peek(n, key):
        """A key of an honest process if the view gives it, and else a guess."""
        return key if key in n.close() else n.show(n.rng.bytes(len(key)))

    def guard(n, x):
        """What the coordinator can send: a form that its view does not fix turns into a guess."""
        if isinstance(x, Lin):
            return x if n.can(x) else Lin(int(n.rng.integers(PRIME)))
        if isinstance(x, dict):
            return {k: n.guard(v) for k, v in x.items()}
        return type(x)(n.guard(y) for y in x) if isinstance(x, (list, tuple)) else x

    def setup(n, size, f, old=None, strangers=()):
        """An ideal set-up in the sealed form. With old, the holders keep their lasting keys, but for places that strangers hold."""
        name, lasting = n.rng.bytes(32), {}
        for j in range(size):
            lasting[j] = (old[j]["kappa"], old[j]["dk"], old[j]["ek"][j]) if old and j not in strangers else (n.rng.bytes(32), *n.pair("kem"))
        ek = [lasting[j][2] for j in range(size)]
        pair = {p: n.rng.bytes(32) for p in combinations(range(size), 2)}
        seeds = {U: n.rng.bytes(32) for U in combinations(range(size), f)}
        out = {}
        for j in range(size):
            out[j] = dict(j=j, f=f, size=size, name=name, kappa=lasting[j][0], dk=lasting[j][1], ek=list(ek), holders=H("holders", ek), kept=n.F(lasting[j][0], "kept", j, name),
                          pair={p: k for p, k in pair.items() if j in p}, seeds={U: k for U, k in seeds.items() if j not in U}, shares={}, disk={})
            if j in strangers:
                n.show(out[j])
            else:
                n.stores.setdefault(j, []).append(out[j])
        n.seeds = getattr(n, "seeds", {})
        n.seeds[name] = seeds
        n.show(ek)
        return out

    def value(n, setup, *label): return sum(n.one(k, U, *label) for U, k in n.seeds[setup].items())

    def draw(n, secret=False):
        """64 bytes for a draw. The adversary supplies them, unless they are secret."""
        b = n.rng.bytes(64)
        n.secret.add(b) if secret else n.tell(b)
        return b

    def hold(n, p, rid):
        if p.name not in n.fallen and not p.corrupt:
            n.holds.setdefault((p.name, rid), set()).add(p.pid)

    def copy(n, p):
        q = copy.copy(p)
        q.mem, q.pid = copy.deepcopy(p.mem), n.fresh_pid()
        n.procs[p.name].append(q)
        if p.mem["links"] or p.mem["pend"]:
            n.copied.add(p.name)
        for rid in p.names():
            n.hold(q, rid)
        return q

    def stop(n, p):
        """The process ends, and its memory is gone."""
        n.procs[p.name].remove(p)
        n.ended.update((p.pid, lid) for lid in p.mem["seen"] | {None})

    def fresh_pid(n):
        n.pids += 1
        return n.pids

    def fall(n, j):
        """The fall shows each store, the lasting keys and the memory of each process."""
        n.fallen.add(j)
        n.show(n.stores[j])
        for p in n.procs.get(j, ()):
            n.show(p.mem)
            p.corrupt = True

    def safe(n, j, rid):
        """Good for the name, and it never falls, or it joined on keys from a secret draw or on no link, and its period ran out before its fall, with no copy."""
        pids = n.holds.get((j, rid), set())
        if len(pids) > 1:
            return False
        return j not in n.fallen or bool(pids) and j not in n.copied and all((j, pid, rid) in n.formed and n.formed[j, pid, rid] in n.ended for pid in pids)

    def covered(n, f):
        names = [r for r, (prep, _) in n.names.items() if all(n.holds.get((j, r)) for j in prep if j not in n.fallen)]
        return len(n.fallen) <= f and all(any(n.safe(j, r) for j in n.names[r][1]) for r in names)

    def won(n, f): return n.covered(f) and n.can(n.key)
    def signed(n, kid, mu): return any(k[:2] == (kid, mu) and set(k[2]) <= who | n.fallen for k, who in n.started.items())
