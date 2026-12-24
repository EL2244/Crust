"""Ideal parts for graupel_variants_toy.py: tables, evaluation, shares of phases, and what the view of the adversary fixes.

Values are linear forms modulo PRIME with a number for each variable. A ciphertext is a pair: a number, and a combination of names on which the opening key is a linear map.
A name from a true evaluation has a known plaintext. On any other name the map gives a value of the key. Shares of v, of the fields that the checked form commits to in rounds 2 and 3, and of z (except in the form with shares of the signing key) have a second channel for the error of their ciphertext, which the noise hides unless the ciphertext holds a loud name. Shares of w, of locks, of rows and of the trial have one channel. Of these only w has noise, the dither.
"""
from _inputs_kit import *

E1, CELLS, WINDOW, LOUD, NEVER = 7777, 4, (1, 2), 9, b"never told"
def span(v): return v * CELLS // PRIME
def passes(v, cell, window=WINDOW): return (span(v) - cell) % CELLS in window
def cells(v, yes, no, window=WINDOW): return [yes if passes(v, k, window) else no for k in range(CELLS)]
def number(*a): return int.from_bytes(flow(8, "number", *a), "little") % PRIME
def nums(key, count, *label): return [number(key, repr(plain(label)), i) for i in range(count)]
def challenge(mu, w): return 1 + number("challenge", mu, w) % (PRIME - 1)
def const(y): return (y % PRIME, ())
def cth(*cts): return H("ciphertext", cts)
def half(x): return H("half", x)
def tag_key(x, e, i): return H("tag key", x, e, i)
def tag_entry(w, x, e, i): return H("tag entry", x, e, i) if w.named("entry hides key") else tag_key(x, e, i)      # else one label serves both, and the key is the front of the entry


def mix(*terms):
    """The sum of coefficient times ciphertext."""
    c0, c1 = 0, {}
    for t, (a, b) in terms:
        c0 += t * a
        for e, u in b:
            c1[e] = (c1.get(e, 0) + t * u) % PRIME
    return (c0 % PRIME, tuple(sorted((e, u) for e, u in c1.items() if u)))


def weight(i, S):
    out = 1
    for j in S:
        if j != i:
            out = out * j * pow(j - i, -1, PRIME) % PRIME
    return out


def value_ct(at, gamma, c): return mix((1, at["head"]), (-c, at["u"]), (-c * c, gamma), (1, const(E1)))
def verdict_ct(at, v, yes=0, no=1, part="hot", window=WINDOW): return mix(*zip(cells(v, yes, no, window), at[part]))
def flat(block): return [ct for at in block for k in sorted(at) if k != "bound" for ct in (at[k] if isinstance(at[k], list) else [at[k]])]


class World(Net):
    def __init__(w, seed=0, drop=()):
        super().__init__(seed, drop)
        w.value, w.map, w.coef, w.loud, w.rows, w.tables, w.truth, w.memo = {0: 1}, {}, {}, set(), {}, {}, {}, {}
        w.watch, w.sent, w.verdicts, w.fault, w.chosen, w.enc = [], [], [], None, False, {}
        w.C, w.public = set(), set()

    def named(w, rule):
        """A rule that all parties share, such as a field of a signed string."""
        w.met.add(rule)
        return rule not in w.drop

    def stream(w, key, count, *label):
        out = super().stream(key, count, *label)
        for f, x in zip(out, nums(key, count, *label)):
            w.value.setdefault(next(iter(f.c)), x)
        return list(out)

    def hidden(w, value, *name):
        f = Net.stream(w, NEVER, 1, *name)[0]
        w.value.setdefault(next(iter(f.c)), value % PRIME)
        return f

    def key(w, value=None):
        f = w.secret(1)[0]
        w.value[next(iter(f.c))] = int(w.rng.integers(PRIME)) if value is None else value % PRIME
        return f

    def val(w, f): return sum(v * w.value[k] for k, v in f.c.items()) % PRIME if isinstance(f, Lin) else int(f) % PRIME

    # The opening key as a map on names, its Shamir shares, and ciphertexts
    def ok(w, K, e):
        if (K["ok"], e) not in w.map:
            w.map[K["ok"], e] = w.key()
        return w.map[K["ok"], e]

    def point(w, K, i, e):
        if (K["ok"], e) not in w.coef:
            w.coef[K["ok"], e] = [w.hidden(int(w.rng.integers(PRIME)), "share", K["ok"], e, d) for d in range(1, K["T"])]
            for c in K["C"]:
                w.show(w.point(K, c, e))
        return sum((r * pow(i, d + 1, PRIME) for d, r in enumerate(w.coef[K["ok"], e])), w.ok(K, e))

    def share(w, K, i, S, ct, error=False):
        out = sum((w.point(K, i, H("error", e) if error else e) * u for e, u in ct[1]), Lin()) * weight(i, S)
        return out + ct[0] if i == min(S) and not error else out

    def phase(w, K, ct): return sum((w.ok(K, e) * u for e, u in ct[1]), Lin(ct[0]))

    def encrypt(w, K, m, *name):
        e = H("name", K["ok"], name)
        r = number("first half", e)
        w.map.setdefault((K["ok"], e), (m if isinstance(m, Lin) else Lin(m)) - r)
        return (r, ((e, 1),))

    def eval(w, th, ident, shared=False):
        """A block of two attempts on the table with this hash. It is public and deterministic."""
        if (th, ident, shared) in w.memo:
            return w.memo[th, ident, shared]
        K, out = w.tables[th], []
        for k in range(2):
            draw, enc = lambda n: number(K["seed"], ident, k, n), lambda m, *n: w.encrypt(K, m, th, ident, k, *n)
            hid = lambda v, *n: w.hidden(v, th, ident, k, *n)
            x, x2, m, u, cell = hid(draw("x"), "x"), hid(draw("x2"), "x2"), hid(draw("m"), "m"), w.key(draw("u")), draw("cell") % CELLS
            w.truth[next(iter(x.c))] = dict(K=K, m=w.val(m), u=w.val(u), cell=cell)
            at = dict(x=[enc(x, "x"), enc(x2, "x2")], head=enc(m - E1, "head"), u=enc(u, "u"), hot=[enc(w.key(int(j == cell)), "hot", j) for j in range(CELLS)])
            at["bound"] = LOUD if w.fault == "noisy" and number("noise", ident, k) % 2 else 1
            if at["bound"] == LOUD:
                w.loud.add(at["head"][1][0][0])
            if K["form"] == "checked":
                kk = 0 if shared else k
                a, be = (w.hidden(0 if w.fault == "empty" else number(K["seed"], ident, kk, n), th, ident, kk, n) for n in ("alpha", "beta"))
                A, B, off = w.val(a), w.val(be), w.fault in ("products", "whole")
                at |= dict(a=enc(a, "a"), be=enc(be, "be"), bh=[enc(hid(B * (j == cell), "bh", j), "bh", j) for j in range(CELLS)])
                at |= {n: const(0) if off else enc(f, n) for n, f in (("am", hid(A * (w.val(m) - E1), "am")), ("au", w.key(A * w.val(u))), ("aG", w.key(A * w.val(K["gamma"]))))}
            out.append(at)
        w.memo[th, ident, shared] = out
        return out

    def switch(w, K, row, ct, B, place):
        """The product by the lock secret that this row holds, read through the matrix B at one coordinate. An unknown row holds zero."""
        g, p = w.rows.get(row), w.val(w.phase(K, ct))
        return w.encrypt(K, w.product(g, B, place) * p, "switch", row, cth(ct), B, place)

    def product(w, g, B, place):
        if g is None:
            return Lin()
        f = w.stream(g, 1, "product", B, place)[0]
        if B == b"unit":
            w.watch.append((f, lambda: w.tell(g)))
        return f

    # The view
    def settle(w):
        """Closes the view under keys and watched forms. Gives the map to residues and the count of sums on keys."""
        while True:
            known = w.close()
            hidden, key, piv, found = {v for (k, _, _), v in w.var.items() if k not in known}, set(w.keyvars) - w.public, {}, 0
            order = lambda k: (k in hidden, k)

            def rest(form, learn=False):
                r, out = {k: v for k, v in form.c.items() if k in hidden or k in key}, {}
                while r:
                    lead = max(r, key=order)
                    if lead in piv:
                        t = r[lead]
                        for k, v in piv[lead].items():
                            r[k] = (r.get(k, 0) - t * v) % PRIME
                            if not r[k]:
                                del r[k]
                    elif learn:
                        inv = pow(r[lead], -1, PRIME)
                        piv[lead] = {k: v * inv % PRIME for k, v in r.items()}
                        return lead in key
                    else:
                        out[lead] = r.pop(lead)
                return False if learn else out
            found = sum(rest(f, True) for f in w.forms)
            seen = [not rest(x[0]) for x in w.watch]
            hit, w.watch = ([x for x, y in zip(w.watch, seen) if y == z] for z in (True, False))
            [act() for _, act in hit]
            if not hit:
                return rest, found

    def peek(w, form):
        """The number under a form if the view fixes it, and else a guess."""
        return int(w.rng.integers(PRIME)) if w.settle()[0](form) else w.val(form)

    def true_v(w, t, c): return (t["m"] - c * t["u"] - c * c * w.val(t["K"]["gamma"])) % PRIME

    def harm(w):
        """What the view shows beyond the proof: a sum on a key, a rejected response, a verdict at a false value, or a chosen challenge."""
        rest, found = w.settle()
        out = {"key"} if found else set()
        for x, c, s in w.sent:
            t = w.truth.get(next(iter(x.c), None)) if len(x.c) == 1 else None
            if t and not rest(x + s * c):
                out |= {"chosen"} if w.chosen and c % 1024 == 0 else set()
                out |= set() if passes(w.true_v(t, c), t["cell"]) else {"rejected"}
        return out | ({"verdict"} if any(not any(rest(f) for f in forms) for forms in w.verdicts) else set())
