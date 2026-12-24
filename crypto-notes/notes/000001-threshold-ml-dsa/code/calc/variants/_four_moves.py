"""Parts of moves that four_near_forms.py and four_dealers_inputs.py share. A move reads the keys and the view of the cheater J, and a judge reads all seeds."""
import re

from _four_sessions import *

bad = []
flip = lambda p, c=None: p ^ (1 if c is None else (np.arange(len(p)) == c).astype(np.uint8))


def check(name, holds):
    count = re.search(r": (\d+) of (\d+), and", name)
    holds = holds and (not count or count[1] == count[2])      # each play of a row has to work
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def inverse_q(d):
    out, e = np.ones_like(d), Q - 2
    while e:
        out, d, e = out * d % Q if e & 1 else out, d * d % Q, e >> 1
    return out


def over(v, d):
    """The polynomial x with d x = v, or None."""
    d = transform(d % Q)
    return transform(transform(v % Q) * inverse_q(d) % Q, True) if d.all() else None


def divide(n, J, ps, f, same):
    """The part of the key on the polynomials ps. J has seen parts of psi or psi' on its missing piece, and takes two under two challenges that same puts on one xi or xi'."""
    out = []
    for p in ps:
        seen = [x for x in J.seen.get("shown", ()) if x[2] == p]
        s = next((s for x in seen for y in seen if x[4] < y[4] and same(x) == same(y) for s in [over(x[3] - y[3], f * (ball(n.z, x[4]) - ball(n.z, y[4])))] if s is not None), None)
        if s is None:
            return None
        out.append(s)
    return (np.concatenate(out) + sum(v[n.z.at(ps)] for v in J.piece.values())) % Q


def response_key(n, J): return divide(n, J, n.z.top, 8, lambda x: (x[0], x[1][0]))
def low_key(n, J): return divide(n, J, n.z.bottom, -16, lambda x: x[:2])


def first_pass(L, M, J, roles=(0, 1, 2), split={}):
    """J is E_2 in true sessions, up to the first pass on nonce 0. Gives the attempt and the verdict of (T3)."""
    L.run(M, "nonces", roles, (0,), split.get("nonces"))
    for a in range(0, 40, 4):
        L.run(M, "attempts", roles, tuple((0, a + i) for i in range(4)), split.get("attempts"))
        if ("passed", L.n.mu(M), 0) in J.seen:
            (_, a), high = J.seen.pop(("passed", L.n.mu(M), 0))
            return a, high


def public_summand(n, L, M, J, roles, split=None):
    """J is a dealer. It flips dealt wires and adds two ciphertexts from E_2 to E_1. If one pad hides both, the sum shows the coefficient of the flipped wire, which is a bit of r."""
    plan, out = PLANS["turn", "nonces"], []
    go = lambda: (L.run(M, "nonces", roles, (0,), split, upto=plan.E, file=False)[0], J.seen["h"][2])
    true, h = go()
    for d, w in [(0, ("mono", 0, 3)), (0, ("k", 1))] + [(d, ("mono", d, 7 ^ 1 << i)) for d in range(1, 6) for i in range(3)]:      # digit 0 opens G, and P of a later digit is a product
        J.lie = lambda what, v, **e: {**v, w: flip(v[w])} if what == "halves" and e["r"] == 0 else v
        (false, h2), r, o = go(), max(d, 1), ("P", d) if d else ("G", 0)
        out.append(read(xor(true[r][2, 1][0], false[r][2, 1][0]), 2, n.z.hi)[plan.opens[r].index(o)] ^ h["m", o] ^ h2["m", o])
    return number(out)


# judges
def index_of(n, j, M, kind="nonces", items=(0,)): return n.idx(n.seed[j], n.mu(M), kind, items)
def is_s1(n, s): return s is not None and bool((s == n.s[:n.z.hi] % Q).all())
def is_s2(n, s): return s is not None and bool((s == n.s[n.z.hi:] % Q).all())
def second_value(n, M, sigs): return any(s and n.verify(M, s) and H(s) != H(n.clear(M)) for s in sigs)
def low_index(n, J, M, r, known): return r is not None and bool(((r - 1 - n.idx(J.seed[known], n.mu(M), "nonces", (0,)) - index_of(n, J.j, M)) % (1 << 17) == 0).all())
