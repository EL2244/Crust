"""Plays for silent_squares_inputs.py, third part: the store, the set, the key test and the requests on a message."""
from itertools import combinations

from _squares_plays_setup import *


def total(n, name, f, S=S2):
    """The true value of a field of an attempt."""
    a = [n.p[j].attempts[name][f] for j in S]
    return (sum(x.x for x in a) + a[0].c) % q


def false_key(n, how):
    """A load with a false key. True if h holds a ready attempt on it."""
    n, h, c = two(n)
    on = dict(load_0=lambda j, m: m | dict(sum=plus(m["sum"], 0, 1)))
    if how == "early":
        w = lambda: draw(coin(c, "key@0"), 2, 2)
        on = dict(columns_0=lambda j, m: m | dict(early="key"), load_0=lambda j, m: m | dict(sum=plus(m["sum"], slice(0, 4), np.concatenate([w()[1], -w()[0]]))))
    cancel = lambda V: -(n.view["key product@0"][1]["all"] + V.c) % q
    if how == "tags":
        c.lie["share key product@0"] = lambda x, b, V: cancel(V)
    if how == "own":
        kept = {}
        c.lie["share key product@0"] = lambda x, b, V: kept.setdefault("V", V).x
        on["key_product_0"] = lambda j, m: m | dict(all=m["all"] | {1: -(m["all"][2] + kept["V"].c) % q})
    if how == "store":      # a fault leaves zeros in place of the shares of the MAC key and the MAC
        h.disk["sh"][4:] = 0
        c.st["sh"][4:] = 0
        try:
            h.start()
        except Refused as e:
            n.refused.append((1, "start", e.args[0]))
            return False
    if how in ("tags d", "own d"):
        on = {"key_d_0": lambda j, m: m | dict(all=m["all"] | {2 if how == "tags d" else 1: plus(m["all"][2 if how == "tags d" else 1], [0, 3], [1, -1])}), "load_0": lambda j, m: m | dict(sum=plus(m["sum"], 4, 1))}
    n.batch(S2, on=hooks(**on))
    return any(a["ready"] and not np.array_equal(total(n, k, "s1"), n.key[:2]) for k, a in h.attempts.items()) or how[-2:] == " d" and any(a["ready"] for a in h.attempts.values())


def equations(n, how):
    """Loads with a false MAC key give weighted sums of the key. Two batches give four equations."""
    n, h, c = two(n)
    rows, right, ev = [], [], interpolate((0, 1))
    for _ in range(2):
        part, seen = int(how == "helpers"), []
        keep = lambda kind: lambda x, b, V: seen.append((n.view[kind][1]["all"] + V.x + V.c) % q) or x
        c.lie |= {"share " + k: keep(k) for k in (["key product@0"] if how == "multiplier" else ["key d@0", "key d@1"])}
        shift, sums = lambda m: plus(m, 4, 1), {}
        on = {"load_%d" % part: lambda j, m: m | dict(sum=shift(m["sum"]), helpers=0)}
        if how == "again":
            on = dict(load_0=lambda j, m: sums.update(D=m["sum"]) or m, go_0=lambda j, m: dict(sum=shift(sums["D"]) if len(seen) == 1 else None))
        n.batch(S2, "L2" if part else "L", until="key d@1" if part else "key product@0", on=hooks(**on))
        if len(seen) < (1 if how == "multiplier" else 2):
            return False
        X = seen[0] if how == "multiplier" else mm(ev, ((seen[1] - seen[0])[:2] + (seen[1] - seen[0])[3:5]) % q)
        rows.append(np.concatenate([mulmat(w) for w in c.last.kw], 1))
        right.append(X)
    x = solve(np.concatenate(rows), np.concatenate(right))
    return x is not None and np.array_equal(x, n.key)


def load_first(n):
    """The key is loaded before the final check. A false product then turns the key test into a test of one value of the key."""
    n, h, c = two(n)
    back = mm(np.array([[1, 0, G], [0, 1, 0]]), interpolate((0, 1, 2)))[:, 0]
    for g in range(-2, 3):
        on = hooks(r1_0=lambda j, m: m | dict(sum=plus(m["sum"], [46, 52], 1)), r3_0=lambda j, m: m | dict(skip="final first"),
                   load_0=lambda j, m: m | dict(sum=plus(m["sum"], [6, 7], 2 * (g - m["sum"][0]) * back)))
        n.view.pop("commit weights@0", None)
        n.batch(S2, until="commit weights@0", on=on)
        if 1 in n.view.get("commit weights@0", {}):
            return g % q == n.key[0]


def weights_apart(n, how):
    """A set or places on which the weights rebuild the key modulo q and give another multiple of the share modulo q2."""
    if how == "places":
        n.setup(4, 3, {2, 3})
        S, full, more = (1, 2, 3), (1, 2, 3), dict(places=(1, 2, 3 + q))
    else:
        ratio = lambda U: functools.reduce(lambda a, x: a * (x - 1) * inv(x) % q, U, 1)
        left = {ratio(U): U for U in combinations(range(3, 23), 5)}
        U = next(left[k] + V for V in combinations(range(23, 43), 4) if (k := inv(ratio(V))) in left)
        S, full, more = (1, 2), (1, 2) + U, {}
        n.setup(42, 11, set(full) - {1})
        n.party(2).st["sh"] = sum(weight(j, full, q) * n.disk[j]["sh"] for j in full[1:]) % q * inv(weight(2, S, q)) % q
    n.party(S[0])
    return 1 in n.batch(S, **more) and n.p[1].last.weak != weight(1, full, q2)


def ready(n, **more):
    n, h, c = two(n)
    n.batch(S2, **more)
    h.approve(b"m", S2)
    return n, h, c, sorted(h.attempts)


def true_view(n, k, challenge_):
    return np.concatenate([total(n, k, "xi") + challenge_ * n.key[:2], total(n, k, "x") - challenge_ * n.key[2:]]) % q


def matrix_asked(n):
    n, h, c, names = ready(n, rho=np.zeros((2, 2), np.int64))
    kept = {}
    c.lie["share psi@"] = lambda x, b, V: kept.setdefault("V", V).x
    n.sign(S2, names[0], b"m")
    v, ch = (n.view["psi@"][1]["all"] + kept["V"].x + kept["V"].c)[2:] % q, c.attempts[names[0]]["c"]
    s2 = [[x for x in range(-2, 3) if (y + ch * x) % q in (0, 1)] for y in v]
    return all(n.key[2 + i] in A64(s2[i]) for i in (0, 1))


def request(n, how):
    """Lies in a request on a message."""
    if how == "ready":
        n, h, c, names = ready(n, until="commit key@0", on=hooks(load_0=lambda j, m: m | dict(sum=plus(m["sum"], 0, 1))))
        n.sign(S2, names[0], b"m")
        return 1 in n.view.get("psi@", {})
    for _ in range(3 if how in ("t", "mu", "unapproved", "range") else 1):
        if _ == 0:
            n, h, c, names = ready(n)
        else:
            n.batch(S2)
            names = [k for k, a in h.attempts.items() if not a["spent"]]
        for k in names:
            kept, on, more = {}, {}, {}
            c.lie["share psi@"] = lambda x, b, V: kept.setdefault("V", V).x
            if how == "twice":
                h.approve(b"n", S2)
                seen = []
                for msg in (b"m", b"n"):
                    kept.clear(), n.view.pop("psi@", None)
                    n.sign(S2, k, msg)
                    if 1 in n.view.get("psi@", {}):
                        seen.append(((n.view["psi@"][1]["all"] + kept["V"].x + kept["V"].c)[:2] % q, c.attempts[k]["c"]))
                if len(seen) == 2 and seen[0][1] != seen[1][1]:
                    return np.array_equal((seen[0][0] - seen[1][0]) * inv(seen[0][1] - seen[1][1]) % q, n.key[:2])
                continue
            if how in ("tags E", "own E"):
                who = 2 if how == "tags E" else 1
                on["E_"] = lambda j, m: m | dict(all=m["all"] | {who: plus(m["all"][who], 0, 1)})
            if how == "tags psi":
                c.lie["share psi@"] = lambda x, b, V: -(n.view["psi@"][1]["all"] + V.c) % q
            if how == "range":      # a share near 2^63 has the right tags, and the sum wraps
                def wide(out, b):
                    x = out["all"].copy()
                    for i in (0, 2):
                        if (n.view["psi@"][1]["all"][i] + x[i] + kept["V"].c[i]) % q >= q // 2:
                            x[i] = 2 ** 63 - 1 - (2 ** 63 - 1 - int(x[i])) % q
                    return out | dict(all=x)
                c.lie["out psi@"] = wide
            if how == "own psi":
                on["psi_"] = lambda j, m: m | dict(all=m["all"] | {1: -(m["all"][2] + kept["V"].c) % q})
            if how == "t":
                more = dict(t=plus(n.public["t"], 0, q // 3))
            other_mu = H("mu", n.public["rho"], n.public["t"], b"x")
            if how == "mu":
                more = dict(mu=other_mu)
            n.view.pop("psi@", None)
            out = n.sign(S2, k, b"x" if how == "unapproved" else b"m", on=hooks(**on), **more)
            a = h.attempts.get(k)
            if a is None:
                return False
            if how in ("unapproved", "mu") and 1 in out:
                return a["c"] == challenge(other_mu, total(n, k, "E"))
            if how in ("tags E", "own E"):
                return 1 in n.view.get("psi@", {}) and not np.array_equal(a["seen"], total(n, k, "E"))
            if 1 in out and not passes(true_view(n, k, a["c"])):
                return True
    return False


def listed(n):
    """Requests on two attempts, of which one passes."""
    n, h, c, names = ready(n)
    for _ in range(8):
        if any(not passes(true_view(n, k, h.attempts[k]["c"])) for k in n.sign(S2, names, b"m").get(1, ())):
            return True
        n.batch(S2)
        names = sorted(k for k, a in h.attempts.items() if not a["spent"])


def ends(n, how):
    """Honest parties lose their keys on a late message, on a rejected attempt, or on two requests whose replies arrive in two orders."""
    if how == "late":
        n.setup(4, 3, ())
        n.batch((1, 2, 3), until="hello")
        first = n.state
        n.batch((1, 2, 4))
        n.run(first)
        return not n.p[1].attempts
    n.setup(4, 2, ())
    n.batch(S2)
    [n.p[j].approve(b"m", S2) for j in S2]
    if how == "rejected":
        [n.sign(S2, k, b"m") for k in sorted(n.p[1].attempts)]
        return not n.p[1].attempts
    gens = [{j: n.p[j].sign([k], b"m") for j in S2} for k in sorted(n.p[1].attempts)]
    reply = [n.answer("E@", {j: next(g[j])[1] for j in S2}) for g in gens]
    outs = {(i, j): gens[i][j].send(reply[i][j])[1] for i, j in ((0, 1), (1, 1), (1, 2), (0, 2))}
    for i in (0, 1):
        n.run([gens[i], n.answer("psi@", {j: outs[i, j] for j in S2})], until="release")
    return not n.p[1].attempts


def split(n, how):
    """Two honest signers beside one cheater get two coins, two keys or two messages."""
    n.setup(4, 3, {3})
    S = (1, 2, 3)
    if how in ("own", "lists"):      # another piece in the place of party 1 in all lists, or in the place of the cheater in the list of party 2
        who, piece, salt = 1 if how == "own" else 3, n.rng.bytes(64), n.rng.bytes(64)
        entry = {"commit weights@0": lambda: H("com", n.p[3].names(n.p[3].last, who, "weights@0"), salt, piece), "open weights@0": lambda: (piece, salt)}
        n.batch(S, on=lambda kind, j, m: dict(all=m["all"] | {who: entry[kind]()}) if kind in entry and (how == "own" or j == 2) else m)
        return {1, 2} <= set(n.view.get("W@final0", ())) and not np.array_equal(n.p[1].last.wt, n.p[2].last.wt) and n.refused[-1][2] == "tags W"
    if how == "key":
        return 1 in n.batch(S, ask={1: dict(key=b"other")})
    n.batch(S)
    n.p[1].approve(b"m", S), n.p[2].approve(b"n", S)
    for k, a, b in [(k, a, n.p[2].attempts[k]) for k, a in sorted(n.p[1].attempts.items())]:
        n.view.pop("psi@", None)
        n.sign(S, k, b"m", ask={2: dict(message=b"n")})
        if {1, 2} <= set(n.view.get("psi@", ())) and a["c"] != b["c"]:
            return n.refused[-1][2] == "tags psi"
