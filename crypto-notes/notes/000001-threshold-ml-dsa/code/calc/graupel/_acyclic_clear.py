"""Lists of calls read from their text, and run in the clear.

A value of the block is a pair modulo 769^4 at each of the 30,720 points where pi vanishes, indexed by the powers of zeta_5, zeta_7, zeta_11 and X.
A value of the last stage is a formal sum of constants times images of inputs.
"""
import numpy as np

from _acyclic_base import FROB, P, P4, SHAPES, compose, eps, giant, rotate


def read(text):
    head, calls, ends, part = {"secret": [], "switch": {}, "row": []}, [], {}, "block"
    for line in text.splitlines():
        w = line.split()
        if not w or w[0] == "#":
            continue
        f = dict(x.split("=", 1) for x in w if "=" in x)
        if w[0].isdigit():
            calls.append(dict(f, out=int(w[0]), op=w[1], part=part))
        elif w[0] == "switch":
            by = f["by"]
            head["switch"].setdefault(w[1], []).append(dict(f, map=tuple(map(int, by[4:].split(","))) if by[:3] == "map" else (1, 0, 0, 0), lvl=int(f["lvl"]),
                                                            sp=tuple(map(int, f["sp"].split(","))), digits=tuple(map(int, f["digits"].split(",")))))
        elif w[0] in ("secret", "row"):
            head[w[0]].append(dict(f, name=w[1], n=w[2]))
        elif w[0] == "outputs":
            ends["outputs"], part = list(map(int, w[1:])), "last"
        elif w[0] == "strands":
            ends[w[1]] = list(map(int, w[2:]))
        elif w[0] == "packed":
            ends["packed"] = [int(w[1])]
        elif w[0] == "load":
            part = "load"
        elif w[0] == "unit":
            head[w[1]] = int(w[2])
        elif w[0] == "primes":
            head["primes"] = list(map(int, w[1:]))
    return head, calls, ends


ids = lambda s: [] if s in ("-", None) else [int(x) for x in s.split(",")]
pairs = lambda c: [tuple(map(int, x.split("*"))) for x in c["in"].split(",")]
reads = lambda c: [x for p in pairs(c) for x in p] + ids(c["rest"]) if c["op"] == "mulsum" else ids(c.get("in"))
map_of = lambda head, k: head["switch"][k][0]["map"] if k in head["switch"] else SHAPES[k][0] if isinstance(SHAPES[k][0], tuple) else (1, 0, 0, 0)

SHAPE = (2, 6, 10, 256)
J5, J7, J11, T = np.indices(SHAPE)


def perm(m):
    """The point that the image under m reads. T holds the odd exponent 2T + 1 of X, and J5 the power 2^(1 + 2 J5) of zeta_5."""
    e, a, b, c = m
    assert a % 2 == 0
    return np.ravel_multi_index(((J5 + a // 2) % 2, (J7 + b) % 6, (J11 + c) % 10, (2 * T + 1) * e % 512 // 2), SHAPE).ravel()


SLOT = np.array([np.ravel_multi_index((m // 10, 2 * z, m % 10, eps(a) // 2), SHAPE) for z in range(3) for m in range(20) for a in range(256)])
MIRROR = perm(FROB)[SLOT]


def spread(re, im):
    v = np.zeros((2, 30720), np.int64)
    v[0, SLOT], v[1, SLOT], v[0, MIRROR], v[1, MIRROR] = re, im, re, -np.asarray(im) % P4
    return v


def mod(a, b):
    q = (a.astype(np.float64) * b / P4).astype(np.int64)
    return (a * b - q * P4) % P4


def mul(x, y, e):
    if e == 1:
        x, y = x % P, y % P
        return np.stack([x[0] * y[0] + 7 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]]) % P
    return np.stack([mod(x[0], y[0]) + 7 * mod(x[1], y[1]), mod(x[0], y[1]) + mod(x[1], y[0])]) % P4


def power(x, n):
    r = (1, 0)
    for bit in bin(n)[2:]:
        r = ((r[0] * r[0] + 7 * r[1] * r[1]) % P4, 2 * r[0] * r[1] % P4)
        if bit == "1":
            r = ((r[0] * x[0] + 7 * r[1] * x[1]) % P4, (r[0] * x[1] + r[1] * x[0]) % P4)
    return r


PSI = power((7, 1), 3 * P**6 * 385)
POINT = np.array([power(PSI, i) for i in range(512)], np.int64)


def value(k):
    if k == "delta":
        return spread(0, 340837298064)
    if k[0] == "d":
        g, b = map(int, k[1:].split("."))
        return spread(*np.tile(POINT[[eps(a) * pow(giant(g), 127, 512) * rotate(a, b) % 512 for a in range(256)]].T, 60))
    if k[0] == "p":
        _, kind, *f = k.split(":")
        items, v = lambda s: [] if s == "-" else s.split("/"), np.zeros(15360, np.int64)
        if kind == "spots":
            v[list(map(int, items(f[0])))] = 1
        elif kind == "rows":
            v[:] = int(f[2])
            for r in map(int, items(f[0])):
                v[256 * r:256 * r + 256] = list(map(int, items(f[1]))) + [0] * (256 - len(items(f[1])))
        else:
            for m in items(f[0]):
                x, s = map(int, m.split("@"))
                v[s] = (int(v[s]) + x * int(f[1])) % P4
        return spread(v, 0)
    return int(k.split(":")[-1]) % P4


def piece(head, calls, want, given, junk=None):
    """The values of the wires want from the given wires. With junk, a scalar modulo pi^n gets a free multiple of 769^n at each point."""
    by, need, todo, q = {c["out"]: c for c in calls}, set(), list(want), head["primes"]
    while todo:
        i = todo.pop()
        if i not in need and i not in given:
            need.add(i)
            todo += reads(by[i])
    block, v = [by[i] for i in sorted(need)], dict(given)
    last = {x: n for n, c in enumerate(block) for x in reads(c)}
    for n, c in enumerate(block):
        op, e, x = c["op"], int(c["e"]), reads(c)
        m = P if e == 1 else P4
        assert op in ("lin", "mixsum", "apply", "shift", "mulsum", "raise", "rescale"), op
        if op in ("lin", "mixsum"):
            y = 0
            for i, k in list(zip(x, c["k"].split(","))) + [(None, c.get("k0", "0"))]:
                t = value(k)
                t = t if np.ndim(t) else np.array([[t], [0]])
                if junk and k[0] == "s" and int(k[1]) < e:
                    t = (t + P**int(k[1]) * junk.integers(0, P**(e - int(k[1])), (2, 30720))) % P4
                y = (y + (t if i is None else mul(v[i], t, e))) % m
        elif op in ("apply", "shift"):
            y = v[x[0]][:, perm(map_of(head, c["key"]))] if "key" in c else v[x[0]]
        elif op == "mulsum":
            y = (sum(mul(v[a], v[b], e) for a, b in pairs(c)) + sum(v[r] for r in ids(c["rest"]))) % m
        elif op == "raise":
            y = v[x[0]] % P * pow(343, -1, P) % P * P**3
        else:
            y = v[x[0]]
        d, l = int(c.get("drop", 0)), int(c["lvl"])
        for p in q[l:l + d]:
            y = mul(y, np.array([[pow(p, -1, P4)], [0]]), e)
        v[c["out"]] = y
        for i in x:
            if last[i] == n and i not in want:
                v.pop(i, None)
    return [v[i] for i in want]


def degree(head, calls, want, given, junk=False):
    """A bound on the total degree of the wires want in the given wires, and whether each point is read alone."""
    deg, alone = dict.fromkeys(given, 1), dict.fromkeys(given, True)
    for c in calls:
        x = reads(c)
        if c["out"] not in given and x and all(i in deg for i in x):
            free = junk and any(k[0] == "s" and int(k[1]) < int(c["e"]) for k in c.get("k", "0").split(","))
            deg[c["out"]] = max([deg[a] + deg[b] for a, b in pairs(c)] + [deg[r] for r in ids(c["rest"])]) if c["op"] == "mulsum" else max(deg[i] for i in x) + free
            alone[c["out"]] = all(alone[i] for i in x) and (c["op"] == "mulsum" or "key" not in c or map_of(head, c["key"]) == (1, 0, 0, 0))
    return max(deg[i] for i in want), all(alone[i] for i in want)


def times(a, b):
    out = {}
    for (s, z), u in a.items():
        for (t, y), w in b.items():
            k, sign = ((s + t) % 256, (z + y) % 5), -1 if (s + t) % 512 >= 256 else 1
            out[k] = out.get(k, 0) + sign * u * w
    return out


def moved(m, a):
    out = {}
    for (s, z), u in a.items():
        t = s * m[0] % 512
        out[t % 256, z * 2**m[1] % 5] = -u if t >= 256 else u
    return out


def tidy(form):
    out = {}
    for key, a in form.items():
        b = {(s, z): a.get((s, z), 0) - a.get((s, 0), 0) for s in {s for s, _ in a} for z in range(1, 5)}
        if any(b.values()):
            out[key] = {k: u for k, u in b.items() if u}
    return out


def plus(forms):
    out = {}
    for f in forms:
        for key, a in f.items():
            t = out.setdefault(key, {})
            for k, u in a.items():
                t[k] = t.get(k, 0) + u
    return out


scale = lambda k, f: {key: times(k, a) for key, a in f.items()}
image = lambda m, f: {(x, compose(h, m)): moved(m, a) for (x, h), a in f.items()}


def monomial(k):
    sign, k = (-1, k[1:]) if k[0] == "-" else (1, k)
    return times({(0, 0): sign}, {(int(k[1:]), 0): 1} if k[0] == "x" else {(0, int(k[1:])): 1} if k[0] == "z" else {(0, 0): int(k)})


def formal(head, calls):
    """Each wire of the last stage as a sum over inputs. An input is named by its weights and gain, and by the wire that they meet."""
    v = {}
    for c in calls:
        op, x = c["op"], reads(c)
        if op == "dual":
            y = {((c["w"], c["gain"], x[0]), (1, 0, 0, 0)): {(0, 0): 1}}
        elif op in ("lin", "mixsum", "add", "sub"):
            k = c["k"].split(",") if "k" in c else ["1", "1" if op == "add" else "-1"]
            y = plus([scale(monomial(t), v[i]) for i, t in zip(x, k)] + [{((c.get("k0"), "constant", 0), (1, 0, 0, 0)): {(0, 0): 1}}] * (c.get("k0", "0") != "0"))
        elif op in ("apply", "shift", "turn"):
            y = image(map_of(head, c["key"]), v[x[0]])
        elif op in ("power", "root"):
            y = scale(monomial(("x" if op == "power" else "z") + c["s"]), v[x[0]])
        elif op == "absorb":
            y = v[x[0]]
        elif op == "fold":
            m = {(0, 2**a % 5): int(t) for a, t in enumerate(c["m"].split(","))}
            y = tidy(plus(image((1, a, 0, 0), scale(m, v[x[0]])) for a in range(4)))
        else:
            continue
        v[c["out"]] = y
    return v
