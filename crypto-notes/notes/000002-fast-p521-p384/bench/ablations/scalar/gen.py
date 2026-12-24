#!/usr/bin/env python3
"""gen.py SPEC OUT: writes the program for anneal.c.  SPEC is KERNEL/FIELD,option=value,../SHAPE, as in window-tangent/f33,cut=1/mix."""
import gc, sys, random, hashlib, itertools, math
from formulas import *
import kernels, kernels521, widths



def field(spec):
    name, *opts = spec.split(","); o = {k: int(v) if v.isdigit() else v for k, v in (x.split("=") for x in opts)}
    if name == "full": from f521full import Full521; return Full521(**o)
    if name[0] in "fmt" and name[1:] not in ("54", "54i"): from f384 import F384; return F384(name, **o)
    from f521 import F521; return F521(name, **o)


def make(spec):
    kernel, fs, shape = spec.split("/"); F = field(fs); K = kernels.KERNELS[kernel]
    name = "k" + hashlib.sha256(spec.encode()).hexdigest()[:6]
    cap = int(shape[3:]) if shape[:3] == "cap" else 0; shape = "callt" if cap else shape
    def attempt(c, shape=shape):
        try: return kernels.build(K, F, name, shape, c)
        except AssertionError: return None
        finally: gc.collect()
    found = []; every = list(itertools.product(*[t if isinstance(t, list) else [t] for t in K["parts"].values()])); gc.disable()
    for index, texts in enumerate(every):
        K["chosen"] = dict(zip(K["parts"], texts)); free = sum(how == "?" for t in texts for _, how, _ in lines_of(t)); choice = [True] * free; best = attempt(choice); again = best
        while again:                                    # results are left loose wherever that saves operations
            again = False
            for group in [range(free)] + [[i] for i in range(free)] + [[i, j] for i in range(free) for j in range(i) if free < 9]:
                c = [x != (i in group) for i, x in enumerate(choice)]; p = attempt(c)
                if p and p.cost < best.cost: best, choice, again = p, c, True
        if best: found.append((best.cost, index, K["chosen"], choice))
    cost, index, K["chosen"], choice = min(found); best = None; rng = random.Random(1)
    for _ in range(150 if hasattr(F, "join") and len(choice) > 8 else 0):      # ranges of limbs tie several choices together
        group = rng.sample(range(len(choice)), rng.choice((1, 2, 2, 3))); c = [x != (i in group) for i, x in enumerate(choice)]; p = attempt(c)
        if p and p.cost < cost: cost, choice = p.cost, c
    if cap:                                             # lines move between routines and the loop while that pays, within the size given
        n = sum(1 for t in K["chosen"].values() for _, how, e in lines_of(t) if how != ":" and e[:5] not in ("half(", "pick(") and parse(e)[0]); rng = random.Random(1)
        base = attempt(choice, "0" * n); table = [{} for _ in range(n)]
        for i in range(n):
            for x in "0124567":
                p = attempt(choice, "0" * i + x + "0" * (n - i - 1))
                if p: table[i][x] = (p.cost - base.cost, p.size - sum(p.pieces.values()) - base.size, p.pieces)
        def value(d):
            pieces = {k: v for i, x in enumerate(d) for k, v in table[i][x][2].items()}
            return sum(table[i][x][0] for i, x in enumerate(d)) + 20 * max(0, base.size + sum(table[i][x][1] for i, x in enumerate(d)) + sum(pieces.values()) - cap)
        d = ["0"] * n; now = value(d); best = now, "".join(d)
        for t in range(60000):
            e = list(d)
            for i in rng.sample(range(n), rng.choice((1, 1, 2, 3))): e[i] = rng.choice(list(table[i]))
            v = value(e)
            if v < now - 300 * (1 - t / 60000) ** 2 * math.log(1 - rng.random()): d, now = e, v
            best = min(best, (now, "".join(d)))
        shape = best[1]
    best = kernels.build(K, F, name, shape, choice); best.choice, best.shape = choice, shape
    return K, F, best


def vectors(K, F, p, count, rounds, rng):
    out = []
    for i in range(count):
        hard = i % 3
        st = {n: F.sample(rng, p.state[n], hard) for n in K["state"]}; rows = [{n: [rng.getrandbits(62)] if n == "bit" else F.sample(rng, top, hard) for n, (_, top) in p.rows.items()} for _ in range(4 * rounds)]
        a = [w for n in K["state"] for w in st[n]]; a += [0] * (p.words - len(a)); r = [w for row in rows for n in row for w in row[n]]
        z = p.execute(a, r, rounds); env = {n: F.value(st[n]) % F.p for n in st}
        kernels.model_run(K, F, env, [{n: F.value(v) % F.p for n, v in row.items()} for row in rows], rounds)
        for j, n in enumerate(K["state"]):
            got = z[F.W * j:F.W * j + F.W]
            if n in K["check"]: assert F.value(got) % F.p == env[n] and F.within(got, p.state[n]), f"{n} is wrong"
        out.append((a, r, z))
    return out


if __name__ == "__main__":
    K, F, p = make(sys.argv[1]); rng = random.Random(1); rounds = K["rounds"]
    p.write(sys.argv[2], [], rounds, 0)
    v = vectors(K, F, p, int(sys.argv[3]) if len(sys.argv) > 3 else 9, rounds, rng)
    print("shape", p.shape, "operations", p.cost, "size", int(p.size), file=sys.stderr); p = kernels.build(K, F, p.name, p.shape, p.choice); p.write(sys.argv[2], v[:9], rounds, len(v[0][1]))
    open(sys.argv[2] + ".state", "w").write(repr(p.state))
