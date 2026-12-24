# RAM row (tags, drop tag-tape entries, buffer/val/pos, tape length): uniqueness on hostile states, completeness on
# honest chains
import itertools, random

INF = (2, 0)


def bitonic(a, key):
    a = list(a)
    n = len(a)
    k = 2
    while k <= n:
        j = k // 2
        while j:
            for i in range(n):
                p = i ^ j
                if p > i and key(a[i]) != key(a[p]) and ((key(a[i]) > key(a[p])) == ((i & k) == 0)):
                    a[i], a[p] = a[p], a[i]
            j //= 2
        k *= 2
    return a


def ok(mem):
    seen = False
    for i, (ad, v) in enumerate(mem):
        if ad == INF and v == 0:
            seen = True
            continue
        if seen or ad[0] != 0 or (i and not mem[i - 1][0] < ad):
            return False
    return True


def step(prog, r, hd, ctr, x, T, ln):
    # returns address, written value, next (r,hd,ctr), given the value read x
    if ctr >= T:
        return (1, hd), x, (r, hd, ctr)  # idle
    kind, w, wr, nx = prog[r]
    if kind == 't':
        y = x if hd < ln else 0
        return (1, hd), x, (nx[y], hd + 1, ctr + 1)
    return (0, w), wr[x], (nx[x], hd, ctr + 1)


def succ(S, prog, st, val, T, ln):
    r0, hd0, c0, pos, mem, buf = st
    if not ok(mem):
        return set()
    if pos == 0:
        return {((), (r0, hd0, c0, 1, mem, val))}  # row 0 only loads
    out = set()
    for reads in itertools.product((0, 1), repeat=S):
        r, hd, c = r0, hd0, c0
        acc = []
        for i, x in enumerate(reads):
            ad, w, (r, hd, c) = step(prog, r, hd, c, x, T, ln)
            acc.append((ad, i + 1, x, w, 1))
        ent = (
            [(ad, 0, None, v, 0) for ad, v in mem]
            + [((1, (pos - 1) * S + j), 0, None, v, 0) for j, v in enumerate(buf + val)]
            + acc
        )
        s = bitonic(ent, lambda e: (e[0], e[1]))
        good = True
        keep = []
        for i, e in enumerate(s):
            if e[4] and (s[i - 1][3] if i and s[i - 1][0] == e[0] else 0) != e[2]:
                good = False
            last = i == len(s) - 1 or s[i + 1][0] != e[0]
            keep.append((e[0], e[3]) if last and e[0][0] == 0 else (INF, 0))
        if not good:
            continue
        t = bitonic(keep, lambda e: e[0])
        if any(e[0] != INF for e in t[S:]):
            continue
        cross = hd >= pos * S
        out.add((reads, (r, hd, c, pos + cross, tuple(t[:S]), val if cross else buf)))
    return out


def rprog(W, n, pt):
    return [
        (
            ('t' if random.random() < pt else 'm'),
            random.randrange(W),
            (random.randrange(2), random.randrange(2)),
            (random.randrange(n), random.randrange(n)),
        )
        for _ in range(n)
    ]


random.seed(7)
for S, W, trials in ((2, 4, 4000), (4, 8, 1500)):
    # hostile states: any tags, any order, any head, pos, counter
    n = two = live = 0
    for _ in range(trials * 10):
        prog = rprog(W, 6, 0.4)
        if random.random() < 0.5:
            mem = tuple(
                (random.choice([(0, random.randrange(W)), (1, random.randrange(3 * S)), INF]), random.randrange(2))
                for _ in range(S)
            )
        else:
            a = sorted(random.sample(range(W), random.randrange(S + 1)))
            mem = tuple([((0, w), random.randrange(2)) for w in a] + [(INF, 0)] * (S - len(a)))
        st = (
            random.randrange(6),
            random.randrange(4 * S),
            random.randrange(3 * S),
            random.randrange(4),
            mem,
            tuple(random.randrange(2) for _ in range(S)),
        )
        o = succ(S, prog, st, tuple(random.randrange(2) for _ in range(S)), 2 * S + 1, random.randrange(4 * S))
        n += 1
        two += len(o) > 1
        live += len(o) == 1
    # honest chains against a direct simulation; junk on the tape past its length
    fit = good = over = overdead = rows = 0
    for _ in range(trials):
        prog = rprog(W, 6, random.choice((0.2, 0.5, 0.9, 1.0)))
        T = random.randrange(1, 6 * S)
        ln = random.randrange(T + 1)
        R = T // S + 2
        tape = [random.randrange(2) for _ in range((R + 2) * S)]
        m = {}
        r = hd = 0
        for c in range(T):
            kind, w, wr, nx = prog[r]
            if kind == 't':
                r = nx[tape[hd] if hd < ln else 0]
                hd += 1
            else:
                x = m.get(w, 0)
                m[w] = wr[x]
                r = nx[x]
        st = (0, 0, 0, 0, ((INF, 0),) * S, (0,) * S)
        dead = False
        for _ in range(R):
            o = succ(S, prog, st, tuple(tape[st[3] * S : (st[3] + 1) * S]), T, ln)
            rows += 1
            assert len(o) <= 1
            if not o:
                dead = True
                break
            p = st[3]
            st = next(iter(o))[1]
            assert st[3] - p in (0, 1)
        if len(m) <= S:
            fit += 1
            good += (
                not dead and st[0] == r and st[1] == hd and st[2] == T and {a[1]: v for a, v in st[4] if a != INF} == m
            )
        else:
            over += 1
            overdead += dead
    print(
        'S',
        S,
        'hostile',
        n,
        'two successors',
        two,
        'one',
        live,
        '| honest runs in space',
        fit,
        'equal to the RAM',
        good,
        '| over space',
        over,
        'dead',
        overdead,
        'rows',
        rows,
        flush=True,
    )
