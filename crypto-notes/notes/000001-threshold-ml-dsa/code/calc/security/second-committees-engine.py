#!/usr/bin/env python3
"""The engine on seeds beside second committees: counts and terms of proofs/second-committees-seeds.md, section 2.

Command: python3 calc/security/second-committees-engine.py   (from code/; exit code 0 if each case ends as wanted)

Part 1: what stores that were read and ML-KEM seeds that fall after the erasure open in a recorded set-up.
Part 2: a search over all commands to one honest holder of a true share, for each rule on admitting a set-up.
Part 3: the terms for keys, in base-2 logarithms.
"""
import sys
from collections import deque
from itertools import combinations
from math import ceil, comb, cosh, log, log2, sinh, sqrt

ok = True


def want(name, got, wanted):
    global ok
    ok &= got == wanted
    print(f"{name}: {got} {'ok' if got == wanted else 'WRONG'}")


# Part 1
def makers(n, u):
    rest = [j for j in range(n) if j not in u]
    return rest[sum(u) % len(rest)], rest[(sum(u) + 1) % len(rest)]


def pair_known(a, b, read, late, coins_kept):
    if a in read or b in read:
        return True
    return (a in late or b in late) if coins_kept else (a in late and b in late)


def seed_known(n, u, read, late, coins_kept):
    held = [j for j in range(n) if j not in u]
    m, _ = makers(n, u)
    return any(j in read for j in held) or any(pair_known(m, v, read, late, coins_kept) for v in held if v != m)


def cases(n, e, x):
    for read in combinations(range(n), e):
        rest = [j for j in range(n) if j not in read]
        for late in combinations(rest, x):
            yield set(read), set(late)


def proof_stands(n, f, read, late, coins_kept):
    """Each set U of f that holds all read and all late lines but one has a hidden seed and hidden pairs outside it."""
    c = read | set(sorted(late)[1:])
    for more in combinations([j for j in range(n) if j not in c], f - len(c)):
        u = c | set(more)
        out = [j for j in range(n) if j not in u]
        if seed_known(n, u, read, late, coins_kept) or any(pair_known(a, b, read, late, coins_kept) for a, b in combinations(out, 2)):
            return False
    return True


def all_open(n, f, read, late):
    return all(seed_known(n, set(u), read, late, False) for u in combinations(range(n), f))


print("late falls: e stores are read, x machines fall after their erasure")
shapes = ((3, 1), (4, 1), (5, 2), (7, 2), (7, 3), (9, 4), (10, 3))
for n, f in shapes:
    good = all(proof_stands(n, f, r, l, False) for e in range(f + 1) for r, l in cases(n, e, f - e + 1))
    want(f"  {f} of {n}: e + x = f + 1 with x >= 1 keeps a hidden seed and hidden pairs", good, True)
for n, f in shapes[:3]:
    want(f"  control, {f} of {n}, the 64 bytes of the run are kept", all(proof_stands(n, f, r, l, True) for r, l in cases(n, f, 1)), False)
for n, f in shapes:
    least = [next(x for x in range(n - e + 1) if any(all_open(n, f, r, l) for r, l in cases(n, e, x))) for e in range(f + 1)]
    print(f"  {f} of {n}: least x that opens all seeds, for e = 0 to f: {least}")
    ok &= least[f] == 2 and least[0] == n

# Part 2
# The holder stores a true share under the digest of the list L. A set-up has an origin, a name and a digest.
# It is open if the adversary knows all its seeds, and the search ends when an open one is admitted.
SETUPS = {
    "run on L": ("run", "n", "L", False),
    "run on a stranger, own digest": ("run", "n1", "S", True),
    "run on a stranger, digest of L": ("run", "n2", "L", True),
    "deal by another under the name n": ("other", "n", "L", True),
    "deal by another under a new name": ("other", "n3", "L", True),
}


def search(origin, tied, filing, formed):
    start = (frozenset(), None)
    seen, todo = {start: ()}, deque([start])
    while todo:
        state = todo.popleft()
        held, admitted = state
        steps = []
        for s, (_, name, digest, _) in SETUPS.items():
            if s in held or (tied and s == "run on a stranger, digest of L") or (formed and s == "deal by another under the name n"):
                continue
            if filing and any(SETUPS[h][1] == name for h in held):
                continue
            steps.append((s, (held | {s}, admitted)))
        if admitted is None:
            for s in sorted(held):
                who, name, digest, _ = SETUPS[s]
                if digest == "L" and (who == "run" if origin else name == "n"):
                    steps.append(("admit " + s, (held, s)))
        for act, nxt in steps:
            if nxt not in seen:
                seen[nxt] = seen[state] + (act,)
                if nxt[1] and SETUPS[nxt[1]][3]:
                    return seen[nxt]
                todo.append(nxt)
    return None


print("admitting a set-up for a true share: a schedule that admits an open set-up")
want("  by origin, the digest fixes the keys, a dealt name is formed", search(True, True, True, True), None)
want("  the same with no filing by name", search(True, True, False, True), None)
want("  by origin, a dealt name is told", search(True, True, True, False), None)
want("  by the name of the true run, a dealt name is formed", search(False, True, True, True), None)
for name, rule in (("by origin, the digest is free", (True, False, True, True)), ("by the name of the true run, a dealt name is told", (False, True, True, False))):
    found = search(*rule)
    want("  " + name, found is not None, True)
    print("     ", "; ".join(found))

# Part 3
q, p, DEL = 8380417, 1021, -512.0


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def root(x, e):
    return 2 * add(x, e / 2)


def up(x):
    return "%.1f" % (ceil(min(x, 0) * 10 - 1e-9) / 10)


def c_d(D):
    ln = D * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 80))


def hc(eps, Q, D, n, w=2**20, nu=2**16):
    s = add(Q, n)
    g = add(eps / 2, (log2(w * nu + 2) + s + DEL) / 2)
    lam = (log2(nu + 1) + s + DEL) / 2
    a = add(1 + g + (D + Q) / 2, n + lam)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)


def bounds(Q, D, nct, npk, ndec, nk, priced, named=False):
    """Oracle terms of the engine with Yedoma's rings: static, and under falls with pads set late."""
    n, nb, ns, qt = 100, 62, 67, 76
    lq, lp = log2(q), log2(p)
    s = add(Q, n)
    u, v, th = (D + Q) / 2 - 128, s / 2 - 128, 2 * add(1 + (D + Q) / 2, n / 2)
    call, link = log2(14) + add(-256, -11 * lq, -26 * lp), add(-9 * lq, log2(q + 1) + 43 - 256, -20 * lp)
    sw = s + ns + DEL
    luck = root(sw / 2, add(hc(call, Q, D, n), hc(-255, Q, D, n), n + ns + DEL, sw))
    col = 2 + 2 * add(1.5 + (D + Q) / 2, n / 2) + s + DEL
    rest = add(col, qt + add(-256, -256, -11 * lq), log2(1.02) + nb + link, -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, e: add(luck, root(x0, add(e0, e1, root(x, e))))
    kem = nct + (2 + 2 * u if priced else -1e9)
    ora = log2(3) + th - 256
    late = wrap(kem, add(2 + u, 0.5 + add(npk, ndec) + v), add(rest, ora, add(log2(5) + n, 2 * nct) - 256))
    drawn = wrap(kem, add(1.5 + u + npk / 2, 0.5 + v + npk / 2), add(rest, ora, n - 256, add(1 + n + npk, 1 + s + npk, 2 * npk - 1, n + nct) - 256))
    if named:
        late = drawn = wrap(kem, -1e9, add(rest, ora, 1 + th - 256))
        a = 2 + Q - 256 + 0.01
        xk, ek = add(log2(c_d(D)) + kem / 2, 2 + (D + a) / 2), add(1 + kem, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))
    else:
        xk, ek = add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256)
    x1 = add(1.5 + u, v + npk / 2, 1 + u, v + nk / 2, x0)
    e1 = add(2 + n - 256, s + add(npk, nk) - 256, 2 * add(npk, nk) - 256, e0)
    return late, drawn, wrap(ek, add(xk, x1), add(e1, rest))


print("terms for keys, 8 of 25, Q = 2^128")
N, f = 25, 8
one, sets = log2(N * (N - 1)), log2(comb(N, f))
r = bounds(128, 64, one, one, one, sets, False)
want("  control, one set-up, as printed in Table 4 of the quantum file (static, pads set late)", (up(r[0]), up(r[2])), ("-54.8", "-49.3"))
r = bounds(128, 64, one, one, one, sets, True)
want("  control, the same priced", (up(r[0]), up(r[2])), ("-52.4", "-43.5"))
want("  control, a wrong count of ciphertexts is seen", up(bounds(128, 64, one + 1, one, one, sets, False)[2]) == "-49.3", False)
rows = (
    ("one list, one set-up", log2(N), one, 0),
    ("2^10 keys, each in 4 lists, 16 processes at a line", 10, 10 + 2 + 4 + log2(N - 1), log2(2**10 * 4 / N * 16)),
    ("2^20 keys, the same", 20, 20 + 2 + 4 + log2(N - 1), log2(2**20 * 4 / N * 16)),
    ("2^10 keys, R_1 = 2^20 and no cap on lists", 10, 10 + 20 + log2(N - 1), 20),
)
for name, nek, nct, r1 in rows:
    npk = one + r1
    print(f"  {name}: cells {nct:.1f}, made {npk:.1f}, failures {nct - 174.8:.1f}, equal keys {2 * nek - 250:.1f}")
    for D in (40, 64):
        for priced in (False, True):
            cells = []
            for outer in (-1e9, 32, 64):
                b = bounds(128, D, nct, npk, add(npk, outer + log2(N - 1)), r1 + sets, priced)
                cells.append(up(b[0]))
            m = bounds(128, D, nct, npk, npk, r1 + sets, priced, True)
            print(f"      D = 2^{D}{', priced' if priced else ''}: static, first form, beside 0, 2^32, 2^64 outer processes {' '.join(cells)};"
                  f" second form {up(b[1])}; named {up(m[0])}; under falls {up(b[2])}, named {up(m[2])}; search on challenges {D + 128 - 225}")
for name, k, priced, named in (("static, second form", 1, False, False), ("under falls", 2, False, False), ("under falls, priced", 2, True, False), ("the same, named", 2, True, True)):
    first = next(x / 10 for x in range(600) if bounds(128, 64, one + x / 10, one + x / 10, one + x / 10, x / 10 + sets, priced, named)[k] > -33)
    print(f"  one set-up for each list, D = 2^64: {name} passes the search at 2^{first} set-ups")
for keys, cells in (("keys for one list", one), ("2^10 lasting keys, c = 24 R_1", 10 + log2(N - 1))):
    for name, k, priced, named in (("static, second form", 1, False, False), ("under falls", 2, False, False), ("under falls, priced", 2, True, False), ("the same, named", 2, True, True)):
        at = [next(x / 100 for x in range(6000) if bounds(128, 64, cells + x / 100, one + x / 100, one + x / 100, x / 100 + sets, priced, named)[k] > search)
              for search in (192 - 225, 194 - log2(comb(256, 49) * 2**49))]
        print(f"  {keys}, D = 2^64: {name} passes D Q / 2^225 at 2^{at[0]:.2f} set-ups, and 4 D Q over the number of challenges at 2^{at[1]:.2f}")
print("a guess of list and set, bits: ", end="")
print(", ".join(f"{ff} of {nn} among 2^{nl} lists {nl + log2(sum(comb(nn, j) for j in range(ff + 1))):.1f}" for nn, ff in ((5, 2), (25, 8)) for nl in (0, 10)))
print(f"a guess of machines, 17 that never fall among 2^10: {log2(comb(1024, 17)):.1f} bits")
sys.exit(0 if ok else 1)
