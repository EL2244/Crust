"""Serac for large groups: two ways from one copied signer, beside f cheaters, to the key.

Run: python3 attacks-serac-large-copies.py

Left out: the premise that no process is copied. Parts 1 and 2 run the parties of the toy for this form at full size under all
rules, with the engine and key generation as one ideal part. There are seven holders, and holders 1 and 2 and the coordinator cheat.
A copy is a second process on the state of a signer, taken anew in each attempt.
1. Blocks. All signers open both stages on made-up replies, and copies and cheaters open them again under another challenge.
   A block has max(f', T // 2) + 1 openers, with f' = f + slots - 1. Each place of a block with no good opener is an equation
   on s2 = t - A s1. One copy serves on one slot at T = 2f + 1, over two signer sets that give it other blocks. Where a good
   opener stays, the cheaters try to read the two messages of the copy as a point of s2. Pads that they know are left out there.
2. Screen. A copy answers the reply to Screen first and lists its points of both screens, which the points of the cheaters
   complete. All signers are then told the replies that pass on a false low part, so a response opens outside the window.
   It shows on which side of the cut w - c s2 lies. With no copy the signer itself answers first.
3. The count for part 2, on values with the rounding of the parties: a logistic fit on the places within 900 of the cut, and the
   1,280 surest coefficients of s2 as equations on s1.
"""
import copy
import importlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_moulin_large_parties")).items() if not k.startswith("_")})
MIDDLE = np.full(768, q // 2)


def stages(w, al, who, number):
    """Top, a made-up reply with an admitted challenge, and both stages. Gives the challenge and the messages of the stages."""
    B, kit = w.att[al], w.att[al].kit
    B.x = {j: w.H[j].att[al] for j in who}
    w.each(al, "top", "d", lambda j: dict(ctx=b"", msg=b"m"), who)
    B.M, tops = formatted(b"", b"m"), (rng("top", al, number, i).integers(0, 16, 1536) for i in range(99))
    w1 = next(x for x in tops if admitted(w.challenge(al, x)))
    w.each(al, "reply_top", None, lambda j: dict(w1=w1), who)
    first = w.each(al, "low", "d", lambda j: {}, who)
    w.each(al, "reply_low", None, lambda j: dict(psi=MIDDLE), who)
    second = w.each(al, "low", "d", lambda j: dict(kit=kit), who)
    return w.challenge(al, w1), {j: first[j][0] | second[j][0] for j in who}


def rows_of(rho, by, places):
    """The factors of s1 in these places of by A s1."""
    columns = [times(by, mat_vec(matrix(rho), np.eye(1280, dtype=I)[256 * l], ZETAS)) % q for l in range(5)]
    turn = lambda v, r: np.r_[v[r::-1], -v[:r:-1]] % q
    return [np.concatenate([turn(x[p // 256 * 256 :][:256], p % 256) for x in columns]) for p in places]


def twin(w, j):
    return copy.deepcopy(w.H[j], {id(w.net): w.net, id(w.p): w.p})


def equations(w, S, copied, point):
    """Rows on s1 from one attempt, on whole blocks or, if point is set, on the point of the one copy."""
    al = w.new(S=S)
    w.att[al].kit = w.get("kit", S)
    w.approve(b"m", S)
    again = [j for j in S if j in copied or w.H[j].corrupt]
    twins = {j: twin(w, j) for j in again}
    c, sent = stages(w, al, S, 0)
    first, w.H = w.H, w.H | twins
    c2, other = stages(w, al, again, 1)
    w.H = first
    by = -16 * (c2 - c) % q
    gap = np.concatenate([w.add(sent | other, h, q) - w.add(sent, h, q) for h in (0, 1)]) % q
    if point:
        j, weight = copied[0], over(tuple(w.p.pts[x] for x in again), w.p.kap)[1][0]
        gap = sum(int(weight[again.index(x)]) * (times(by, w.H[x].store[w.kid]["pts"]["s2"]) % q) % q for x in (1, 2))
        for (h, b), m in other[j].items():
            own = int(w.p.w(w.p.run(S, b))[1][0, w.p.run(S, b).index(j)])
            gap[768 * h + np.flatnonzero(w.p.block == b)] += (m - sent[j][h, b]) % q * pow(own, -1, q) % q * int(weight[again.index(j)]) % q
    read = [b for b in range(w.p.T) if (copied[0] in w.p.run(S, b) if point else set(w.p.run(S, b)) <= set(again))]
    places = np.flatnonzero(np.isin(np.tile(w.p.block, 2), read))
    return rows_of(w.key.rho, by, places), (times(by, w.key.t) - gap)[places] % q, set(places // 256)


def solve(A, y):
    M = np.concatenate([A, y[:, None]], 1) % q
    for c in range(1280):
        p = c + int(np.argmax(M[c:, c] != 0))
        if M[p, c] == 0:
            return None
        M[[c, p]] = M[[p, c]]
        M[c] = M[c] * pow(int(M[c, c]), -1, q) % q
        M[c + 1 :, c:] = (M[c + 1 :, c:] - M[c + 1 :, c, None] * M[c, c:]) % q
    x = np.zeros(1280, I)
    for c in range(1279, -1, -1):
        x[c] = (M[c, 1280] - int((M[c, c + 1 : 1280] * x[c + 1 :] % q).sum())) % q
    return centred(x)


def short(rho, t, s):
    return s is not None and max(abs(s).max(), abs(centred(t - mat_vec(matrix(rho), s % q, ZETAS))).max()) <= 4


def blocks(slots, copied, sets, point=False):
    """Whether s1 and t - A s1 come out short, and how."""
    w, A, y, met = World(Net(slots), M=7, f=2, T=5, kap=slots), [], [], set()
    for count, S in enumerate(sets, 1):
        rows, side, on = equations(w, S, copied, point)
        A, y, met = A + rows, np.r_[y, side].astype(I), met | on
        cut = np.linspace(0, len(A) - 1, min(len(A), 1600)).astype(int)
        if len(A) >= 1280 and short(w.key.rho, w.key.t, solve(np.array(A)[cut], y[cut])):
            return True, f"the key after {count} attempts"
    return False, f"no key in {count} attempts, with rows on {len(met)} polynomials of s2"


def screens(slots, S, j, copied, tries, drop=()):
    """Responses that open, those outside the window, places near the cut, crossings, and sides that are read as c s2 puts them."""
    w, seen = World(Net(100 + slots, drop), M=7, f=2, T=len(S), kap=slots), np.zeros(5, int)

    def low(v, B, h):
        B.whole = np.r_[getattr(B, "whole", v[:0]), v]
        return np.clip(v, 4000, q - 4000)

    def replies(told, B):
        al = next(a for a in w.att if w.att[a] is B)
        if not copied and j not in B.lists:
            return told
        tag = xor(m[j] for m in B.echo.values() if j in m)
        out = must(twin(w, j).reply_screen(al=al, tag=tag, eF=told[0], eW=told[1])) if copied else B.lists[j]
        by = over(tuple(w.p.pts[x] for x in (j, 1, 2)), w.p.kap)
        mu = [at(by, [out["list"][i]] + [w.H[x].att[al]["n"]["FW"[i]][1] for x in (1, 2)], 4 * i)[0].astype(I) for i in (0, 1)]
        return -mu[0] % q, -mu[1] % 16

    w.approve(b"m", S)
    for _ in range(tries):
        try:
            order = {} if copied else dict(order=[[j], [x for x in S if x != j]])
            B = w.attempt(b"m", dict(low=low, e=replies) | order, None, w.new(S=S), S)
        except Stop:
            continue
        if B and B.shown:
            v = (mat_vec(matrix(w.key.rho), B.z % q, ZETAS) - times(B.c, w.key.t)) % q
            arc = (q - (16 * v - B.whole) % q - B.whole - B.w1) % 16
            crossed, near = arc != np.bincount(arc).argmax(), centred(B.whole)
            moved = near + 16 * centred(times(B.c, w.key.s2) % q)  # the judge
            at_cut = abs(near) < 900
            seen += 1, B.outside, at_cut.sum(), crossed[at_cut].sum(), (crossed == ((near < 0) != (moved < 0)))[at_cut].sum()
    return seen


def top(want, g):
    """The top that three dealers and the reply J give for a number whose low part is want."""
    J, xi = g.integers(0, 2**r2, len(want)) * 2 ** (r_ - r2), g.integers(0, q, (3, len(want)))
    xi[0] = (want - 16 * OM * J - xi[1:].sum(0)) % q
    digits = (((-xi % 16 << b_) + (np.minimum(xi + xi // 1023, 2**23 - 1) >> 23 - b_)).sum(0) % 2 ** (b_ + 4)) >> b_ + 4 - r2
    return ((digits + (J >> r_ - r2)) >> r2 - 4) % 16


def fitted(attempts, g):
    """Right coefficients of s2, false ones among the surest, and whether these give the key. Nine attempts in ten release, as in part 2."""
    far, key, found = g.integers(5000, q - 5000, 99), new_key(attempts), []
    for s2 in key.s2.reshape(6, 256):
        n = round(attempts * 0.9 * 256 * 1800 / q)
        c, low = np.zeros((n, 256)), g.integers(-900, 900, n)
        np.put_along_axis(c, np.argpartition(g.random((n, 256)), 49)[:, :49], g.choice([-1.0, 1.0], (n, 49)), 1)
        crossed = (-(low % q) - top((low + 16 * (c @ s2).astype(I)) % q, g) - (-far - top(far, g))[0]) % 16 != 0
        y, X, b = 1.0 * (crossed == (low < 0)), np.c_[c * 16 / 50, low / 50, np.ones(n)], np.zeros(258)
        for _ in range(25):
            p = 1 / (1 + np.exp(-np.clip(X @ b, -30, 30)))
            b += np.linalg.solve((X * (p * (1 - p))[:, None]).T @ X + 1e-3 * np.eye(258), X.T @ (y - p) - 1e-3 * b)
        found += list(np.clip(b[:256] / b[256], -4, 4))
    near = np.rint(found).astype(I)
    sure = np.argsort(abs(found - near))[:1280]
    s = solve(np.array(rows_of(key.rho, np.eye(256, dtype=I)[0], sure)), (key.t - near)[sure] % q)
    return int((near == key.s2).sum()), int((near != key.s2)[sure].sum()), short(key.rho, key.t, s)


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)


print("1. Blocks that open twice, with five signers")
ONE, TWO = ([(0, 1, 2, 5, 6), other] * 2 + [(0, 1, 2, 5, 6)] for other in ((1, 2, 3, 4, 5), (1, 2, 3, 5, 6)))
for text, args, want in (("one slot, three openers, one copy, two signer sets", (1, (5,), ONE), True), ("the same on one signer set", (1, (5,), ONE[:1] * 5), False),
                         ("two slots, four openers, two copies", (2, (5, 6), TWO), True)):
    got, how = blocks(*args)
    check(f"{text}: {how}", got == want)
pad = Holder.pad
for text, views in (("two slots, one copy, read as a point", True), ("the same if pads read no view", False)):
    Holder.pad = lambda s, x, group, n, mod, view, *label, run=None: pad(s, x, () if s.corrupt else set(group) - {1, 2}, n, mod, view if views else None, *label, run=run)
    got, how = blocks(2, (5,), TWO[:2], True)
    check(f"{text}: {how}", got != views)
Holder.pad = pad

print("2. Screen: responses that open, those outside the window, places near the cut, crossings, and sides that are read right")
for text, args in (("two slots, five signers, 200 attempts", (2, (1, 2, 3, 5, 6), 5, True, 200)), ("the copy is a keeper, 12 attempts", (2, (0, 1, 2, 3, 5), 0, True, 12)),
                   ("one slot, seven signers, 12 attempts", (1, tuple(range(7)), 5, True, 12))):
    got = screens(*args)
    check(f"{text}: {got.tolist()}", got[1] > 0 and got[4] >= 0.95 * got[2] and (got[3] > 0 or args[4] < 200))
check(f"no copy, 12 attempts: {(got := screens(2, (1, 2, 3, 5, 6), 5, False, 12)).tolist()}", got[1] == 0)
check(f"the same if the second view does not read the replies: {(got := screens(2, (1, 2, 3, 5, 6), 5, False, 12, ['e in the view'])).tolist()}", got[1] > 0)

print("3. Right coefficients of s2, of 1536, false ones among the 1280 surest, and the key from these in one try")
for e in (17, 18, 19):
    right, false, key = fitted(2**e, np.random.default_rng(e))
    check(f"after 2^{e} attempts: {right}, {false}, {'the key' if key else 'no key'}", key == (false == 0) and (e == 18 or key == (e == 19)))
