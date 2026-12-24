"""What copied signers show in robust Frazil (security/randomness-seeds.md), on the toy of proofs/frazil-robust.md.

Run:  python3 randomness-frazil-robust.py   (about three minutes)

A copy is a second process on the state of an honest party. Plays 1 to 5 must work on the form as printed, and 1, 3, 4 and 5 must fail under the rules that mend them.
Play 6 adds the lock of a batch to the toy. On known bytes it must work on a variant that takes them as drawn, and must fail on the form as printed, which takes them under an own key. With a copy it works on the form as printed.
Plays 7 and 8 run on values. Gates, checks of batches and the values e_u are ideal, as in the toy. The audit set enters at the commit of the tally, where the proof file names it in the reply to round 1 of the run for u.
"""
import copy
import importlib
import inspect
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import mpmath  # noqa: F401
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
T0, T1, T2 = (importlib.import_module("_names_tables" + x) for x in ("", "_party", "_lead"))
globals().update({k: v for k, v in vars(T2).items() if not k.startswith("_")})

bad, TESTS, KEY, PLAIN = [], [], Key(np.random.default_rng(77)), T0.places
s1 = KEY.s[:1280]
text = inspect.getsource(PLAIN).replace('w(("xi", coin, l), (l,))', 'w(("xi", coin, l, V["d1"], tuple(V["kappa"])), (l,))').replace('w(("lam", coin, l, t))', 'w(("lam", coin, l, t, V["d1"], tuple(V["kappa"])))')
space = dict(vars(T0))
exec(text, space)
VIEW = space["places"]
scaled_piece = lambda seed, kit: int(scaled(res(seed, ("mask", kit), 1, PP), PP, 2 ** RING, res(seed, ("coin", ("mask", kit)), 1, PP))[0])


class Guarded(Signer):
    """Rules: view (keys of the coin read the list and the reported coin), chain (bare points need the chain value), tag (a pass needs tags of all), salt (salts from a key)."""

    def step(s, coin, reply, count):
        L = s.lists.get(coin)
        if "view" in s.W.rules and L is not None and L["kappa"] is None:
            L["ch"] = H("chain", L["d1"], s.j, s.own(("xi", coin, s.j, L["d1"], tuple(reply))))
        return super().step(coin, reply, count)

    def shown(s, coin, i, key, ch, seed=None):
        if "chain" in s.W.rules:
            TESTS.append((s.held.get(coin) or s.lists.get(coin))["under"].get(i) == ch)
            if not TESTS[-1]:
                return None
        return super().bare(coin, i, key, seed)

    def bare(s, coin, i, key, seed=None): return s.shown(coin, i, key, s.W.chat.get(s.j), seed)

    def mark(s, rid, l): return kval(s.pair[l], "pass", s.tally[rid]["g"], s.j, l)

    def verdict(s, rid, entries, tags=None):
        tags = {l: s.W.p[l].mark(rid, s.j) for l in entries if l != s.j} if tags is None else tags
        if "tag" in s.W.rules and any(tags[l] != kval(s.pair[l], "pass", s.tally[rid]["g"], l, s.j) for l in tags):
            s.tally[rid]["passed"] = False
            return False
        return super().verdict(rid, entries)

    def root(s, names):
        if "salt" in s.W.rules:
            s.rng = np.random.default_rng(int.from_bytes(H("salt", s.known(RK, ("own", s.j), ()), s.W.kid, s.j, names)[:16], "little"))
        return super().root(names)

    # The lock of a batch. Items wait until the party is ready.
    def note(s, name, names, drawn, derived):
        s.locks[name] = t = dict(state="noted", held={x: s.items.pop(x) for x in names}, bytes=H("lock bytes", s.known(RK, ("own", s.j), ()), name, drawn) if derived else drawn)
        s.items.update({x: dict(state="spent") for x in names})
        return H("lock", name, s.j, t["bytes"])

    def lock(s, name):
        t = s.locks[name]
        if t["state"] == "noted" and s.tally[name]["passed"]:
            t["state"] = "locked"
            return t["bytes"]

    def ready(s, name, notes, shown):
        t = s.locks[name]
        if t["state"] == "locked" and all(H("lock", name, l, shown[l]) == x for l, x in notes.items()):
            t["state"] = "ready"
            s.items.update(t["held"])
        return t["state"] == "ready"

    def open_batch(s, name):
        t = s.locks[name]
        if t["state"] == "noted":
            t["state"] = "dead"
            return s.claims(t["held"])

    def claims(s, names):
        """Points of the nonces and of the scaled masks of kits, which places of a batch read."""
        R = Ring("G", n=RING)
        return {x: (s.xpoint(x, "x1"), s.xpoint(x, "x2")) if x[1] == "attempt" else R.sum(R.mul(R.wt(U, s.j, 0), (scaled_piece(y, x) % 2 ** RING, 0, 0)) for U, y in s.seeds.items()) for x in names if x[1] != "coin"}

    def twin(s, seed):
        t = copy.copy(s)
        t.items, t.lists, t.held, t.tally, t.locks = (copy.deepcopy(x) for x in (s.items, s.lists, s.held, s.tally, s.locks))
        t.rng = np.random.default_rng(seed)
        return t


class Showing(Lead):
    """The coordinator shows the chain value of the opened position with each request for lane sums or bare points."""

    def tested(c, R, i, pts):
        c.W.chat = R["chat"]
        return super().tested(R, i, pts)


def land(N, f, corrupt, seed, rules):
    T0.places = T1.places = T2.places = VIEW if "view" in rules else PLAIN
    W = Land(N, f, set(corrupt), seed, KEY)
    W.rules, W.chat = set(rules), {}
    for p in W.p.values():
        p.__class__, p.locks = Guarded, {}
        p.approved |= {b"m%d" % i for i in range(400)}
    return W, Showing(W, seed=seed)


def signed(W, c, S_, hit, start=0):
    """Lists of one position until one passes. Gives the record, the response and snapshots of the hit parties after List."""
    for i in range(start, start + 60):
        A, _ = c.batch(K=lambda A: ())
        R = c.start(S_, b"m%d" % i, c.coins[-1], [(A[0], c.kits[-1])])
        snap = {j: W.p[j].twin(i) for j in hit}
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0):
            R["true"] = dict(R["chat"])
            return R, c.lanes(c.points(R, 0)), snap


def false_coin(W, R, p, n):
    """A copy is told a false coin and any number, and is then shown the keys of the true run. Gives the challenge and the bare points."""
    for e in range(1, 50):
        kappa, t = [R["kappa"][0] ^ (1000 * n + e), R["kappa"][1]], p.twin(e)
        if t.step(R["coin"], kappa, 1) != "none":
            t.step(R["coin"], [12345], 0)
            return t.lists[R["coin"]]["pick"][0][3], t.shown(R["coin"], 0, R["keys"][0][p.j], R["true"][p.j])


count = lambda v: int((centre(v % Q, Q) == s1).sum())


def bare(N, f, corrupt, hit, seed, rules):
    """One resumption of each hit signer on one false coin, beside the cheaters."""
    W, c = land(N, f, corrupt, seed, rules)
    R, v, snap = signed(W, c, tuple(range(1, 2 * f + 2)), hit)
    got = {j: false_coin(W, R, snap[j], 0) for j in hit}
    if any(x[1] is None for x in got.values()):
        return 0
    cs = got[hit[0]][0]
    pts = {**{j: x[1] for j, x in got.items()}, **{j: W.p[j].resp(R["pos"][0][0], cs) for j in corrupt}}
    return count(divide((v - c.plain(pts)) % Q, R["pick"][0][3] - cs))


def no_copy(N, f, corrupt, j, seed):
    """The same requests to the one process, after the true run."""
    W, c = land(N, f, corrupt, seed, ())
    R, v, _ = signed(W, c, tuple(range(1, 2 * f + 2)), ())
    t = W.p[j]
    t.step(R["coin"], [R["kappa"][0] ^ 1, R["kappa"][1]], 1)
    x = t.bare(R["coin"], 0, R["keys"][0][j])
    pts = {j: x, **{l: W.p[l].resp(R["pos"][0][0], R["pick"][0][3]) for l in corrupt}}
    return int((c.plain(pts) != v).sum())


def apart(N, f, corrupt, hit, seed, rules):
    """Each hit signer is copied on a list and a batch of its own, f + 1 times. Its points of s1 show, and they add up."""
    W, c = land(N, f, corrupt, seed, rules)
    n, pts = f + 1, {l: W.p[l].lanes for l in corrupt}
    for k, j in enumerate(hit):
        R, v, snap = signed(W, c, tuple(range(1, 2 * f + 2)), (j,), 60 * k)
        true, rows = W.p[j].shown(R["coin"], 0, R["keys"][0][j], R["true"][j]), []
        for t in range(n):
            cs, x = false_coin(W, R, snap[j], t)
            if x is None:
                return 0
            rows.append((rotations(R["pick"][0][3] - cs) % Q, (true - x) % Q))
        pts[j] = {}
        for l in range(5):
            at = [m for m in range(256) if m % n == 0]
            m, b = np.concatenate([r[at] for r, _ in rows])[:256], np.concatenate([y[256 * l:256 * l + 256][at] for _, y in rows])[:256]
            pts[j][256 * l % n, l] = solve(m, b).ravel()
    out = []
    for l in range(5):
        s = 256 * l % n
        p = {j: (x[s, l] if isinstance(x, dict) else x[s][256 * l:256 * l + 256]) for j, x in pts.items()}
        out.append(sum(lagrange(j, tuple(p), Q, W.lanes[s]) * y % Q for j, y in p.items()) % Q)
    return count(np.concatenate(out))


def audit(N, f, corrupt, seed, rules, rewind=True):
    """A copy reveals its entry of the tally on a false audit set. A second copy passes on entries made to fit, and opens the attempt that the others sign."""
    W, c = land(N, f, corrupt, seed, rules)
    S_ = tuple(range(1, 2 * f + 2))
    for i in range(60):
        snap = {}
        for j, p in W.p.items():
            p.tally_commit = lambda rid, K, p=p: (snap.setdefault(p.j, p.twin(i)), Guarded.tally_commit(p, rid, K))[1]
        A, _ = c.batch(K=lambda A: ())
        for p in list(W.p.values()) + list(snap.values()):
            p.__dict__.pop("tally_commit", None)
        a = A[0]
        R = c.start(S_, b"m%d" % i, c.coins[-1], [(a, c.kits[-1])])
        c.step(R, 1), c.step(R, 0)
        if c.open(R, 0):
            break
    v, rid = c.lanes(c.points(R, 0)), a[0]
    j = next(l for l in W.members(a) if l not in corrupt)
    one, two = snap[j].twin(1), snap[j].twin(2)
    one.tally_commit(rid, (a,))
    m = one.reveal(rid, b"any")[0] if rewind else kval("a guess")
    h, g, rest = two.tally_commit(rid, (a,)), H(rid, (a,)), [l for l in W.all if l != j]
    ent = {l: (m if l == rest[0] else 0, bytes(32)) for l in rest}
    ent[j] = two.reveal(rid, H("troot", [h if l == j else H("commit", rid, g, l, *ent[l]) for l in W.all]))
    tags = {l: kval(W.p[l].pair[j], "pass", g, l, j) if l in corrupt else W.p[l].mark(rid, j) for l in rest}
    if not two.verdict(rid, ent, tags):
        return 0
    pts = {j: two.after(rid, [a])[a]["mu"], **{l: W.p[l].src(("mu", a), 1280, Q) for l in corrupt}}
    mu = sum(lagrange(l, tuple(pts), Q) * x % Q for l, x in pts.items()) % Q
    return count(divide((v - mu) % Q, R["pick"][0][3]))


def named(N, f, seed, rules):
    """Nobody cheats and the coordinator is honest. After the roots a copy from before the pass, on new bytes, answers in place of party 2."""
    W, c = land(N, f, (), seed, rules)
    p = W.p[2]

    def swap(rid, K):
        p.rng = np.random.default_rng(seed + 999)
        A = [x for x in p.items if x[0] == rid and x[1] == "attempt"]
        p.items.update({a: dict(state="new") for a in A})  # the copy holds the attempts as they stood before the roots
        p.root(A)
        return Guarded.tally_commit(p, rid, K)
    p.tally_commit = swap
    try:
        c.batch()
    except Event:
        pass
    return int(c.named == {2})


def masks_known(m, seed, known=True, key=False):
    """Values only. The masks of kits are known, so masked values give u of a nonce, which is then released. Wrong ones among the 1,280 coefficients of s2 that least squares puts nearest to an integer, or with key the right coefficients of s1 that these and t give."""
    rng, C = np.random.default_rng(seed), Consts(3, 1, 3, 3, 4)
    step, var = (C.k1 * Q / 2 ** 17, C.k2 * Q / 2 ** 16), (8 / 3, 8)
    noise = (2 * C.V1, 2 * C.V2 + 2 * (Q / 2 ** C.r) ** 2 / 12)      # two honest members of a panel, and their cut digits
    ft = lambda x: np.fft.fft(x.reshape(-1, 256) * TW)
    X, U = [], []
    while len(X) < m:
        x, c = C.nonce(rng), np.zeros(256, np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice((-1, 1), 49)
        nu, cut = times(c, KEY.s), (slice(0, 1280), slice(1280, 2816))
        theta = -sum((2 * d * x[p] @ nu[p] + nu[p] @ nu[p]) / (2 * v * d * d) for p, d, v in zip(cut, step, var))
        if rng.random() < np.exp(theta - 0.532):
            z = [d * x[p] + rng.normal(0, n ** .5, len(x[p])) + nu[p] for p, d, n in zip(cut, step, noise)]
            est = [y / d * v / (v + n / d ** 2) * w for y, d, v, n, w in zip(z, step, var, noise, (1, 2))]
            X.append(np.concatenate([ft(est[0]), ft(est[1]), ft(c)]))
            U.append(ft(KEY.u(x if known else C.nonce(rng)))[0])
    X, U = np.array(X), np.array(U)
    S = np.array([np.linalg.lstsq(X[:, :, k], U[:, k], rcond=None)[0] for k in range(256)]).T.conj()
    got = np.clip((np.fft.ifft(S[5:11]) * TW.conj()).real.ravel(), -4, 4)
    best = np.argsort(abs(got - np.rint(got)), kind="stable")[:1280]
    if key:
        return count(solve((KEY.A.low.astype(np.int64) + (KEY.A.high.astype(np.int64) << 11))[best] % Q, (KEY.t[best] - np.rint(got[best]).astype(np.int64)) % Q).ravel())
    return int((np.rint(got) != KEY.s[1280:])[best].sum())


def lock(N, f, corrupt, hit, seed, derived, copied):
    """The lock on top of the toy, in a second batch. Each hit party, or its copy from before the verdict, gets a false list, fails and opens its points, while the others lock. With no copy the adversary shows the bytes that a hit party drew.
    Gives the distance, in steps of 2^-22, between the number under the mask of a kit of this batch and what the coordinator reads off the masked value, and the right places of the listed nonce if it is of this batch too."""
    W, c = land(N, f, corrupt, seed, ())
    A, pts = c.batch(K=lambda A: ())[0], {}

    def batch(P, rid, *counts):
        names, name, drawn = Land.batch(W, P, rid, *counts), H("check", rid), {l: W.rng.bytes(32) for l in P}
        W.prep[name] = P
        notes = {l: W.p[l].note(name, names, drawn[l], derived) for l in P}
        root = H("troot", [W.p[l].tally_commit(name, ()) for l in P])
        true = {l: W.p[l].reveal(name, root) for l in P}
        failed = {j: W.p[j].twin(j) if copied else W.p[j] for j in hit}
        for j, p in failed.items():
            p.verdict(name, {l: (m ^ (l != j), salt) for l, (m, salt) in true.items()})
            pts[j] = p.open_batch(name)
        shown = {l: W.p[l].verdict(name, true) and W.p[l].lock(name) for l in P}
        for j in (j for j in hit if not copied):      # the drawn bytes, under the part of the own key that cheaters know
            key = RK.sum(RK.draw(x, ("own", j)) for U, x in W.p[j].seeds.items() if any(U in W.p[i].seeds for i in corrupt))
            shown[j] = H("lock bytes", key, name, drawn[j]) if derived else drawn[j]
        pts.update({l: W.p[l].claims(names) for l in corrupt})
        c.ready = [l for l in P if W.p[l].ready(name, notes, shown)]
        return names
    W.batch = batch
    try:
        A = c.batch(K=lambda A: ())[0]
    except Event:      # a party that is not ready sends no root, so the attempts of this batch serve nobody
        pass
    if not c.ready:
        return "not ready"
    a, k, n, R_ = A[0], c.kits[-1], 2 ** RING, Ring("G", n=RING)
    try:
        R = c.start(tuple(sorted((c.ready + list(hit))[:W.T])), b"m0", c.coins[0], [(a, k)])
    except Event:
        return "no list"
    c.step(R, 1)
    seen = {U: x for l in corrupt for U, x in W.p[l].seeds.items()}
    hidden = (R_.at({l: x[k] for l, x in pts.items()}, 0)[0] - sum(scaled_piece(x, k) for x in seen.values())) % n
    guess = sum(int(res(x, ("mask", k), 1, PP)[0]) for x in seen.values()) + PP * hidden // n + (PP * W.pub[k]["eo"] + n // 2 >> RING)
    ch, w = R["pick"][0][3:]
    true = (ch @ KEY.u(W.truth[a])) / 2 ** 17 + (w @ KEY.gam) / (2 * W.C.k1 * Q)
    gap = abs(((R["reply"][0] - guess) % PP / PP - true + .5) % 1 - .5) * n
    out = "within 2" if gap < 2 else "within 8" if gap < 8 else "far"
    if a in pts[hit[0]]:
        x = [centre(sum(gmul(y[a][t], np.array(gwt(tuple(u for u in pts if u != l), 0, l, m)), m)[:, 0] for l, y in pts.items()) % 2 ** m, 2 ** m) for t, m in enumerate((17, 16))]
        out += " and %d" % (np.concatenate(x) == W.truth[a]).sum()
    return out


def solved(m, nonces, seed, known=True):
    """Values only. Numbers under known masks, each off by up to 2^-22. With m on each of some hidden nonces, wrong coefficients of u; with m on known nonces (nonces = 0), wrong coefficients of the key."""
    rng, C, rows, out = np.random.default_rng(seed), Consts(3, 1, 3, 3, 4), [], []
    xs = [C.nonce(rng) for _ in range(nonces)]
    for i in range(m * max(nonces, 1)):
        x, c = xs[i // m] if nonces else C.nonce(rng), np.zeros(256, np.int64)
        c[rng.choice(256, 49, replace=False)] = rng.choice((-1, 1), 49)
        adj = np.concatenate([c[:1], -c[:0:-1]])
        auto = times(c, adj)[:128]
        w = np.concatenate([auto[:1], 2 * auto[1:]])
        rows.append(np.concatenate([np.kron(np.arange(nonces) == i // m, c) if nonces else np.concatenate([times(adj, x[:1280]), 2 * times(adj, x[1280:])]), w]))
        out.append(c @ KEY.u(x) + 2 ** 17 * (w @ KEY.gam) / (2 * C.k1 * Q) + rng.uniform(-1, 1) / 32 if known else rng.uniform(-2 ** 16, 2 ** 16))
    got = np.rint(np.linalg.lstsq(np.array(rows, float), np.array(out), rcond=None)[0][:-128])
    return int((got != (np.concatenate([KEY.u(x) for x in xs]) if nonces else KEY.s)).sum())


def lies(N, f, who, lie, seed, rules):
    """An honest coordinator signs until the cheater is out, and once more."""
    W, c = land(N, f, (who,), seed, rules)
    W.p[who].lie, ok, i = {lie: 999}, True, 0
    while i < 14 and who not in c.named | c.late:
        ok, i = ok and bool(c.sign(b"m%d" % i)), i + 1
    return int(ok and bool(c.sign(b"m%d" % i)) and c.named | c.late == {who})


def refuse(N, f, seed, value):
    """An honest coordinator asks for lane sums after a release, and shows this value. Gives the number of signers that refuse."""
    W, c = land(N, f, (), seed, FOUR)
    R = signed(W, c, tuple(range(1, 2 * f + 2)), ())[0]
    W.chat = R[value]
    try:
        c.lane_sums(R, 0, R["S"], lambda *x: True, "response")
    except Event:
        pass
    return len(c.late)


def row(name, runs, want):
    ok = all(x == want for x in runs)
    print(("ok   " if ok else "FAIL ") + name + ": " + ", ".join(map(str, runs)), flush=True)
    bad.extend([] if ok else [name])


SETS = ((4, 1, (1,), (2,)), (4, 1, (3,), (1,)), (7, 2, (1, 2), (3,)), (7, 2, (2, 5), (4,)))
print("Coefficients of s1 recovered, of 1280, on four and seven holders")
row("1. one copy after List beside f cheaters, one resumption", [bare(*x, 10 + i, ()) for i, x in enumerate(SETS)], 1280)
row("   control: the one process shows nothing new (places that differ from the release)", [no_copy(x[0], x[1], x[2], x[3][0], 20 + i) for i, x in enumerate(SETS)], 0)
row("   keys of the coin read the view, and no other rule", [bare(*x, 30 + i, ("view",)) for i, x in enumerate(SETS)], 1280)
row("   the chain value is shown, and no other rule", [bare(*x, 40 + i, ("chain",)) for i, x in enumerate(SETS)], 1280)
row("   both rules", [bare(*x, 50 + i, ("view", "chain")) for i, x in enumerate(SETS)], 0)
ALL = ((4, 1, (), (1, 2)), (7, 2, (), (1, 3, 5)))
row("2. f + 1 copies and no cheater, one resumption each", [bare(*x, 60 + i, ()) for i, x in enumerate(ALL)], 1280)
row("3. hits on different batches, f + 1 resumptions each", [apart(*x, 70 + i, ()) for i, x in enumerate(ALL + ((7, 2, (2,), (1, 4)),))], 1280)
row("   both rules", [apart(*x, 80 + i, ("view", "chain")) for i, x in enumerate(ALL)], 0)
row("4. a copy passes a tally on a false audit set, two resumptions", [audit(*x[:3], 90 + i, ()) for i, x in enumerate(SETS)], 1280)
row("   control: one resumption", [audit(*x[:3], 100 + i, (), False) for i, x in enumerate(SETS)], 0)
row("   the rules of play 1 do not help", [audit(*x[:3], 110 + i, ("view", "chain")) for i, x in enumerate(SETS[::2])], 1280)
row("   a pass needs the tags of all preparers", [audit(*x[:3], 120 + i, ("tag",)) for i, x in enumerate(SETS)], 0)
print("An honest coordinator names an honest party (1) or nobody (0)")
row("5. a copy on new bytes answers after the roots", [named(N, f, 130 + i, ()) for i, (N, f) in enumerate(((4, 1), (4, 1), (7, 2), (7, 2)))], 1)
row("   salts from a key and the name", [named(N, f, 140 + i, ("salt",)) for i, (N, f) in enumerate(((4, 1), (4, 1), (7, 2), (7, 2)))], 0)
FOUR = ("view", "chain", "tag", "salt")
W, c = land(4, 1, (), 150, FOUR)
row("under all four rules, messages that verify, of 6", [sum(bool(c.sign(b"m%d" % i)) for i in range(6))], 6)
TESTS.clear()
row("   and a cheater who lies after the message is out, and nobody else", [lies(4, 1, 1, x, 152 + i, FOUR) for i, x in enumerate(("coin", "xi", "xp", "mask", "seed", "chain tag", "response"))], 1)
row("   %d requests for lane sums or bare points in these runs met the test of the chain value, and all passed" % len(TESTS), [int(len(TESTS) > 0 and all(TESTS))], 1)
row("   signers that refuse lane sums on the chain value of the opened position", [refuse(4, 1, 230, "true"), refuse(7, 2, 231, "true")], 0)
row("   control: on the next chain value, of three", [refuse(4, 1, 230 + i, "ch") for i in range(2)], 3)
print("Locks: the number under the mask of a kit, in steps of 2^-22, and the places of the listed nonce that show, of 2816")
row("6. one known draw beside f cheaters", [lock(*x, 190 + i, False, False) for i, x in enumerate(SETS)], "within 2")
row("   the bytes hash a key of the party", [lock(*x, 200 + i, True, False) for i, x in enumerate(SETS)], "not ready")
row("   f + 1 known draws and no cheater, which leave 2f parties that are ready", [lock(*x, 204 + i, False, False) for i, x in enumerate(ALL)], "no list")
row("   one copy from before the lock beside f cheaters, where the bytes hash a key", [lock(*x, 240 + i, True, True) for i, x in enumerate(SETS)], "within 2 and 2816")
row("   f + 1 such copies and no cheater, within 8 steps", [int(lock(*x, 244 + i, True, True) in ("within 2 and 2816", "within 8 and 2816")) for i, x in enumerate(ALL)], 1)
row("   450 such numbers on one nonce, wrong coefficients of u", [solved(450, 1, 210 + i) for i in range(4)], 0)
row("   300 on each of eight nonces", [solved(300, 8, 214)], 0)
row("7. 3,000 such numbers on known nonces, as after a copy, wrong coefficients of the key", [solved(3000, 0, 220)], 0)
row("   control: with hidden masks more than 2,000 are wrong", [int(solved(3000, 0, 221, False) > 2000)], 1)
print("Known masks of kits, on values: wrong ones among the best 1,280 coefficients of s2")
print("     after 100, 200 and 300 released nonces:", [masks_known(m, 160 + m) for m in (100, 200, 300)])
row("8. after 400 released nonces, so 120,000 masked values at 300 for each", [masks_known(400, 170 + i) for i in range(4)], 0)
row("   coefficients of s1 that these and t give, of 1280", [masks_known(400, 170, key=True)], 1280)
row("   control: with hidden masks more than 1,000 are wrong", [int(masks_known(400, 180, False) > 1000)], 1)
sys.exit(1 if bad else 0)
