"""The nine steps and the echo of the late-binding form (Table B of proofs/pingo-adaptive.md), as signers that take messages, with an ideal engine.

Under the plain version a signer leaves out veils, the echo and the gates of active signers, and keeps the relation of this form.
"""
from itertools import permutations
from math import expm1, isqrt

from scipy.stats import chi

import _adaptive_proof as ap
import _shared_proof as sp
from _late_pingo_keys import *
from _pingo import CUT, NORM, TAILS, WINDOW, bits, margin
from _shared_fixed import HIGH, M, four, rest, three

st, P, LEAF, RADII = rime("_steer"), sp.P, ap.LEAF, ap.RADII
st.FILTER[65] = 1001
RATE, ENDS, PICKS = [2**x / 32 for x in (1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0)], np.array(TAILS + (0,)), {}
obj = lambda x: np.array([int(v) for v in x], object)
def window(d): return ceil(d["level"] / 100 / STEP), ceil((d["level"] / 100 + WINDOW) / STEP)
def shell(r): return max(l for l in range(16) if r % M <= sp.BOUND[l])


def vec(*x):
    w = np.frombuffer(H(*x, size=10 * N1), np.uint8).reshape(-1, 2, 5).astype(np.int64) @ (1 << 8 * np.arange(5))
    return (w[:, 0] + w[:, 1] % Q * (2**40 % Q)) % Q


@lru_cache(256)
def twist(tr, b, k, i):
    g = coins("twist", tr, b, k, i)
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return int(g.integers(M)), q * np.sign(np.diag(r))


@lru_cache(32)
def matrix(*x): return np.array(np.rint(twist(*x)[1] * 2**24).astype(np.int64).tolist(), object)


@lru_cache(None)
def weight(U, j): return 1 if j == 0 else int(np.prod([(u - j) * pow(u, -1, P) for u in U], dtype=object)) % P


def loops(seed, k):
    """Sixteen loops. Each keeps a try at the rate of its shell. Gives the counts and the radii."""
    g = coins("radii", seed, k)
    return [int(g.geometric(p)) for p in RATE], chi.isf(CUT + (1 - CUT) * g.uniform(ENDS[1:], ENDS[:-1]), 257)


def steer(s, mu, x):
    at = (s.pk, mu, x.tobytes())
    if at not in PICKS:
        PICKS[at] = st.steer(st.Key(PS, s.A, s.t0, s.second, flips=6), mu, ((2 * x + s.a) * Q >> 11) % Q)
    return PICKS[at]


class View:
    """The seeds that one signer holds in a pool. Points are places, and owners of values are parties."""

    def __init__(v, S, f, seeds, pairs, apart=True):
        v.S, v.seed, v.pair, v.place, v.apart = S, seeds, pairs, {p: r + 1 for r, p in enumerate(S)}, apart
        at = range(1, len(S) + 1)
        v.L = {j: int(np.prod([u * pow(u - j, -1, P) for u in at if u != j], dtype=object)) % P for j in at}
        v.range, v.kappa_range = [2**(bits(m, len(S), f, 43) - 1) for m in ap.SIZES], 2**(bits(14, len(S), f, 43) - 1)

    def value(v, j, make, owner=None):
        total = sum(weight(U, j) * np.array(make(x), object) for U, x in v.seed.items() if j not in U and v.place.get(owner) not in U)
        return total % P if j else total

    def early(v, j, i, name):
        x = v.value(j, lambda x: sp.pieces(ap.SIZES[:LEAF], 43, x, "early", name, i), i)
        return x if v.apart else np.concatenate([x[:258], [x[259]] * 16])

    def mask(v, j, i, name): return np.concatenate([v.early(j, i, name[:2]), v.value(j, lambda x: sp.pieces(ap.SIZES[LEAF:], 43, x, "late", name[2:], i), i)])
    def kappa_mask(v, j, i, pool): return v.value(j, lambda x: sp.pieces([14] * 128, 43, x, "kappa", pool, i), i)
    def parity(v, j, i, name): return v.value(j, lambda x: [b & 1 for b in sp.H(x, "bit", name, i, size=13)], i)
    def rho(v, i, name): return sum(int(x) % 2 << l for l, x in enumerate(v.parity(0, i, name)))
    def fold_mask(v, j, i, name): return v.value(j, lambda x: sp.field(x, "fold", name[2:], i, n=19), i) % P
    def pad(v, j, label): return sum((1 if j < v.place[l] else -1) * sp.field(k, "pad", label)[0] for l, k in v.pair.items())


def engine(net, pid):
    """The ideal engine. It gives coins once all of S have started on pid."""
    e = net.engines[pid]
    (S, turns, sizes), d = e["layout"], e["row"]
    if set(S) - set(e["seeds"]):
        return None
    if "d" not in e:
        whole, far = View(S, ROWS[d["line"]][3], {U: x for seeds in e["seeds"].values() for U, x in seeds.items()}, {}), 256 * ((sum(window(d)) + 8192) // 512)
        e["E"] = {(b, k): int(net.rng.geometric(1 - 2**(-1 / 256))) - 1 if net.coin is None else window(d)[0] + net.coin for b, size in enumerate(sizes) for k in range(size)}
        e["d"] = {x: ((c if c < 256 * d["chain"] else far + c % 256) + sum(whole.rho(i, (pid, *x)) for i in turns[x[0]])) % 2**13 for x, c in e["E"].items()}
    return e["d"], H("digest", pid)


class Signer(Holder):
    """approved holds the approvals of its host, and bounds its two bounds. again: the state keeps the seed of a block and reads it again. lie, cheat and long are options of a corrupt signer."""

    lie, cheat, long, again, at, bounds = 0, None, 0, False, None, (64, 64)

    @step("description", "string", "certificate")
    def load(s, description, string, certificate):
        s.read(description)
        s.hold(string[0])
        s.base(len(string) == 1 + s.size + 32 * len(s.held) + 32, "V10")
        s.kid = s.record(string[1:1 + s.size], certificate)
        s.seeds = np.frombuffer(string[1 + s.size:-32], np.uint8).reshape(-1, 32)
        s.base(string[-32:] == H("store", s.kid, s.i, s.seeds, size=32), "V10")
        s.at, s.state, s.approved = 1, {}, set()
        return s.kid

    def sigma(s, g): return H("sigma", s.kid, mask_of(g), s.root(g), size=32), mask_of(g)
    def private(s, b, byte): return coins("draw", s.sigma((s.i,)), s.pid, b, s.i, byte, s.fresh())
    def pad(s, b, i, sd): return H("commit", s.pid, b, i, sd), unpack(H("commit", s.pid, b, i, sd, size=64 + 2 * N2 * s.sizes[b])[64:], 16) % 1024
    def other(s, j, i): return s.view.pair[j if i == s.i else i]
    def gate(s, ct, j, i): return H("gate", s.other(j, i), ct, (j, i) if s.forms("gate ends") else sorted((j, i)), size=32)
    def tag(s, tr, j, l): return H("echo", s.other(j, l), tr if s.forms("echo tr") else s.pid, (j, l) if s.forms("echo ends") else sorted((j, l)), size=32)
    def leaf(s, b, k, i, salt, v): return H("leaf", s.pid, b, k, i, salt, v[:LEAF if s.forms("leaf radii") else 258])
    def keepers(s, A): return A[:s.f + 1]
    def senders(s, A, i): return [j for j in s.S if j != i and (j not in A or s.late and s.forms("gates from all"))]
    def passes(s, b, k, scores): return window(s.d)[0] <= (s.coins[b, k] + sum(scores)) % 2**13 < window(s.d)[1]
    def firsts(s, i): return sorted({s.turns.index(A) for A in s.turns if i in A})
    def content(s, tr, b, pair, digests, digest): return H("content", tr, b, ml.message_hash(s.pk, *pair), digests, digest)
    def lock(s, vw, i, key): return vec("lock", vw, i, key)

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def take(s, b, *want):
        if s.at == "waits":
            s.need(waits=False)
        s.base(s.at in ("ready", "waits") and b in s.state, "block")
        x = s.state.pop(b)
        s.base(x["at"] in want, "order")
        return x

    def rule(s, S):
        if s.kind in ("ramp", "stock", "covering"):
            return [tuple(S[(b + r) % len(S)] for r in range(s.a)) for b in range(len(S))] if s.a < len(S) else [S]
        can = [x for x in s.actives() if set(x) <= set(S)]
        rings = ([tuple(sorted(p[(r + e) % 5] for e in range(3))) for r in range(5)] for p in permutations(S))
        return can if s.kind == "four sets" else next(x for x in rings if set(x) <= set(can))

    @step("kid", "S", "count", "size", "form?")
    def join(s, kid, S, count, size, form=None):
        s.turn(1)
        s.base(kid == s.kid and S == tuple(sorted(S)) and set(S) <= set(s.all) and s.i in S and len(S) == s.T, "step 1")
        s.need(distinct=len(set(S)) == len(S))
        s.base(1 <= count <= s.bounds[0] and 1 <= size <= s.bounds[1] and count * size <= 2**16, "C1")
        s.late = s.late if s.keeps("form") or form is None else form == LATE
        turns = s.rule(S)
        s.S, s.sizes, s.turns, s.mine, s.at = S, (size,) * count, tuple(turns[b % len(turns)] for b in range(count)), H("fresh", s.fresh(64), size=32), 2
        return s.mine

    @step("strings")
    def start(s, strings):
        s.turn(2)
        me = s.T - s.S[::-1].index(s.i)
        s.base(len(strings) == s.T and sized(strings, 32) and strings[me - 1] == s.mine, "C2")
        s.pid = H("pool", s.kid, s.S, s.sizes, strings)
        seeds = {U: s.sigma([p for r, p in enumerate(s.S, 1) if r not in U]) for U in combinations(range(1, s.T + 1), s.f) if me not in U}
        s.view, s.me, s.at = View(s.S, s.f, seeds, {l: s.sigma((s.i, l)) for l in s.S if l != s.i}, s.forms("radius masks")), me, 3
        s.net.engines.setdefault(s.pid, dict(layout=(s.S, s.turns, s.sizes), seeds={}, row=s.d))["seeds"][s.i] = seeds
        return s.pid

    def leaves(s, b, x):
        mask = s.view.early(0, s.i, (s.pid, b))
        x["v"] = [obj([*x["a"][k], x["u"][k], *(round(4096 * r) + s.long for r in x["radii"][k])]) - ap.CENTRE[:LEAF] + mask for k in range(s.sizes[b])]
        x["leaves"] = [s.leaf(b, k, s.i, x["salt"][k], v) for k, v in enumerate(x["v"])]
        return H("node", s.pid, b, s.i, x["leaves"])

    @step()
    def roots(s):
        s.turn(3)
        got = engine(s.net, s.pid)
        s.base(got, "engine")
        (s.coins, s.dig), s.part, masked, tops = got, {}, [], []
        for at in s.firsts(s.i):
            share, x = s.split([s.turns[at]])
            s.part[s.turns[at]] = p = shape(x[0], s.var, s.reserve, s.bound) | dict(share=share[:N1])
            masked.append(obj(p["kappa"]) + s.view.kappa_mask(0, s.i, (s.pid, at)))
            s.base(p["ok"] and max(abs(masked[-1])) < s.view.kappa_range, "C3")
        for b, A in enumerate(s.turns):
            s.state[b] = x = dict(at="idle")
            if s.i in A:
                g = s.private(b, 3)
                hat, seed = g.standard_normal((s.sizes[b], 257)), g.bytes(32)
                hat /= np.linalg.norm(hat, axis=1, keepdims=True)
                drawn = [loops(seed, k) for k in range(len(hat))]
                s.net.clock += [(s.i, 3, b, k, c) for k, (c, _) in enumerate(drawn)]
                x.update(at="rooted", hat=hat, a=np.floor(NORM * hat + g.random(hat.shape)), u=g.integers(M, size=len(hat)), seed=seed, radii=[r for _, r in drawn], salt=[g.bytes(32) for _ in hat])
                tops.append(s.leaves(b, x))
        s.sent, s.at = (masked, tops), 4
        return s.sent

    @step("entries")
    def toss(s, entries):
        s.turn(4)
        fits = lambda i, e: len(e[0]) == len(s.firsts(i)) and len(e[1]) == sum(i in A for A in s.turns) and sized(e[1], 64) and all(len(x) == 128 and max(abs(x)) < s.view.kappa_range for x in e[0])
        s.base(len(entries) == s.T and all(fits(i, e) for i, e in zip(s.S, entries)), "C4")
        s.need(own_entry=enc(entries[s.me - 1]) == enc(s.sent))
        s.kappas = {(i, at): x for i, e in zip(s.S, entries) for at, x in zip(s.firsts(i), e[0])}
        s.tops = {(i, b): x for i, e in zip(s.S, entries) for b, x in zip([b for b, A in enumerate(s.turns) if i in A], e[1])}
        s.lst = H("list", s.pid, entries)
        s.point, s.at = int(s.view.value(s.me, lambda x: sp.field(x, "toss", s.lst))[0]), 5
        return s.point

    @step("coefficients")
    def ready(s, coefficients):
        s.turn(5)
        s.base(len(coefficients) == s.f + 1 and all(0 <= c < P for c in coefficients), "C5")
        through_ = sum(c * s.me**e for e, c in enumerate(coefficients)) % P == s.point
        s.base(through_ or not s.keeps("test before tags"), "C5")
        s.tr = H("turn", s.lst, s.dig, s.coins, coefficients)
        s.at = None if not through_ else "waits" if s.late else "ready"
        return [s.tag(s.tr, s.i, l) for l in s.S if l != s.i] if s.late else []

    @step("tags")
    def echo(s, tags):
        s.turn("waits")
        s.base(len(tags) == s.T - 1 and sized(tags, 32), "fields")
        want = [s.tag(s.tr, l, s.i) if s.keeps("tags of idle signers") or any(l in A for A in s.turns) else x for l, x in zip([l for l in s.S if l != s.i], tags)]
        s.at = None if s.keeps("echo closes") else "waits"
        s.need(tags=tags == want if s.keeps("by place") else set(tags) <= set(want))
        s.at = "ready"
        return True

    def veil(s, b, k):
        A, total = s.turns[b], np.zeros(N2, np.int64)
        name = [x if s.forms("veil " + word) else None for word, x in (("pid", s.pid), ("b", b), ("k", k))]
        for l in (A if s.forms("veil set") or not s.build else s.S) if s.late and s.forms("veils") else ():
            higher = l > s.i if s.forms("veil sign") or not s.build else A.index(l) > A.index(s.i)
            total += 0 if l == s.i else (1 if higher else -1) * below_q("veil", s.view.pair[l], name)
        return total

    @step("block")
    def commit(s, block):
        x, b = s.take(block, "rooted"), block
        g, p, cells = s.private(b, 5), s.part[s.turns[b]], []
        phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / p["gamma"]
        x.update(y=[], g=[], shell=[], image=[])
        for k, hat in enumerate(x["hat"]):
            shift, O = twist(s.tr, b, k, s.i)
            l = shell(int(x["u"][k]) + shift)
            if s.again:
                counts, x["radii"][k] = loops(x["seed"], k)
                s.net.clock.append((s.i, 5, b, k, counts if s.keeps("all loops") else counts[:l + 1] if s.build else counts[l:l + 1]))
            lat, veil, w = x["radii"][k][l] * O @ hat, s.veil(b, k), np.array([Q - 1])
            while (w == Q - 1).any():
                n0 = g.standard_normal((11, 256)) * np.sqrt(s.var)
                y = np.rint(n0 + ifft(p["x"] * (fft(lat[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / s.var).sum(axis=0)))).astype(np.int64).ravel()
                w = (image(s.A, y) + veil) % Q
            for name, v in (("y", y), ("g", lat), ("shell", l), ("image", image(s.A, y))):
                x[name].append(v)
            cells.append(w // 8184)
        x["sd"] = g.bytes(48)
        x["cm"], pad = s.pad(b, s.i, x["sd"])
        s.state[b] = s.last = x | dict(at="committed")
        return x["cm"], ml.pack((np.concatenate(cells) + pad) % 1024, 10)

    @step("block", "digests", "total", "pair", "gates?")
    def reveal(s, block, digests, total, pair, gates=None):
        """total is the padded sum, or its digest at an idle signer. pair is a copy of the context and message of an approval."""
        mine = [x[3] for x in s.approved if x[:3] == (s.kid, s.S, s.i)]
        s.base(s.at in ("ready", "waits") and mine, "C14")
        s.need(approved_pair=pair in mine)
        b, old = block, s.state.get(block, {})
        twice = old.get("at") == "bound" and not s.keeps("gates once")
        x = old if twice else s.take(b, "idle", "committed")
        A, active = s.turns[b], x["at"] != "idle"
        s.base(len(digests) == s.a and sized(digests, 64) and len(total) == (1920 * s.sizes[b] if active else 64) and len(pair[0]) <= 255 and (not active or digests[A.index(s.i)] == x["cm"]), "C6")
        ct = s.content(s.tr, b, pair, digests, H("sum", s.pid, b, total) if active else total)
        sent = {i: s.gate(ct, s.i, i) for i in s.keepers(A) if s.i in s.senders(A, i)}
        if twice:
            return sent, None
        s.state[b] = x | dict(at="bound" if active else "approved", ct=ct, mu=ml.message_hash(s.pk, *pair), digests=digests, total=total)
        out = x.get("sd")
        for j in s.senders(A, s.i) if s.i in s.keepers(A) else ():
            out = xor(out, H("cover", ct, j, s.i, s.gate(ct, j, s.i) if s.keeps("gates formed") or not gates else gates[j], size=48))
        return sent, out

    @step("block", "strings")
    def score(s, block, strings):
        x, b = s.take(block, "bound"), block
        A, opened = s.turns[b], [s.pad(b, i, sd) for i, sd in zip(s.turns[b], strings)]
        s.base(len(strings) == s.a and sized(strings, 48) and [c for c, _ in opened] == x["digests"], "C7")
        cells, g, p = (unpack(x["total"], 10) - sum(pad for _, pad in opened)) % 1024, s.private(b, 7), s.part[A]
        x.update(pick=[steer(s, x["mu"], c) for c in cells.reshape(-1, N2)], n=[], o=[], kc=[])
        for k, pick in enumerate(x["pick"]):
            kc = sp.ring(obj(p["kappa"]), pick[3]) if pick else obj([0] * 256)
            y = (-(kc.astype(float) @ x["g"][k][:256] + float(s.bound**2 - kc @ kc)**0.5 * x["g"][k][256]) / UNIT - (s.bound / UNIT)**2 / 2) / STEP
            n = int(np.floor(y)) + int(g.random() < expm1(STEP * (y % 1)) / expm1(STEP)) + s.lie
            x["kc"].append(kc), x["n"].append(n), x["o"].append((n - s.view.rho(s.i, (s.pid, b, k))) % 2**13 if pick else 0)
        s.state[b] = s.last = x | dict(at="scored")
        return x["o"]

    def public(s, b, k, i, ctilde, o):
        bound = s.bound / UNIT
        return dict(c=ml.sample_in_ball(PS, ctilde), shift=twist(s.tr, b, k, i)[0], O=matrix(s.tr, b, k, i), B=s.bound, view=ctilde, o=o, coin=(s.pid, b, k),
                    half=round(sp.SCALE * bound**2 / 2 / STEP), tol=int(sp.SCALE * (margin(bound) - 0.001 * bound) / STEP))

    def claim(s, name, i, pub, v):
        """The first digest, the 38 weights and the equations that are left out."""
        h = sp.H("batch", name, i, pub["view"], pub["o"], list(v[:258]), list(v[RADII]) if s.forms("radii in first call") else [], list(v[LEAF:]))
        w = sp.field(h, n=38)
        return h, w[:37] + [w[37] if s.forms("own weight") else w[5]], [x for x, rule in (("lower", "lower end"), ("pick", "R11")) if not s.forms(rule)]

    @step("block", "k", "scores")
    def prove(s, block, k, scores):
        x, b = s.take(block, "scored"), block
        A, cheat = s.turns[b], s.cheat or {}
        s.base(0 <= k < s.sizes[b] and x["pick"][k] and len(scores) == s.a and all(0 <= o < 2**13 for o in scores) and scores[A.index(s.i)] == x["o"][k] and s.passes(b, k, scores), "C8")
        pub, a, kc, n, e = s.public(b, k, s.i, x["pick"][k][2], x["o"][k]), obj(x["a"][k]), x["kc"][k], x["n"][k], np.zeros(len(ap.SIZES), object)
        radii, l, u, room = [round(4096 * r) + s.long for r in x["radii"][k]], cheat.get("shell", x["shell"][k]), int(x["u"][k]), s.bound**2 - kc @ kc
        rad, r, pad = cheat.get("radius", radii[l] - s.long), (u + pub["shift"]) % M, isqrt(room)
        prod = np.append(kc, pad) @ (pub["O"] @ a) + (radii[l] - rad) * cheat.get("cancel", 0)
        radii[l] = rad if cheat.get("list") else radii[l]
        gap, low = sp.SCALE * n + pub["half"] + rad * prod, ap.LOWER[l] * s.forms("lower end")
        s.base(abs(gap) <= pub["tol"] and 0 <= (NORM + 8)**2 - a @ a < 2**18, "C9")
        big, left = four(4 * (r - low) * (sp.BOUND[l] - r) + 1) if low <= r else [0] * 4, rest(max(pub["tol"]**2 - gap**2, 0))
        for place, v in dict(direction=a, rank=u, wrap=(u + pub["shift"]) // M, radius=rad, pad=pad, shell=[int(j == l) for j in range(1, 16)], product=prod, gap=gap,
                             parity=s.view.parity(0, s.i, pub["coin"]) // 2, norm_squares=three(4 * ((NORM + 8)**2 - a @ a) + 1, 20), rank_root=big[0], rank_squares=big[1:],
                             radius_squares=three(4 * rad * (HIGH[l] - rad) + 1, 34), pad_squares=three(4 * (room - pad**2) + 1, 24) + three(4 * (2 * pad - room + pad**2) + 1, 24),
                             gap_root=left[0], gap_second=left[1], gap_rest=left[2], carry=(pub["o"] + s.view.rho(s.i, pub["coin"]) - n) // 2**13).items():
            e[ap.PLACE[place]] = v
        e[RADII], name = radii, (s.pid, b, x["ct"], k)
        v = e - ap.CENTRE + s.view.mask(0, s.i, name)
        s.base(all(abs(y) < top for y, top in zip(v, s.view.range)), "C10")
        (h, w, out), mask = s.claim(name, s.i, pub, v), s.view.fold_mask(0, s.i, name)
        last, _, _, _, sent = sp.fold(*ap.vectors(e, obj(s.part[A]["kappa"]), s.view.parity(0, s.i, pub["coin"]), mask[18], pub, w, out), h, mask)
        proof = dict(v=v, sent=sent, x=last, salt=x["salt"][k], path=x["leaves"])
        s.state[b] = x | dict(at="proved", k=k, proof=proof)
        return proof

    def at_point(s, i, name, at, p, pub):
        (h, w, out), v, mask = s.claim(name, i, pub, p["v"]), s.view, s.view.fold_mask(s.me, i, name)
        x, kappa = p["v"] + ap.CENTRE - v.mask(s.me, i, name), s.kappas[i, at] - v.kappa_mask(s.me, i, (s.pid, at))
        X, Y, Z, h, _ = sp.fold(*ap.vectors(x, kappa, v.parity(s.me, i, pub["coin"]), mask[18], pub, w, out), h, mask, p["sent"])
        return (sp.field(h, p["x"])[0] * (X - p["x"]) + p["x"] * Y - Z) % P

    @step("block", "k", "ctilde", "scores", "proofs")
    def answer(s, block, k, ctilde, scores, proofs):
        x, b = s.take(block, "proved", "approved"), block
        A, active, v = s.turns[b], x["at"] == "proved", s.view
        s.base(0 <= k < s.sizes[b] and len(ctilde) == 48 and len(scores) == len(proofs) == s.a and all(0 <= o < 2**13 for o in scores) and s.passes(b, k, scores), "C11")
        s.base(not active or (k, ctilde, scores[A.index(s.i)], enc(proofs[A.index(s.i)])) == (x["k"], x["pick"][k][2], x["o"][k], enc(x["proof"])), "C12")
        for i, p in zip(A, proofs):
            s.base(p.keys() == {"v", "sent", "x", "salt", "path"} and len(p["v"]) == 327 and len(p["sent"]) == 18 and all(0 <= y < P for y in [*p["sent"], p["x"]]), "C11")
            long = [abs(y) >= top for y, top in zip(p["v"], v.range)]
            s.base(not any(long[:258] + long[LEAF:]) and max(abs(p["v"])) < 2**127 and len(p["path"]) == s.sizes[b] and sized(p["path"], 64) and sized([p["salt"]], 32), "C11")
            s.need(radius_lengths=not any(long[RADII]))
            s.base(p["path"][k] == s.leaf(b, k, i, p["salt"], p["v"]) and H("node", s.pid, b, i, p["path"]) == s.tops[i, b], "C13")
        vw, at = H("view", x["ct"], k, ctilde, scores, proofs), s.turns.index(A)
        points = [s.at_point(i, (s.pid, b, x["ct"], k), at, p, s.public(b, k, i, ctilde, o)) for i, p, o in zip(A, proofs, scores)]
        delta = sum(w * y for w, y in zip(sp.field(vw, n=s.a), points)) % P
        parts = [int(sp.lock_share(v, s.me, i, vw, delta)) for i in s.keepers(A)]
        if not active:
            return parts, None
        s.bare = z = (x["y"][k][:N1] + ml.times(ml.sample_in_ball(PS, ctilde), s.part[A]["share"])) % Q  # bare serves the checks of plays
        z = z + sum((1 if l > s.i else -1) * vec("mask", v.pair[l], vw) for l in A if l != s.i) + (s.lock(vw, s.i, int(sp.lock_key(v, s.i, vw))) if s.i in s.keepers(A) else 0)
        return parts, ml.pack(z % Q, 23)


def through(points):
    """The coefficients of the polynomial through these points, modulo P."""
    out = [0] * len(points)
    for x, y in points:
        c = [y]
        for u, _ in points:
            if u != x:
                inv = pow(x - u, -1, P)
                c = [(a - u * b) * inv % P for a, b in zip([0] + c, c + [0])]
        out = [(a + b) % P for a, b in zip(out, c)]
    return out
