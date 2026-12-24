"""The ideal part of the engine, and the signers of pingo_forms_inputs.py, which take messages and make the tests of Tables A to C (proofs/pingo.md)."""
from _pingo_forms_engine import Engine, in_order
from _pingo_forms_parts import *


@lru_cache(512)
def twist(tr, b, k, i):
    g = coins("twist", tr, b, k, i)
    q, r = np.linalg.qr(g.standard_normal((257, 257)))
    return int(g.integers(M)), q * np.sign(np.diag(r))


@lru_cache(64)
def matrix(*x): return np.array(np.rint(twist(*x)[1] * 2**24).astype(np.int64).tolist(), object)


PICKS = {}


def steer(s, mu, x):
    at = s.pk, mu, x.tobytes()
    if at not in PICKS:
        PICKS[at] = st.steer(st.Key(PS, s.A, s.t0, s.d["second"], flips=6), mu, (WIDE * x + s.a * WIDE // 2) % Q)
    return PICKS[at]


def window(row, y): return ceil(row["level"] / 100 / y.unit), ceil((row["level"] / 100 + WINDOW) / y.unit)
def far(row, y): return (sum(window(row, y)) + 8192) // 512  # the last case of the chain in section 2, over 256


def numbers(net, sizes): return {(b, k): (sum(sizes[:b]) if net.made("number of an attempt") else b * size) + k for b, size in enumerate(sizes) for k in range(size)}


def engine(net, pid):
    """The ideal part of the engine. It serves once all of S have started on pid with one layout, and gives the masked coins."""
    e = net.engines[pid]
    (S, turns, sizes), row = e["layout"][0], e["row"]
    if set(S) - set(e["seeds"]) or len(set(e["layout"])) > 1:
        return None
    if "out" not in e:
        seeds = {U: x for i, got in sorted(e["seeds"].items(), key=lambda y: not y[1][0]) for U, x in got[1].items()}
        v = View(net, row["form"], pid, S, row["f"], turns, sizes, seeds, {})
        secret, e["out"] = H(sorted(seeds.values()), pid), {}
        for x, at in numbers(net, sizes).items():
            g = coins("coin", secret, at)
            K = int(g.geometric(0.5)) - 1
            c = (256 * K if K < row["chain"] else 256 * far(row, v.y)) + (int(g.geometric(1 - 2**(-1 / 256))) - 1) % 256
            e["out"][x] = (c + sum(v.rho(i, *x) for i in turns[x[0]])) % 2**13
            net.coin[pid, at] = c
    return e["out"]


class Signer(Holder):
    at, loaded = None, False

    @step("description", "record", "number", "seeds")
    def load(s, description, record, number, seeds):
        s.read(description, record, number, seeds)
        s.loaded = True
        return s.kid

    def bytes(s, n): return bytes(n) if s.net.chosen else s.fresh(n)
    def private(s, b, byte): return coins("draw", s.sigma((s.i,)), s.pid, b, s.i, byte, s.bytes(32))
    def pad(s, b, i, sd): return (lambda x: (x[:64], unpack(x[64:], 10)))(H("commit", s.pid, b, i, sd, size=64 + 1920 * s.sizes[b]))
    def gate(s, ct, j, i): return s.view.st(s.view.pair[j if i == s.i else i], "gate", (ct, j, i), 32)
    def passes(s, b, k, scores): return window(s.d, s.y)[0] <= (s.coins[b, k] + sum(scores)) % s.y.mod < window(s.d, s.y)[1]
    def firsts(s, i): return sorted({s.turns.index(A) for A in s.turns if i in A})
    def label(s, A): return s.turns.index(A) if s.net.made("number of kappa") else s.S.index(A[0]) + 1
    def veil(s, vw, l): return (1 if l > s.i else -1) * vec(s.view.st(s.view.pair[l], "mask", vw, 10 * N1))
    def lock(s, vw, i, key): return vec(H("lock", vw, i, key, size=10 * N1))

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def take(s, b, *want):
        s.base(s.at == "ready" and b in s.state, "block")
        x = s.state.pop(b)
        s.base(x["at"] in want, "order")
        return x

    def rule(s, S):
        """The active sets that serve in turn."""
        if not s.family() or not s.net.made("worker sets"):
            return [tuple(S[(b + r) % len(S)] for r in range(s.a)) for b in range(len(S))] if s.a < len(S) else [S]
        can = [x for x in s.actives() if set(x) <= set(S)]
        rings = ([tuple(sorted(p[(r + e) % 5] for e in range(3))) for r in range(5)] for p in permutations(S))
        turns = can if s.kind == "four sets" else next(x for x in rings if set(x) <= set(can))
        return turns if s.net.made("one list of turns") or not s.build else turns[1:] + turns[:1]

    def lay(s, S, sizes, names, form):
        turns = [tuple(names)] if names else s.rule(S)
        s.S, s.sizes, s.turns, s.form = S, tuple(sizes), tuple(turns[b % len(turns)] for b in range(len(sizes))), form or s.d["form"]

    @step("kid", "S", "sizes", "caller", "names?", "form?")
    def join(s, kid, S, sizes, caller, names=None, form=None):
        """A new pool, in place of the last one. caller: the sets that it serves, and its bounds on count and size."""
        s.base(s.loaded and kid == s.kid and S == tuple(sorted(set(S))) and set(S) <= set(s.all) and s.i in S and S in caller[0], "step 1")
        s.base(1 <= len(sizes) <= caller[1] and all(0 <= x <= caller[2] for x in sizes) and 1 <= sum(sizes) <= 2**16, "step 1")
        s.need(size_of_S=len(S) == s.d["T"], no_empty_block=min(sizes) >= 1, no_names=names is None, no_form=form is None)
        s.state = {}
        s.lay(S, sizes, names, form)
        s.mine, s.at = H("fresh", s.fresh(64), size=32), 2
        return s.mine

    def look(s, strings):
        s.pid = H("pool", s.kid, s.S, s.sizes if s.net.made("sizes in pid") else len(s.sizes), strings)
        seeds = {U: s.sigma(g) for U in combinations(range(1, len(s.S) + 1), s.f) for g in [[p for r, p in enumerate(s.S, 1) if r not in U]] if s.knows(g)}
        s.view = View(s.net, s.form, s.pid, s.S, s.f, s.turns, s.sizes, seeds, {l: s.sigma((s.i, l)) for l in s.S if l != s.i and s.i})
        s.y = s.view.y

    def knows(s, g): return s.i in g

    @step("strings")
    def start(s, strings):
        s.turn(2)
        s.me = s.S.index(s.i) + 1
        s.base(len(strings) == len(s.S) and sized(strings, 32) and strings[s.me - 1] == s.mine, "C2")
        s.look(strings)
        e = s.net.engines.setdefault(s.pid, dict(layout=[], seeds={}, row=s.d | dict(form=s.form)))
        e["layout"] += [] if s.corrupt else [(s.S, s.turns, s.sizes)]
        e["seeds"][s.i], s.at = (s.corrupt, s.view.seed), 3
        if s.net.real:
            s.engine, s.at = Engine(s, list(numbers(s.net, s.sizes).values()), far(s.d, s.y)), "first round"
        return s.pid

    @step("reply?")
    def coin_round(s, reply=None):
        """A round of the engine on messages. Gives the next message, or True at a pass."""
        s.turn("first round" if reply is None else "round")
        out = s.engine.begin() if reply is None else s.engine.take(reply=reply)
        s.base(out is not None, "engine")
        s.at = 3 if out is True else "round"
        return out

    @step()
    def roots(s):
        s.turn(3)
        if s.net.real:
            s.coins, s.dig = in_order(s.net, numbers(s.net, s.sizes), s.engine.passed[0]), s.engine.passed[1]
        else:
            s.coins, s.dig = engine(s.net, s.pid), H("digest", s.pid)
            s.base(s.coins, "engine")
        s.part, masked, tops = {}, [], []
        for at in s.firsts(s.i):
            share, x = s.split(s.turns[at])
            s.part[s.turns[at]] = p = shape(x, s.var, s.bound) | dict(share=share[:N1])
            masked.append(obj(p["kappa"]) + s.view.kappa(0, s.i, s.label(s.turns[at])))
            s.base(p["ok"] and max(abs(masked[-1])) < s.view.kappa_range, "Shape, C3")
        for b, A in enumerate(s.turns):
            s.state[b] = x = dict(at="idle")
            if s.i in A:
                g, mask = s.private(b, 3), s.view.early(0, s.i, b)
                hat = g.standard_normal((s.sizes[b], 257))
                hat /= np.linalg.norm(hat, axis=1, keepdims=True)
                x.update(at="rooted", hat=hat, a=np.floor(NORM * hat + g.random(hat.shape)), u=g.integers(M, size=len(hat)), salt=[g.bytes(32) for _ in hat])
                x["leaves"] = [H("leaf", s.pid, b, k, s.i, x["salt"][k], obj([*x["a"][k], x["u"][k] - M // 2]) + mask) for k in range(len(hat))]
                tops.append(H("node", s.pid, b, s.i, x["leaves"]))
        s.sent, s.at = (masked, tops), 4
        return s.sent

    def listed(s, entries):
        s.kappas = {(i, at): x for i, e in zip(s.S, entries) for at, x in zip(s.firsts(i), e[0])}
        s.tops = {(i, b): x for i, e in zip(s.S, entries) for b, x in zip([b for b, A in enumerate(s.turns) if i in A], e[1])}
        s.lst = H("list", s.pid, entries)

    @step("entries")
    def toss(s, entries):
        s.turn(4)
        fits = lambda i, e: len(e[0]) == len(s.firsts(i)) and len(e[1]) == sum(i in A for A in s.turns) and sized(e[1], 64) and all(len(x) == 128 and max(abs(x)) < s.view.kappa_range for x in e[0])
        s.base(len(entries) == len(s.S) and all(fits(i, e) for i, e in zip(s.S, entries)) and enc(entries[s.me - 1]) == enc(s.sent), "C4")
        s.listed(entries)
        s.point, s.at = int(s.view.field(s.me, "toss", s.lst, 0)), 5
        return s.point

    @step("coefficients")
    def ready(s, coefficients):
        s.turn(5)
        s.base(below(coefficients, s.f + 1, P) and sum(c * s.me**e for e, c in enumerate(coefficients)) % P == s.point, "C5")
        s.tr, s.at = H("turn", s.lst, s.dig, list(s.coins.values()), coefficients), "ready"
        return s.tr

    @step("block")
    def commit(s, block):
        x, b = s.take(block, "rooted"), block
        g, p, cells = s.private(b, 5), s.part[s.turns[b]], []
        x.update(y=[], g=[], shell=[], radius=[])
        phi = (1 - np.sqrt(1 - p["gamma"] / p["hat"]**2)) / np.maximum(p["gamma"], 1e-300)
        for k, hat in enumerate(x["hat"]):
            shift, O = twist(s.tr, b, k, s.i)
            l = max(l for l in range(16) if (int(x["u"][k]) + shift) % M <= BOUND[l])
            r = chi.isf(CUT + (1 - CUT) * g.uniform(TAILS[l + 1] if l < 15 else 0, TAILS[l]), 257)
            lat, w = r * O @ hat, np.array([Q - 1])
            while (w == Q - 1).any():
                n0 = g.standard_normal((11, 256)) * np.sqrt(s.var)
                y = np.rint(n0 + ifft(p["x"] * (fft(lat[:256]) / p["hat"] - phi * (p["x"].conj() * fft(n0) / s.var).sum(axis=0)))).astype(np.int64).ravel()
                w = image(s.A, y)
            for name, v in (("y", y), ("g", lat), ("shell", l), ("radius", r)):
                x[name].append(v)
            cells.append(w // WIDE)
        x["sd"], x["cells"] = g.bytes(48) if s.keeps("sd from the draws") else s.bytes(48), np.array(cells, np.int64).ravel()
        x["cm"], pad = s.pad(b, s.i, x["sd"])
        s.state[b] = x | dict(at="committed")
        return x["cm"], ml.pack((x["cells"] + pad) % 1024, 10)

    @step("block", "digests", "total", "approval", "pair?")
    def reveal(s, block, digests, total, approval, pair=None):
        """approval comes from the caller. total is the padded sum, or its digest at an idle signer. pair is a copy of context and message."""
        kid, S, i, ctx, msg = approval
        s.base(s.at == "ready" and (kid, S, i) == (s.kid, s.S, s.i), "C14")
        x, b, (ctx, msg) = s.take(block, "idle", "committed"), block, (ctx, msg) if pair is None or s.keeps("approved pair") else pair
        A, active = s.turns[b], x["at"] == "committed"
        s.base(len(digests) == len(A) and sized(digests, 64) and len(total) == (1920 * s.sizes[b] if active else 64) and len(ctx) <= 255 and (not active or digests[A.index(s.i)] == x["cm"]), "C6")
        mu = hashed(s.pk, ctx, msg)
        ct = H("content", s.tr, b, mu, digests, H("sum", s.pid, b, total) if active else total)
        s.state[b] = x | dict(at="bound" if active else "approved", ct=ct, mu=mu, digests=digests, total=total)
        if not active:
            return {i: s.gate(ct, s.i, i) for i in A[:s.f + 1]}
        out = x["sd"]
        for j in set(S) - set(A) if s.i in A[:s.f + 1] else ():
            out = xor(out, H("cover", ct, j, s.i, s.gate(ct, j, s.i), size=48))
        return out

    def draw(s, g, theta):
        return int(np.floor(theta / STEP)) + int(g.random() < expm1(theta - STEP * np.floor(theta / STEP)) / expm1(STEP))

    def theta(s, kc, lat): return -(kc.astype(float) @ lat[:256] + (s.bound**2 - kc @ kc)**0.5 * lat[256]) / UNIT - (s.bound / UNIT)**2 / 2

    @step("block", "strings")
    def score(s, block, strings):
        x, b = s.take(block, "bound"), block
        A = s.turns[b]
        s.base(len(strings) == len(A) and sized(strings, 48), "C7")
        opened = [s.pad(b, i, sd) for i, sd in zip(A, strings)]
        s.base([c for c, _ in opened] == x["digests"], "C7")
        cells, g, p = (unpack(x["total"], 10) - sum(pad for _, pad in opened)) % 1024, s.private(b, 7), s.part[A]
        x["pick"] = [steer(s, x["mu"], c) for c in cells.reshape(-1, N2)]
        x["kc"] = [ring(obj(p["kappa"]), pick[3]) if pick else None for pick in x["pick"]]
        x["n"] = [s.draw(g, s.theta(kc, lat)) if pick else 0 for pick, kc, lat in zip(x["pick"], x["kc"], x["g"])]
        x["o"] = [(n - s.view.rho(s.i, b, k)) % s.y.mod if pick else 0 for k, (n, pick) in enumerate(zip(x["n"], x["pick"]))]
        s.state[b] = s.seen = x | dict(at="scored")
        return x["o"]

    def public(s, b, k, i, ctilde, o):
        B, tr = s.bound / UNIT, s.tr
        return dict(c=ml.sample_in_ball(PS, ctilde), shift=twist(tr, b, k, i)[0], O=matrix(tr, b, k, i), B=s.bound, o=o, at=(tr, b, k, i, ctilde),
                    half=round(2**63 * B**2 / 2 / STEP), tol=int(2**63 * (margin(B) - 0.001 * B) / STEP))

    def entries(s, x, b, k, pub):
        """The entries, for the score in pub."""
        y, a, kc, l, u, rad, sums = s.y, obj(x["a"][k]), x["kc"][k], x["shell"][k], int(x["u"][k]), round(4096 * x["radius"][k]), s.view.sums(0, s.i, b, k)
        room, r, n, e = s.bound**2 - kc @ kc, (u + pub["shift"]) % M, x["n"][k], np.zeros(len(y.sizes), object)
        pad = isqrt(room)
        prod = np.append(kc, pad) @ (pub["O"] @ a)
        gap = y.scale * n + pub["half"] + rad * prod
        s.base(abs(gap) <= pub["tol"] and 0 <= (NORM + 8)**2 - a @ a < 2**18, "C9")
        big, left = four(4 * r * (BOUND[l] - r) + 1), rest(max(pub["tol"]**2 - gap**2, 0))
        for place, v in dict(direction=a, rank=u, wrap=(u + pub["shift"]) // M, radius=rad, pad=pad, shell=[int(j == l) for j in range(1, 16)], product=prod, gap=gap,
                             parity=sums // 2, norm_squares=three(4 * ((NORM + 8)**2 - a @ a) + 1, 20), rank_root=big[0], rank_squares=big[1:],
                             radius_squares=three(4 * rad * (HIGH[l] - rad) + 1, 34), pad_squares=three(4 * (room - pad**2) + 1, 24) + three(4 * (2 * pad - room + pad**2) + 1, 24),
                             gap_root=left[0], gap_second=left[1], gap_rest=left[2], carry=(pub["o"] + s.view.rho(s.i, b, k) - n) // y.mod).items():
            e[y.place[place]] = v
        return e

    def scores(s, b, k, scores, test):
        s.base(0 <= k < s.sizes[b] and len(scores) == len(s.turns[b]) and all(type(o) is int and o >= 0 for o in scores), test)
        s.base(max(scores) < 2**13 and s.passes(b, k, scores), test)

    @step("block", "k", "scores")
    def prove(s, block, k, scores):
        x, b = s.take(block, "scored"), block
        A, v = s.turns[b], s.view
        s.scores(b, k, scores, "C8")
        s.base(x["pick"][k] and scores[A.index(s.i)] == x["o"][k], "C8")
        ctilde, o = x["pick"][k][2], scores[A.index(s.i)]
        pub, late = s.public(b, k, s.i, ctilde, o), v.late(0, s.i, x["ct"], k)
        e = s.entries(x, b, k, pub)
        sent = e - s.y.centre + np.concatenate([v.early(0, s.i, b), late[:-19]])
        s.base(all(abs(a) < top for a, top in zip(sent, v.range)), "C10")
        h0, w = first(s.y, "readers" in s.form, (s.pid, b, s.i, x["ct"], k, ctilde), o, sent)
        X, _, _, out = fold(*vectors(s.y, e, obj(s.part[A]["kappa"]), v.sums(0, s.i, b, k), late[-1], pub, w, 1), late[-19:] % P, h=h0)
        proof = dict(v=sent, sent=out, x=X, salt=x["salt"][k], path=x["leaves"])
        s.state[b] = x | dict(at="proved", k=k, proof=proof, own=o)
        return proof

    def reads(s, A, count=None):
        """The provers whose proofs this signer takes whole."""
        if "readers" not in s.form:
            return set(A) - {s.i}
        ring_ = s.S if s.net.made("ring of S") or not s.build else A
        count = s.f if count is None or s.keeps("f readers") else count
        return {ring_[(ring_.index(s.i) - r) % len(ring_)] for r in range(1, count + 1)} & set(A) if s.i in ring_ else set()

    def summed(s, b, k, ct, ctilde, i, o, p): return summary(s.y, "readers" in s.form, (s.pid, b, i, ct, k, ctilde), p, s.kappas[i, s.turns.index(s.turns[b])], s.public(b, k, i, ctilde, o))

    def whole(s, b, k, i, p):
        s.base(p.keys() - {"values"} == {"v", "sent", "x", "salt", "path"} and len(p["v"]) == len(s.y.sizes) and below([*p["sent"], p["x"]], 19, P), "C11")
        s.base(len(p["path"]) == s.sizes[b] and sized(p["path"], 64) and sized([p["salt"]], 32), "C11")
        long = [abs(a) >= top for a, top in zip(p["v"], s.view.range)]
        tests = dict(lengths=not any(long), path=p["path"][k] == H("leaf", s.pid, b, k, i, p["salt"], p["v"][:258]) and H("node", s.pid, b, i, p["path"]) == s.tops.get((i, b)))
        s.need(**tests) if "readers" in s.form else s.base(all(tests.values()), "C11, C13")

    def seal(s, ct, k, ctilde, scores, items):
        """vw and the weights of the check value. items are whole proofs, or summaries."""
        if "readers" in s.form:
            scores, items = scores if s.net.made("scores in the view") else 0, items if s.net.made("whole summary in the view") else [x["h"] for x in items]
        x = H("view", ct, k, ctilde, scores, [x if isinstance(x, bytes) else enc(x) for x in items], size=64 + 32 * len(items))
        return x[:64], fields(x[64:])

    @step("block", "k", "ctilde", "scores", "items", "handed?", "count?")
    def answer(s, block, k, ctilde, scores, items, handed=None, count=None):
        """items: for each member of the active set a proof, a summary, or None at the own place."""
        x, b, v, readers = s.take(block, "proved", "approved"), block, s.view, "readers" in s.form
        A, active = s.turns[b], x["at"] == "proved"
        s.scores(b, k, scores, "C11")
        s.base(len(ctilde) == 48 and len(items) == len(A) and (not active or (k, ctilde) == (x["k"], x["pick"][k][2])), "C12")
        if active:
            s.need(own_score=scores[A.index(s.i)] == x["own"]) if readers else s.base(scores[A.index(s.i)] == x["own"], "C12")
        sms, read, seen = [], s.reads(A, count), []
        for i, p, o in zip(A, items, scores):
            if i == s.i and (p is None or not readers or s.keeps("own summary")):
                p = x["proof"]
            elif i in read:
                s.need(whole_proof="v" in p) if readers else None
                s.whole(b, k, i, p) if "v" in p or not readers else None
            else:
                s.base("v" not in p, "fields")
            if "v" in p:
                sm, w = s.summed(b, k, x["ct"], ctilde, i, o, p)
                sm["values"] = sm["values"] if "values" not in p or s.keeps("four values") else p["values"]
            else:
                s.base(p.keys() == {"h", "coins", "values"} and sized([p["h"]], 64) and below(p["coins"], 10, P) and below(p["values"], 4, P), "encoding")
                sm, w = p, weights(s.y, p["h"]) if i not in (handed or {}) or s.keeps("weights") else handed[i]
            sms.append((i, sm, s.public(b, k, i, ctilde, o), w)), seen.append(sm if readers else {a: c for a, c in p.items() if a != "values"})
        vw, gammas = s.seal(x["ct"], k, ctilde, scores, seen)
        delta = sum(c * point(v, s.me, i, b, x["ct"], k, s.label(A), *y) for c, (i, *y) in zip(gammas, sms)) % P
        parts = [int(v.L[s.me] * (v.field(s.me, "key", vw, r, i) + v.field(s.me, "blind", vw, r) * delta) + v.pad(s.me, vw, r)) % P for r, i in enumerate(A[:s.f + 1])]
        if not active:
            return parts, None
        s.bare = z = (x["y"][k][:N1] + ml.times(ml.sample_in_ball(PS, ctilde), s.part[A]["share"])) % Q
        z = z + sum(s.veil(vw, l) for l in set(A) - {s.i}) + (s.lock(vw, s.i, int(v.field(0, "key", vw, A.index(s.i), s.i))) if s.i in A[:s.f + 1] else 0)
        return parts, ml.pack(z % Q, 23)
