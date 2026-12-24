"""Range keys, the forms in section 8 of proofs/range-keys.md: processes, coordinators, judges and verifiers that take messages. Used by range_forms_inputs.py.

A process runs the rounds of specs/range-keys.md at real size on the functions of specs/reference/nilas.py, with small shapes, ideal signatures and an ideal KEM.
Tests with no name cannot be dropped. Named tests can: they come from Tables A to E and the text beside them, and some also stand in the specification, such as the count of vouches.
"""
import functools, hashlib, importlib, itertools, sys
from pathlib import Path

import numpy as np

from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step, wire

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
R = importlib.import_module("nilas")
Q, XS, XY, W, WORST = R.Q, 1, 1, 1314, 2402  # spare key lots, spare nonce lots, values of a lot


class St:
    def __init__(s, d): s.h, s.at, s.buf = hashlib.shake_256(d), 0, b""
    def read(s, n):
        if s.at + n > len(s.buf): s.buf = s.h.digest(max(2 * len(s.buf), s.at + n, 2048))
        s.at += n; return s.buf[s.at - n:s.at]


R.G = lambda label, x: St(bytes([len(label)]) + label.encode() + x)
RHO = R.rho(); A = R.ExpandA(RHO); TOP = np.array([t >> 63 for t in R.THR], np.uint64)
values = lambda n, *a: (np.frombuffer(flow(8 * n, *a), "<u8") % np.uint64(Q)).astype(np.int64)
exponent = lambda *a: int.from_bytes(flow(2, *a), "little") % 512
def draw(st, u, n):
    """The sampler of the reference, on the top 64 bits of each draw."""
    v = np.frombuffer(st.read(4096 * len(u) * n), "<u8").reshape(n, len(u), 256, 2)
    return ((len(TOP) - np.searchsorted(TOP, v[..., 1], "right")) * (1 - 2 * (v[..., 0] & np.uint64(1)).astype(np.int64)) * np.array(u)[:, None]).sum(1)
def base(ok, why):
    if not ok: raise Refused("base: " + why)
def on(net, rule): net.met.add(rule); return rule not in net.drop  # a rule that says how all builds form a value
def vec(x, shape, top=Q): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype == np.int64 and (x.size == 0 or 0 <= x.min() and x.max() < top)
def build(turn=False, scores=8, worst=WORST, B=None, roots=128, frees=True): return dict(turn=turn, scores=scores, worst=worst, B=B, roots=roots, frees=frees)  # frees: a closing erases the echoed digest too
def faults(N): return (N - 1) // 3
row_of = lambda N: next(r for r in R.ROWS if faults(N) + 1 <= r.Tmax)
kept_lots = lambda N, want: -(-want * (faults(N) + 1) // N)
lots_of = lambda N, want: 1 + XS + kept_lots(N, want) + XY
def rule_of(net, b, N):
    revision = (b["turn"] and on(net, "a revision for the turn"), b["scores"] if on(net, "a revision for the scores") else 8)
    return revision, b["B"] or row_of(N).B, b["roots"], b["worst"] if on(net, "the worst charge in the rule") else WORST
byte_of = lambda net, b: b["worst"] != WORST and on(net, "the byte of the form")
sid_of = lambda x: H("session", x["rho"], x["lid"], x["rule"], x["want"], x["lives"], x["terms"], x["byte"])
def fit_list(ls): return len(ls["keys"]) >= 4 and ls["T"] == faults(len(ls["keys"])) + 1 and len(set(ls["keys"].values())) == len(ls["keys"])
def commit(N, sid, i, a, op): return R.padded("share" if a <= XS else "nonce", H(sid, i, a, op), row_of(N).bw)
def first(N, sid, i, a, sd): return draw(R.G("draw", H(sid, i, a, sd)), row_of(N).uy1, 1)[0]  # the first polynomial of a nonce lot


@functools.lru_cache(4000)
def lot(N, sid, i, a, sd):
    """Gives x1, op, cm and the body of a lot from its seed."""
    row, st = row_of(N), R.G("draw", H(sid, i, a, sd))
    x1, x2 = (draw(st, R.US1, 5), draw(st, row.us2, 6)) if a <= XS else (draw(st, row.uy1, 5), draw(st, row.uy2, 6))
    op = values(17, st.read(32)); cm, pad = commit(N, sid, i, a, op); w = (R.matvec(A, x1) + x2) % Q
    return x1, op, cm, (w + pad) % Q if a <= XS else (R.Enc(w, row.bw) + pad) % (1 << row.bw)


def at(xs, ys, x):
    """The value at x of the polynomials through the points ys at xs."""
    return sum(y * (int(np.prod([(x - b) * pow(a - b, -1, Q) % Q for b in xs if b != a], dtype=object)) % Q) % Q for a, y in zip(xs, ys)) % Q
base_of = lambda i, N: [0] + [(i - 1 + k) % N + 1 for k in range(1, faults(N) + 1)]
masks = lambda net, ns: ns if on(net, "a mask for each score") else min(ns, 8)
def sums(rows, r, start, *seed): v = values(W + len(rows), *seed, r); return int(((rows[:, start:] @ v[start:W]) % Q * v[W:] % Q).sum() % Q)
def scores(net, pts, nl, ns, core): return np.array([(pts[nl * W + r % masks(net, ns)] + sums(pts[:nl * W].reshape(nl, W), r, 0, "weights", core)) % Q for r in range(ns)], np.int64)
core_of = lambda sid, i, h: H("core", sid, i, h["cms"], h["bodies"], h["leaves"])
head_of = lambda sid, i, h: H("header", core_of(sid, i, h), h["sigma"])
leaf_of = lambda ek, parcel: H("leaf", H("ek", ek), parcel)
def points(net, sid, i, l, N, size, parcel, dk):
    ss = net.decaps(dk, parcel["ct"]); st = values(size, "stream", sid, i, l, ss)
    return ss, st if l in base_of(i, N) else (st + parcel["item"]) % Q if vec(parcel.get("item"), (size,)) else None
def fits(net, N, nl, ns, i, l, header, cms, parcel):
    """The lengths of the dealing of i as round 4 shows it to l."""
    return len(header["leaves"]) == N and header["sigma"].shape == (faults(N) + 1, ns) and len(cms) == nl and len(parcel.get("item", ())) == (0 if l in base_of(i, N) else nl * W + masks(net, ns))
def passes(net, sid, i, l, N, nl, ns, header, parcel, dk):
    """The test of a dealing at l. Gives secret and points, or None."""
    if not vec(header["sigma"], (faults(N) + 1, ns)): return None
    ss, pts = points(net, sid, i, l, N, nl * W + masks(net, ns), parcel, dk)
    return (ss, pts) if pts is not None and (scores(net, pts, nl, ns, core_of(sid, i, header)) == at(base_of(i, N), header["sigma"], l)).all() else None
deal_of = lambda sid, salt, counted, heads: H("deal", sid, salt, counted, heads)
def sort(N, want, deal, i):
    """The kept key lot, the spare lots and the kept nonce lots of dealer i."""
    nl = lots_of(N, want); u = values(nl, "spares", deal, i); kept = int(u[0] % (1 + XS)); row = list(range(1 + XS, nl))
    for j in range(len(row)): k = j + int(u[j + 1] % (len(row) - j)); row[j], row[k] = row[k], row[j]
    return kept, [a for a in range(1 + XS) if a != kept] + row[:XY], row[XY:]
def layout(N, want, deal, P):
    D, kept = faults(N) + 1, {i: sort(N, want, deal, i)[2] for i in P}
    return [[(P[x % len(P)], kept[P[x % len(P)]][x // len(P)]) for x in range(v * D, v * D + D)] for v in range(min(want, len(P) * kept_lots(N, want) // D))]
def turn_of(net, b, sid, deal, i, a):
    if not b["turn"]: return 0
    return exponent("turn", deal if on(net, "the turn reads the deal") else sid, i * on(net, "the turn reads the dealer"), a * on(net, "the turn reads the lot"))
def strip(N, sid, lots, ops, g, total): return total - sum(R.X(e, commit(N, sid, i, a, op)[1]) for (i, a), op, e in zip(lots, ops, g))
def image(N, sid, lots, ops, g, total): bw = row_of(N).bw; return R.Dec(strip(N, sid, lots, ops, g, total) % (1 << bw), bw)
def challenge(N, sid, lots, ops, g, total, mu): return R.Challenge(image(N, sid, lots, ops, g, total), mu, row_of(N))
group_of = lambda N, sid, lots, ops: H("group", [commit(N, sid, i, a, op)[0] for (i, a), op in zip(lots, ops)])
spin = lambda sid, mu, salt, group, D: [exponent("spin", sid, mu, salt, group, x) for x in range(D)]  # Nilas's rule
turned = lambda rows, g: sum(R.X(e, x.reshape(5, 256)) for x, e in zip(rows, g)) % Q


class Node(Party):
    """One process. The disk holds identity key, lasting secret, list and form. Shape, terms, approvals and drops come from the caller."""
    def __init__(s, net, i, disk, want, terms, corrupt=False):
        super().__init__(net, i, corrupt); s.i, s.disk, s.b, s.want, s.terms, s.round, s.over = i, disk, disk["build"], want, terms, 1, False
        base(fit_list(disk["list"]), "list"); s.N = len(disk["list"]["keys"]); s.f = faults(s.N); s.D, s.nl, s.lid = s.f + 1, lots_of(s.N, want), H("list", disk["list"])
        s.quorum = s.N - (s.f if s.keeps("the quorum from the own list") else getattr(net, "largest", s.f)); s.held, s.given, s.seeds = {}, {}, None
    def go(s, r): base(not s.over and s.round == r, "order"); s.over = True  # a failed test ends the part
    def done(s, out): s.over, s.round = False, s.round + 1; return out
    def tags(s, d): return {l: H("tag", k, s.i, l, d) for l, k in s.out.items()}
    def counts(s, d, tags): return sum(tags.get(i) == H("tag", k, i, s.i, d) for i, k in s.inn.items()) >= s.quorum - 1
    def keys(s, kind, *x): sk = H(s.disk["lasting"], s.i, *x); s.net.sks[flow(32, kind, sk)] = sk; return sk, flow(32, kind, sk)

    @step()
    def hello(s): s.go(1); s.ot = s.keys("sig", "once", s.fresh(64), s.lid); return s.done(H("ek", s.ot[1]))
    @step("lives")
    def join(s, lives):
        s.go(2); base(sorted(lives) == list(range(1, s.N + 1)) and lives[s.i] == H("ek", s.ot[1]), "join"); s.lives, seed = lives, s.fresh(64)
        s.inputs = dict(rho=RHO, lid=s.lid, rule=rule_of(s.net, s.b, s.N), want=s.want, lives=lives, terms=s.terms, byte=byte_of(s.net, s.b)); s.sid = sid_of(s.inputs)
        s.kem = {i: s.keys("kem", "kem", seed, s.sid, i) for i in lives if i != s.i}; digests = {i: H("ek", s.kem[i][1]) if i != s.i else bytes(32) for i in lives}
        return s.done(dict(ek={i: k[1] for i, k in s.kem.items()}, digests=digests, sig=s.net.sign(s.disk["sk"], "join", s.sid, s.i, digests)))
    @step("joins")
    def deal(s, joins):
        s.go(3); base(s.i not in joins and len(joins) >= s.quorum - 1 and all(H("ek", j["ek"]) == j["digests"][s.i] and s.net.valid(s.disk["list"]["keys"][l], j["sig"], "join", s.sid, l, j["digests"]) for l, j in joins.items()), "joins")
        s.flagged = set(joins); return s.done(s.dealing(H("dealer", s.fresh(64), s.disk["lasting"], s.sid, s.i, joins), joins))
    def dealing(s, coin, joins, ns=None, shift={}, false=(), extra={}):
        """A corrupt dealer may name the number of scores, shift the points of some parties, spoil openings, pick its seeds and seal parcels of other lengths."""
        ns = s.b["scores"] if ns is None else ns; size = s.nl * W + masks(s.net, ns); sd = values(17 * s.nl, coin, "seeds").reshape(s.nl, 17)
        if s.seeds: sd = s.seeds(sd)
        s.lots = lots = [lot(s.N, s.sid, s.i, a, tuple(map(int, sd[a]))) for a in range(s.nl)]
        row = np.concatenate([np.concatenate([sd[a], (x[1] + (a in false)) % Q, x[0].ravel() % Q]) for a, x in enumerate(lots)] + [values(size - s.nl * W, coin, "masks")])
        kem = {l: s.net.encaps(joins[l]["ek"], H(coin, l)) if l in joins else (None, H(coin, l)) for l in s.lives if l != s.i}
        stream = {l: values(size, "stream", s.sid, s.i, l, k[1]) for l, k in kem.items()}; xs = base_of(s.i, s.N); ys = [row] + [stream[l] for l in xs[1:]]
        parcels = {l: dict(ct=kem[l][0]) | ({} if l in xs else dict(item=(at(xs, ys, l) + shift.get(l, 0) - stream[l]) % Q)) for l in joins}
        for l, k in extra.items(): it = parcels[l].get("item", np.zeros(0, np.int64)); parcels[l]["item"] = np.concatenate([it, np.zeros(k, np.int64)]) if k > 0 else it[:k]
        cms, bodies = [x[2] for x in lots], [x[3] for x in lots]
        h = dict(cms=H(cms), bodies=H(bodies), leaves={l: leaf_of(joins[l]["ek"], parcels[l]) if l in joins else bytes(32) for l in s.lives})
        h["sigma"] = np.array([scores(s.net, y, s.nl, ns, core_of(s.sid, s.i, h)) for y in ys], np.int64).reshape(len(xs), ns)
        s.out = {l: H("tagkey", s.sid, s.i, l, k[1]) for l, k in kem.items()}; s.net.rows[s.sid, s.i] = row  # rows serve the judge of a play alone
        s.pts, s.cms, s.heads = {s.i: at(xs, ys, s.i)[:s.nl * W].reshape(s.nl, W)}, {s.i: cms}, {s.i: head_of(s.sid, s.i, h)}
        if not s.corrupt: del s.lots
        return dict(header=h, seal=(s.ot[1], s.net.sign(s.ot[0], "deal", s.heads[s.i])), cms=cms, bodies=bodies, parcels=parcels)
    @step("dealings")
    def check(s, dealings):
        s.go(4); s.inn, good, shown = {}, [s.i], {}; ns = {i: s.b["scores"] if s.keeps("the number of scores from the build") else d["header"]["sigma"].shape[-1] for i, d in dealings.items()}
        s.need(the_lengths_at_check=all(fits(s.net, s.N, s.nl, ns[i], i, s.i, d["header"], d["cms"], d["parcel"]) for i, d in dealings.items()))  # the base cuts the request at these lengths: a wrong total ends the part, and bytes that are filled up fail seal or leaf
        for i, d in dealings.items():
            base(i != s.i, "a dealing of its own"); h = d["header"]; hd = head_of(s.sid, i, h)
            if i not in s.flagged or H("ek", d["seal"][0]) != s.lives[i] or not s.net.valid(*d["seal"], "deal", hd) or H(d["cms"]) != h["cms"] or h["leaves"].get(s.i) != leaf_of(s.kem[i][1], d["parcel"]): continue
            got = passes(s.net, s.sid, i, s.i, s.N, s.nl, ns[i], h, d["parcel"], s.kem[i][0])
            if got is None: shown[i] = s.kem[i][0]; continue
            good.append(i); s.inn[i], s.pts[i], s.cms[i], s.heads[i] = H("tagkey", s.sid, i, s.i, got[0]), got[1][:s.nl * W].reshape(s.nl, W), d["cms"], hd
        if not s.keeps("a verdict is no failure") and not s.corrupt: base(not shown, "a failed score")
        if not s.corrupt: del s.kem, s.ot
        return s.done(dict(good=sorted(good), shown=shown))
    @step("salt", "counted")
    def echo5(s, salt, counted):
        s.go(5); base(len(salt) == 32 and len(counted) >= s.D and rising(counted) and set(counted) <= set(s.pts), "round 5")
        s.counted, s.d5 = counted, deal_of(s.sid, salt, counted, [s.heads[i] for i in counted]); return s.done(s.tags(s.d5))
    @step("tags")
    def spares(s, tags):
        s.go(6); base(s.counts(s.d5, tags), "hold"); out = []
        for i in s.counted: sp = sort(s.N, s.want, s.d5, i)[1]; out += [s.pts[i][sp, :17].ravel(), [sums(s.pts[i][sp], r, 17, "spot", s.d5, i) for r in range(2)]]
        return s.done(np.concatenate(out))
    @step("sum", "K", "P", "marks")
    def echo7(s, sum, K, P, marks):
        s.go(7); base(vec(sum, (6, 256)) and len(K) == s.D and rising(K) and set(K) <= set(P) <= set(s.counted) and len(set(P)) == len(P) and len(marks) == len(layout(s.N, s.want, s.d5, P)), "round 7")
        s.rq = dict(sum=sum, K=K, P=P, marks=marks); s.plan = H("plan", s.d5, s.rq); return s.done(s.tags(s.plan))
    @step("tags", "gk?", "gn?")
    def open8(s, tags, gk=None, gn=None):
        s.go(8); base(s.counts(s.plan, tags), "hold"); s.K, s.lay = [(i, sort(s.N, s.want, s.d5, i)[0]) for i in s.rq["K"]], layout(s.N, s.want, s.d5, s.rq["P"])
        g = lambda lots: [turn_of(s.net, s.b, s.sid, s.d5, i, a) for i, a in lots]; x1 = lambda lots: [s.pts[i][a, 34:] for i, a in lots]
        s.gk = g(s.K); s.s1 = turned(x1(s.K), s.gk if s.keeps("exponents of key shares") or gk is None else gk)
        s.ix = [dict(state="open", g=g(v), y=turned(x1(v), g(v) if s.keeps("exponents of nonce shares") or gn is None else gn[k]), op=np.concatenate([s.pts[i][a, 17:34] for i, a in v]),
                     group=H("group", [s.cms[i][a] for i, a in v]), mark=s.rq["marks"][k]) | ({} if s.keeps("no salt of the request") else dict(parts=x1(v))) for k, v in enumerate(s.lay)]
        s.S, out, s.kcm = np.zeros(s.b["roots"], np.int64), np.concatenate([s.pts[i][a, 17:34] for i, a in s.K]), [s.cms[i][a] for i, a in s.K]
        if not s.corrupt: del s.pts, s.cms, s.d5
        return s.done(out)
    @step("ops", "g?")
    def vouch(s, ops, g=None):
        s.go(9); base(len(ops) == s.D and all(vec(op, (17,)) and commit(s.N, s.sid, i, a, op)[0] == cm for (i, a), op, cm in zip(s.K, ops, s.kcm)), "openings")
        t = strip(s.N, s.sid, s.K, ops, s.gk if s.keeps("exponents at the vouch") or g is None else g, s.rq["sum"]) % Q; s.pk = RHO + R.pack(R.Power2Round(t)[0], 10)
        return s.done(s.net.sign(s.disk["sk"], "vouch", s.lid, s.pk, s.terms))

    # ---- signing ----
    def approve(s, v, M): s.given[v] = M  # a word of the caller
    def index(s, v, what):
        base(s.round == 10 and isinstance(v, int) and 0 <= v < len(s.ix), "index"); x = s.ix[v]
        for state in ("refused", "dropped"):
            if s.keeps("%s: no %s" % (state, what)) and x["state"] == state: raise Refused("%s: no %s" % (state, what))
        return x
    def close(s, x, state):
        x["state"], x["y"] = state, np.zeros((5, 256), np.int64)
        for k in ("d", "mu", "sum", "held") if s.b["frees"] else (): x.pop(k, None)
    @step("index")
    def drop(s, index): base(s.round == 10 and 0 <= index < len(s.ix) and s.ix[index]["state"] == "open", "index"); s.close(s.ix[index], "dropped"); return True
    @step("index", "sum", "salt?")
    def echo(s, index, sum, salt=None):
        x = s.index(index, "echo"); base(index in s.given and vec(sum, (6, 256), 1 << row_of(s.N).bw) and H("mark", sum) == x["mark"], "echo")
        mu = R.mu_of(R.H(s.pk, 64), b"", s.given[index]); d = H("request", s.plan, mu, index, sum); base(x.get("d", d) == d, "one echo")
        if not s.keeps("a repeat is served") and not s.corrupt: base("d" not in x, "twice")
        x.update(d=d, mu=mu, sum=sum, salt=x.get("salt", salt)); s.net.approved.add((s.pk, s.given[index])); return s.tags(d)
    def hold(s, x, tags): base("d" in x and (x.get("held") or s.counts(x["d"], tags or {})), "hold"); x["held"] = True
    @step("index", "tags")
    def open(s, index, tags): x = s.index(index, "opening"); s.hold(x, tags); x["opened"] = True; return x["op"]
    @step("index", "want", "ops", "tags?", "g?", "refused?")
    def answer(s, index, want, ops, tags=None, g=None, refused=None):
        x = s.index(index, "answer"); base("d" in x and want in (0, 1) and len(ops) == s.D and all(vec(op, (17,)) for op in ops), "request")
        if not s.keeps("round 3 with no round 2") and not s.corrupt: base(x.get("opened"), "order")
        worst, B, lots = s.b["worst"] << 32, (s.b["B"] or row_of(s.N).B) << 32, s.lay[index]; limit = s.b["worst"] != WORST
        if limit and not s.keeps("refused by no word") and refused and x["state"] == "open": s.close(x, "refused"); return True
        if x["state"] != "charged":
            late = [] if not limit else [r for r in ("the hold before the mark", "the openings before the mark") if not s.keeps(r) and not s.corrupt]
            tests = {"the hold before the mark": lambda: s.hold(x, tags), "the openings before the mark": lambda: base(group_of(s.N, s.sid, lots, ops) == x["group"], "openings")}
            for r in tests:
                if r not in late: tests[r]()
            salted = "parts" in x and x["salt"] is not None
            e_ = spin(s.sid, x["mu"], x["salt"], x["group"], s.D) if salted else x["g"] if s.keeps("exponents at the answer") or g is None else g
            c = challenge(s.N, s.sid, lots, ops, e_, x["sum"], x["mu"])[3]; e = R.Charge(c)[:s.b["roots"]]
            if limit and s.keeps("the limit on the peak") and e.max() > worst: s.close(x, "refused"); return True
            for r in late: tests[r]()
            if (s.S + e).max() > B:
                if limit and not s.keeps("refused by no budget"): s.close(x, "refused")
                base(False, "budget")
            s.S, x["y"], x["c"], x["state"] = s.S + e, ((turned(x["parts"], e_) if salted else x["y"]) + R.mul(c, R.centre(s.s1, Q))) % Q, c, "charged"
        s.hold(x, tags)
        if not want: return True
        n = sum(u["state"] == "open" or u["state"] == "dropped" and s.keeps("a dropped index counts") for u in s.ix[:index])
        base(s.S.max() + worst * n <= B, "reserve")
        if not s.corrupt: s.net.answered[s.plan, index, x["c"].tobytes()] = R.Charge(x["c"])[:s.b["roots"]]
        return x["y"].ravel()


def decode(net, rows, f):
    """Decode of the specification, with the test place by place. Gives the values at 0 and the senders that are left out, or None."""
    xs = sorted(rows); size = len(rows[xs[0]]) if xs else 0
    for _ in range(3):
        comb = net.rng.integers(0, Q, (size, 2)); fold = {l: np.array([int((rows[l] * comb[:, k] % Q).sum() % Q) for k in range(2)]) for l in xs}
        for S in itertools.combinations(xs, f + 1):
            kept = [l for l in xs if (at(S, [fold[j] for j in S], l) == fold[l]).all()]
            if len(kept) >= 2 * f + 1 and all((at(kept[:f + 1], [rows[j] for j in kept[:f + 1]], l) == rows[l]).all() for l in kept):
                return at(kept[:f + 1], [rows[j] for j in kept[:f + 1]], 0), set(xs) - set(kept)
    return None


class Lead(Party):
    """The coordinator of a key generation. Replies come on authentic links. A corrupt one has its picks set by the play."""
    def __init__(s, net, ls, b, want, terms, barred=(), corrupt=False):
        super().__init__(net, "lead", corrupt); s.ls, s.b, s.want, s.terms, s.N = ls, b, want, terms, len(ls["keys"]); s.f = faults(s.N); s.nl = lots_of(s.N, want)
        s.barred, s.named, s.convicted = set(barred), set(), set()
    @step("lives")
    def lives(s, lives):
        s.inputs = dict(rho=RHO, lid=H("list", s.ls), rule=rule_of(s.net, s.b, s.N), want=s.want, lives=lives, terms=s.terms, byte=byte_of(s.net, s.b)); s.sid = sid_of(s.inputs); return lives
    @step("joins")
    def flags(s, joins):
        s.joins = {l: j for l, j in joins.items() if s.corrupt or s.net.valid(s.ls["keys"][l], j["sig"], "join", s.sid, l, j["digests"]) and all(H("ek", k) == j["digests"][i] for i, k in j["ek"].items())}
        return {i: {l: dict(ek=j["ek"][i], digests=j["digests"], sig=j["sig"]) for l, j in s.joins.items() if l != i} for i in s.joins}
    @step("dealings")
    def forward(s, dealings):
        ok = lambda i, d: i in s.joins and H("ek", d["seal"][0]) == s.inputs["lives"][i] and s.net.valid(*d["seal"], "deal", head_of(s.sid, i, d["header"])) and H(d["cms"]) == d["header"]["cms"] and \
            H(d["bodies"]) == d["header"]["bodies"] and (s.corrupt or all(fits(s.net, s.N, s.nl, s.b["scores"], i, l, d["header"], d["cms"], d["parcels"][l]) for l in s.joins if l != i)) and all(d["header"]["leaves"][l] == leaf_of(s.joins[l]["ek"][i], d["parcels"][l]) for l in s.joins if l != i)
        s.D = {i: d for i, d in dealings.items() if ok(i, d)}; base(len(s.D) >= s.N - s.f, "too few")
        return {l: {i: dict(header=d["header"], seal=d["seal"], cms=d["cms"], parcel=d["parcels"][l]) for i, d in s.D.items() if i != l} for l in s.joins}
    @step("verdicts")
    def count(s, verdicts):
        base(len(verdicts) >= s.N - s.f, "too few")
        for l, v in verdicts.items():
            for i, dk in v["shown"].items():
                d = s.D[i]; hit = leaf_of(flow(32, "kem", dk), d["parcels"][l]) == d["header"]["leaves"][l] and passes(s.net, s.sid, i, l, s.N, s.nl, s.b["scores"], d["header"], d["parcels"][l], dk) is None
                (s.convicted if hit else s.named).add(i if hit else l)
        return s.pick(s.fresh(32), sorted(i for i in s.D if i not in s.convicted | s.barred))
    def pick(s, salt, counted): s.counted, s.deal = counted, deal_of(s.sid, salt, counted, [head_of(s.sid, i, s.D[i]["header"]) for i in counted]); return dict(salt=salt, counted=counted)
    @step("vectors")
    def plan(s, vectors):
        got = decode(s.net, vectors, s.f); base(got, "no decoding"); s.named |= got[1]; size, P = 17 * (XS + XY) + 2, []
        for k, i in enumerate(s.counted):
            part, sp = got[0][k * size:k * size + size], sort(s.N, s.want, s.deal, i)[1]; sd = part[:-2].reshape(-1, 17); ls = [lot(s.N, s.sid, i, a, tuple(map(int, x))) for a, x in zip(sp, sd)]
            rows = np.array([np.concatenate([x, y[1], y[0].ravel() % Q]) for x, y in zip(sd, ls)])
            if all(y[2] == s.D[i]["cms"][a] and (y[3] == s.D[i]["bodies"][a]).all() for a, y in zip(sp, ls)) and all(part[-2 + r] == sums(rows, r, 17, "spot", s.deal, i) for r in range(2)): P.append(i)
            else: s.named.add(i)
        base(len(P) > s.f, "spoiled"); return s.order([int(i) for i in s.net.rng.permutation(P)])
    def order(s, P, K=None):
        g = lambda lots: [turn_of(s.net, s.b, s.sid, s.deal, i, a) for i, a in lots]; add = lambda lots: sum(R.X(e, s.D[i]["bodies"][a]) for (i, a), e in zip(lots, g(lots)))
        s.K, s.lay = [(i, sort(s.N, s.want, s.deal, i)[0]) for i in K or sorted(P[:s.f + 1])], layout(s.N, s.want, s.deal, P)
        s.total, s.gk = add(s.K) % Q, g(s.K); s.sums, s.g = [add(v) % (1 << row_of(s.N).bw) for v in s.lay], [g(v) for v in s.lay]
        return dict(sum=s.total, K=[i for i, _ in s.K], P=P, marks=[H("mark", t) for t in s.sums])
    @step("vectors")
    def opened(s, vectors):
        got = decode(s.net, vectors, s.f); base(got, "no decoding"); s.named |= got[1]; ops = list(got[0].reshape(-1, 17))
        s.pk = RHO + R.pack(R.Power2Round(strip(s.N, s.sid, s.K, ops, s.gk, s.total) % Q)[0], 10); return ops
    def publish(s): return wire(dict(sums=s.sums, digests=[[s.D[i]["cms"][a] for i, a in v] for v in s.lay], lay=s.lay, g=s.g, pk=s.pk, sid=s.sid, worst=s.b["worst"]))


class Turn(Party):
    """A leader in signing. Its record is that of its own process, and all else comes from what the first leader published."""
    def __init__(s, net, own, judge):
        super().__init__(net, "turn"); s.own, s.judge, s.N, s.f, s.sid, s.b, s.named, s.barred, s.closing = own, judge, own.N, own.f, own.sid, own.b, set(), set(), False
    def mine(s, rule, own, told): return own if s.keeps(rule) else told
    @step("index", "M", "pub")
    def ask(s, index, M, pub):
        base(s.own.round == 10 and 0 <= index < len(s.own.ix), "no process"); x = s.own.ix[index]; s.v, s.M, s.pub, s.group = index, M, pub, x["group"]; s.sum = pub["sums"][index]
        s.need(the_sum_gives_the_own_mark=H("mark", s.sum) == x["mark"])
        s.lots, s.g, s.pk = s.mine("the own layout", s.own.lay[index], pub["lay"][index]), s.mine("the own exponents", x["g"], pub["g"][index]), s.mine("the own key", s.own.pk, pub["pk"])
        s.sid, s.worst = s.mine("the own sid", s.own.sid, pub["sid"]), s.mine("the own form", s.b["worst"], pub["worst"])
        return dict(index=index, sum=s.sum)
    def read(s, replies, rnd, size):
        rows = {m["by"]: m["body"] for m in replies if m["round"] == rnd and (m["sid"] == s.own.sid or not s.keeps("a reply names its process")) and (m["index"] == s.v or not s.keeps("a reply names its index")) and vec(m["body"], (size,))}
        got = decode(s.net, rows, s.f); base(got, "no decoding"); s.named |= got[1]; return got[0]
    @step("replies")
    def opened(s, replies):
        ops, told = list(s.read(replies, 2, 17 * (s.f + 1)).reshape(-1, 17)), s.pub["digests"][s.v]
        if H("group", told) == s.group or not s.keeps("digests give the own group"):
            false = [i for (i, a), op, cm in zip(s.lots, ops, told) if commit(s.N, s.sid, i, a, op)[0] != cm]; s.named |= set(false); base(not false, "a false opening")
        base(group_of(s.N, s.sid, s.lots, ops) == s.group, "a false opening")
        s.ch = challenge(s.N, s.sid, s.lots, ops, s.g, s.sum, R.mu_of(R.H(s.pk, 64), b"", s.M)); over = R.Charge(s.ch[3])[:s.b["roots"]].max() > s.worst << 32
        return dict(skip=True) if over and not s.keeps("round 3 on a refused challenge") else dict(index=s.v, want=int(not over and not s.closing), ops=ops)
    @step("replies")
    def combine(s, replies):
        sig = R.Combine([R.centre(s.read(replies, 3, 1280), Q).reshape(5, 256)], s.pk, s.ch, b"", None)
        return sig if sig and R.MLDSA_Verify(s.pk, s.M, sig, b"") else None
    @step("case", "dealer?")
    def bar(s, case, dealer=None):
        verdict = s.judge.weigh(**case) or ("refused", None); s.need(a_bar_on_a_conviction_alone=verdict[0] == "convicted")
        key = verdict[1] if s.keeps("the name from the verdict") and verdict[1] else dealer; s.barred.add(key if s.keeps("a bar keeps the key") else case["i"]); return True
    def bars(s, ls):
        """The numbers that are barred on a list which the caller gives."""
        found = s.named if H("list", ls) == s.own.lid else {i for i, k in ls["keys"].items() if not s.keeps("a finding stays on its list") and k in {s.own.disk["list"]["keys"][j] for j in s.named}}
        return found | {i for i, k in ls["keys"].items() if k in s.barred or i in s.barred}


class Host(Party):
    """The host of one party, with processes on several lists. A word of the caller names list, plan and key."""
    def __init__(s, net, procs): super().__init__(net, "host"); s.procs = procs
    @step("lid", "plan", "pk", "index", "M")
    def approve(s, lid, plan, pk, index, M):
        for x in s.named(lid, plan, pk, "an approval"): x.approve(index, M)
        return True
    @step("lid", "plan", "pk", "index")
    def drop(s, lid, plan, pk, index): return [x.drop(index=index) for x in s.named(lid, plan, pk, "a drop")]
    def named(s, lid, plan, pk, what): return [x for x in s.procs if ((x.lid, x.plan) == (lid, plan) if s.keeps("the host files %s by lid and plan" % what) else x.pk == pk)]


class Judge(Party):
    """A reader of a complaint that did not relay it. It holds lists and one build, and keeps no state."""
    def __init__(s, net, lists, b): super().__init__(net, "judge"); s.lists, s.b = {H("list", x): x for x in lists if fit_list(x)}, b
    @step("inputs", "i", "l", "digests", "sig", "header", "seal", "parcel", "seed", "sid?")
    def weigh(s, inputs, i, l, digests, sig, header, seal, parcel, seed, sid=None):
        s.need(lid_from_the_list=inputs["lid"] in s.lists); keys = s.lists.get(inputs["lid"], next(iter(s.lists.values())))["keys"]
        N = len(keys); base(i in keys and l in keys and isinstance(inputs["want"], int) and 1 <= inputs["want"] <= 1024, "numbers"); nl, ns = lots_of(N, inputs["want"]), s.b["scores"]
        s.need(the_rule_of_the_own_build=(inputs["rule"], inputs["byte"]) == (rule_of(s.net, s.b, N), byte_of(s.net, s.b)),
               lengths=len(inputs["lives"]) == len(digests) == len(header["leaves"]) == N and header["sigma"].shape == (faults(N) + 1, ns), another_party=i != l)
        sid = sid_of(inputs) if s.keeps("sid from its inputs") or sid is None else sid
        s.need(the_join=s.net.valid(keys[i], sig, "join", sid, i, digests), the_life=H("ek", seal[0]) == inputs["lives"][i], the_seal=s.net.valid(*seal, "deal", head_of(sid, i, header)),
               the_length_of_the_parcel=set(parcel) == {"ct"} if l in base_of(i, N) else set(parcel) == {"ct", "item"} and parcel["item"].shape == (nl * W + masks(s.net, ns),))
        ek, leaf = flow(32, "kem", seed), header["leaves"].get(l)
        if s.keeps("the parcel gives the leaf") and leaf != (leaf_of(ek, parcel) if s.keeps("the key from the seed") else parcel_leaf(s.net, leaf, parcel)): raise Refused("the parcel gives the leaf")
        if passes(s.net, sid, i, l, N, nl, ns, header, parcel, seed) is None: return "convicted", keys[i]
        return ("stands", None) if s.keeps("no name for the sender") else ("named", keys[l])
def parcel_leaf(net, leaf, parcel): return next((x for ek in net.sks if (x := leaf_of(ek, parcel)) == leaf), None)  # the leaf under a key that the message brings


class Verifier(Party):
    """Takes lists from a source, which knows for each list how many keys may not be honest. One list serves its chain."""
    def __init__(s, net, serves): super().__init__(net, "verifier"); s.lists, s.serves = {}, serves
    def admit(s, ls, doubtful):
        N = len(ls["keys"])
        if fit_list(ls) and doubtful <= (faults(N) if s.keeps("a list is sound at its own size") else s.net.largest): s.lists[H("list", ls)] = ls
    @step("pk", "terms", "vouches", "M", "sig", "lid?")
    def verify(s, pk, terms, vouches, M, sig, lid=None):
        lid = s.serves if s.keeps("the list from the own record") or lid is None else lid; base(lid in s.lists, "list"); ls = s.lists[lid]; s.need(the_count_of_vouches_from_the_list=len(vouches) == faults(len(ls["keys"])) + 1)
        return len(vouches) > 0 and all(s.net.valid(ls["keys"].get(i), v, "vouch", lid, pk, terms) for i, v in vouches.items()) and pk[:32] == RHO and bool(R.MLDSA_Verify(pk, M, sig, b""))
