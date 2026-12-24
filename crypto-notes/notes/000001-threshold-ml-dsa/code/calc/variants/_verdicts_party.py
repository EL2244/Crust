"""A party of public_verdicts_inputs.py. Tests that the base makes and no play drops are made by base()."""
from _verdicts_tests import *


def ends(close):
    """A failed check ends the run, the batch or the dispute. A message out of order or on another link changes nothing."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **m):
            try:
                return f(s, **m)
            except Refused as e:
                if e.args[0] not in ("order", "one process"):
                    close(s)
                raise
        return run
    return mark


def end_run(s): s.run = None
def end_batch(s): s.b = s.d = None


class Signer(Party):
    def __init__(s, w, host, i, card, secret, corrupt):
        super().__init__(w, (host["name"], i), corrupt)
        s.w, s.host, s.i, s.card, s.kid, s.lie = w, host, i, wire(card), kid_of(card["group"]), {}
        s.ok, s.pairs, s.ck, s.disk, s.seen, s.run, s.b, s.d, s.crash = secret["ok"], dict(secret["pairs"]), secret["ck"], {}, set(), None, None, None, False
        s.T, s.N, s.table = card["group"]["T"], card["group"]["N"], card["table"]

    def base(s, ok):
        if not ok and not s.corrupt:
            raise Refused("base")

    def tags(s, x, inward=False): return {p: H("ia-echo", k, *((p, s.i) if inward else (s.i, p)), s.run["dg"], x) for p, k in s.pairs.items()}
    def point(s, d, i, nc): return ints(Q, WT, "ia-point", s.pairs[d if i == s.i else i], d, i, s.run["dg"], nc)

    def stage(s, x, n):
        if not x or x["at"] != n - 1:
            raise Refused("order")
        x["at"] = n

    @step("run", "option?")
    def k0(s, run, option=None):
        dg = s.w.dg(s.kid, s.card["t0"], run)
        s.base(dg not in s.seen)
        s.seen.add(dg)
        s.b = s.d = None
        s.run = r = dict(at=0, run=run, dg=dg, option=s.card["option"] if s.keeps("option from the description") or option is None else option)
        if s.i > s.T:
            return {}
        r["nc"] = s.fresh()
        poly = {0: signed(2**40, WT, s.ck, dg, r["nc"])} | {p: s.point(s.i, p, r["nc"]) for p in range(1, s.T + 1) if p != s.i}
        r["own"] = at(poly, s.i)
        return dict(nc=r["nc"], points={p: [(a + b) % Q for a, b in zip(at(poly, p), s.point(s.i, p, r["nc"]))] for p in range(s.T + 1, s.N + 1)})

    def samples(s, cmk, dg, bl):
        sb, e = H("ia-seed", cmk, dg), signed(ERR, 2 * DIM + 2 * WT, "ia-errors", cmk, dg)
        sa = [(dot(a, s.ok) + x) % Q for a, x in zip(halves(dg, s.i, sb), e)]
        g = [(dot(c, s.ok) + (bl[n // 2] << HIGH * (n % 2)) + x) % Q for n, (c, x) in enumerate(zip(vectors(dg, s.i, sb), e[2 * DIM:]))]
        return sb, sa, g, e

    @step("ncs", "points")
    @ends(end_run)
    def k1(s, ncs, points):
        r = s.run
        s.stage(r, 1)
        s.base(len(ncs) == s.T and (s.i > s.T or ncs[s.i - 1] == r["nc"]))
        mine = lambda d, nc: r["own"] if d == s.i else s.point(d, s.i, nc) if s.i <= s.T else [a - b for a, b in zip(points[d - 1], s.point(d, s.i, nc))]
        r |= dict(ncs=ncs, bl=[sum(c) % Q for c in zip(*[mine(d, nc) for d, nc in enumerate(ncs, 1)])], cmk=H(s.ck, r["dg"], s.fresh()))
        sb, sa, g, _ = s.samples(r["cmk"], r["dg"], r["bl"])
        name = (r["dg"] if s.keeps("a key for each run") or s.corrupt else None, s.i if s.keeps("a key for each party") or s.corrupt else None)
        r["sk"] = s.host["sig"].setdefault(name, s.fresh() if s.keeps("own bytes for the key") or s.corrupt else H("seed", sb))
        s.w.sks[flow(32, "sig", r["sk"])] = r["sk"]
        r |= dict(gh=H("ia-values", g), entry=(bond(r["dg"], s.i, H("public", r["dg"], s.i, sa), H("ia-values", g), sb), s.lie.get("key", flow(32, "sig", r["sk"])) if r["option"] else b""))
        return r["entry"]

    def listed(s): return H("ia-commitments", s.run["ncs"], s.run["entries"] if s.w.named("tags read keys") else [e[0] for e in s.run["entries"]])

    @step("entries")
    @ends(end_run)
    def k2(s, entries):
        r = s.run
        s.stage(r, 2)
        s.base(len(entries) == s.N and entries[s.i - 1][0] == r["entry"][0] and all(len(e[1]) == L * r["option"] for e in entries))
        s.need(own_key_stands=entries[s.i - 1][1] == r["entry"][1])
        r["entries"] = entries
        return s.tags(s.listed())

    @step("tags")
    @ends(end_run)
    def k3(s, tags):
        r = s.run
        s.stage(r, 3)
        s.base(tags == s.tags(s.listed(), True))
        r["list"] = [(z + b) % Q for z, b in zip(zero_sums(weights(r["dg"], r["entries"]), s.table, s.ok), r["bl"])]
        return r["list"]

    @step("lists")
    @ends(end_run)
    def k4(s, lists):
        r = s.run
        s.stage(r, 4)
        s.base(len(lists) == s.N and lists[s.i - 1] == r["list"] and lined(lists, s.T))
        r |= dict(lists=lists, rec=s.w.rec(r["dg"], r["entries"], lists))
        return s.tags(r["rec"])

    @step("tags")
    @ends(end_run)
    def k5(s, tags):
        r = s.run
        s.stage(r, 5)
        s.need(tags_at_K4=tags == s.tags(r["rec"], True))
        new, old = {k: r[k] for k in ("cmk", "gh", "dg", "run", "entries", "lists", "rec", "sk")}, s.disk.get("sk")
        s.run = s.b = s.d = None
        if s.crash:
            s.disk |= {} if s.keeps("one write") else new | dict(sk=old)
            raise Refused("crash")
        s.disk = new
        return new["rec"]

    def erase(s):
        """The share goes at a move. What stays is read late."""
        s.disk, s.ok, s.b, s.d = {} if s.keeps("the key goes with the share") else dict(sk=s.disk["sk"]), None, None, None
        s.run = None if s.keeps("erasure ends the run") else s.run
        return dict(s.run or s.disk)

    @step()
    def report(s):
        early = not s.keeps("reports what it stored") and s.run and s.run.get("rec")
        s.base(early or s.disk)
        rec = early or s.disk["rec"]
        return dict(i=s.i, rec=rec, word=s.w.vouch(s.host["name"], s.w.word(s.kid, s.i, rec)))

    @step("ctx", "msg")
    def approve(s, ctx, msg):
        if s.card["option"] or s.keeps("each sharing keeps the row"):
            s.need(approves_its_own_record=ctx != s.card["records"] or msg == s.disk.get("rec"))
        s.w.approved.add((pk_of(s.card["group"]), ctx, msg))      # beside T - 1 cheaters one approval gives a signature

    @step("digest")
    def link_proof(s, digest):
        s.need(signs_nothing_else=False)
        return s.w.sign(s.disk["sk"], digest)

    def draw(s, *x): return H("draw", s.ck, s.i, s.b["fresh"], x)
    
    def link(s, via):
        if not s.b:
            raise Refused("order")
        s.need(one_process=via == s.b["via"])

    def pool(s, j, kind):
        out = {c: signed(CLASS[c][1] << K, count(c, s.T), s.draw("pool", j, s.b["tid"], c)) for c in KIND[kind]}
        return out | (dict(uk=int.from_bytes(s.draw("unlock", j)[:NC // 2], "little")) if kind else {})

    def pads(s, c, src):
        M, out = CLASS[c][0], [0] * count(c, s.T)
        for p in others(s.b["task"]["S"], s.i):
            out = [(a + (x if s.i < p else -x)) % M for a, x in zip(out, pad(s.key(p, c), s.i, p, c, src, len(out)))]
        return out

    def key(s, p, c): return H("false") if s.lie.get("pad") == p and c != "yp" else s.pairs[p]

    def noisy(s, c, ct, j, keep):
        b, M = s.b, CLASS[c][0]
        nu = shuffle(s.pool(j, c in KIND[1])[c], b["fb"], b["tid"], j, s.i, c)
        t = [(p * M << K) // Q + n + 2 ** (K - 1) for p, n in zip(share(ct, s.ok, b["task"]["S"], s.i), nu, strict=True)]
        keep["rs"][c] = [2 ** (K - 1) - x % 2**K for x in t]
        return [(x >> K) % M for x in t]

    @step("via", "task")
    def p1(s, via, task):
        S = task["S"]
        s.base(s.disk and not s.run and task["kid"] == s.kid and 1 <= task["blocks"] <= 2 and rising(S) and len(S) == s.T and s.i in S and 1 <= S[0] and S[-1] <= s.N)
        s.d, s.b = None, dict(at=1, via=via, task=task, tid=tid_of(task), fresh=s.fresh(), kept={}, used=set(), ses=None)
        b = s.b
        b["roots"] = [s.w.commit(s.draw("salt", j, k), s.pool(j, k)) for j in range(PER * task["blocks"]) for k in (0, 1)]
        b["op"] = s.draw("coin")
        return dict(cm=H("commit-coin", b["tid"], s.i, b["op"]), jr=top(b["roots"]))

    @step("via", "cms", "fb")
    @ends(end_batch)
    def p2(s, via, cms, fb):
        s.link(via), s.stage(s.b, 2)
        s.base(cms[s.b["task"]["S"].index(s.i)] == H("commit-coin", s.b["tid"], s.i, s.b["op"]))
        s.b |= dict(cms=cms, fb=fb)
        return s.b["op"]

    @step("via", "ops", "jr")
    @ends(end_batch)
    def p3(s, via, ops, jr):
        s.link(via), s.stage(s.b, 3)
        b, S = s.b, s.b["task"]["S"]
        s.base(jr == top(b["roots"]) and len(ops) == len(S) and [H("commit-coin", b["tid"], p, o) for p, o in zip(S, ops)] == b["cms"])
        coin = H("coin", b["tid"], b["cms"], ops)
        b["blocks"] = [s.w.block(s.table, H("block", coin, n)) for n in range(b["task"]["blocks"])]
        b |= dict(sid=H("session", b["tid"], S, b["cms"], coin), digests=[[cth(c) for c in x] for x in b["blocks"]], own={})
        b["bid"] = bid = bid_of(b["sid"], b["digests"])
        for j in range(PER * len(b["blocks"])):
            x, o = b["blocks"][j // PER][j % PER], dict(rs={}, op=s.draw("opener", j))
            o["y"] = [cent(v, q) for v in s.noisy("y", rows(x, 0, NY), j, o)]
            o["w"] = [(dot(a, o["y"]) + v + p) % q for a, v, p in zip(matrix(s.card["group"]["seed"]), s.noisy("yp", rows(x, NY, NY + NW), j, o), s.pads("yp", (bid, j)))]
            o["p3"] = H("commit-w", bid, j, s.i, o["op"]) + pack([rd(v) + h for v, h in zip(o["w"], hide(bid, j, s.i, o["op"]))], 2**14)
            b["own"][j] = o
        return dict(bid=bid, parts=[o["p3"] for o in b["own"].values()])

    @step("via", "cms", "sums")
    @ends(end_batch)
    def end(s, via, cms, sums):
        s.link(via), s.stage(s.b, 4)
        s.base(cms[s.b["task"]["S"].index(s.i)] == [o["p3"][:L] for o in s.b["own"].values()])
        s.b |= dict(wcms=cms, sums=sums, view0=H("view-bodies", s.b["bid"], cms, sums))

    @step("via", "bid", "mu", "J")
    def r1(s, via, bid, mu, J):
        s.link(via)
        b = s.b
        s.base(b["at"] == 4 and not b["ses"] and bid == b["bid"] and J and rising(J) and set(J) <= b["own"].keys() - b["used"])
        b["used"] |= set(J)
        v1, rest = H("opening-view", b["view0"], J, mu), others(b["task"]["S"], s.i)
        e = lambda p, l: H("view-key", s.pairs[p], v1, l)
        b["r1"] = (bid, mu, J)
        b["ses"] = dict(at=1, r1=b["r1"], J=J, views=[b["view0"], v1], gate={p: H("ia-gate", v1, s.i, p, e(p, s.i)) for p in rest})
        vkey = functools.reduce(xor, [e(p, s.i) for p in rest])
        return dict(ops=[xor(b["own"][j]["op"], H("view-mask", v1, s.i, vkey, j)) for j in J], e={p: H("false") if s.lie.get("gate") == p else e(p, p) for p in rest})

    @step("via")
    def gate(s, via):
        s.link(via)
        s.base(s.b["ses"] and s.b["ses"]["at"] == 1)
        return s.b["ses"]["gate"]

    @step("via", "ops")
    @ends(end_batch)
    def r2(s, via, ops):
        s.link(via), s.stage(s.b["ses"], 2)
        b, e, S = s.b, s.b["ses"], s.b["task"]["S"]
        s.base(all(H("commit-w", b["bid"], j, p, ops[a][n]) == b["wcms"][a][j] for a, p in enumerate(S) for n, j in enumerate(e["J"])))
        e["views"].append(H("view-openers", e["views"][1], ops))
        for n, j in enumerate(e["J"]):
            o = b["own"][j]
            o["pick"] = H("pick", e["r1"][1], opened(b["sums"][j], b["bid"], j, S, [x[n] for x in ops]))
            o["ctv"] = ct_v(b["blocks"][j // PER], j, challenge(o["pick"]))
            o["r2"] = pack([a + p for a, p in zip(s.noisy("v", o["ctv"], j, o), s.pads("v", (e["views"][2], j, cth(o["ctv"]))))], CLASS["v"][0])
        return [b["own"][j]["r2"] for j in e["J"]]

    @step("via", "vs")
    @ends(end_batch)
    def r3(s, via, vs):
        s.link(via), s.stage(s.b["ses"], 3)
        b, e, out = s.b, s.b["ses"], []
        s.base(len(vs) == len(e["J"]) and all(0 <= v < P for v in vs))
        e["views"].append(H("view-values", e["views"][2], vs))
        for j, v in zip(e["J"], vs):
            o, at, block = b["own"][j], NC * b["task"]["S"].index(s.i), b["blocks"][j // PER]
            sw, ctz, uk = s.w.switched(s.table, o["ctv"], ct_b([block[n] for n in needs(j, 1)], v), v), ct_z(s.table, challenge(o["pick"])), s.pool(j, 1)["uk"]
            o |= dict(v=v, lockhash=lock_hash(o["ctv"], sw), ctz=cth(ctz), views=e["views"], r1=e["r1"], disputed=False)
            lock = [a + p for a, p in zip(s.noisy("lock", s.w.lock(sw, b["bid"], j, o["pick"], v, s.T), j, o), s.pads("lock", (e["views"][3], j, o["lockhash"])))]
            lock[at:at + NC] = [a + (y << 11 - NB) for a, y in zip(lock[at:], symbols(uk))]
            z = [256 * y + a + p + m for y, a, p, m in zip(o["y"], s.noisy("z", ctz, j, o), s.pads("z", (e["views"][3], j, o["ctz"])), zmask(b["bid"], j, s.i, uk))]
            true = pack(lock, 2**11) + pack(z, 256 * q)
            out.append(pack(s.lie.get("lock", lambda j, x: x)(j, lock), 2**11) + pack([z[0] + s.lie.get("z", 0)] + z[1:], 256 * q))
            o["r3"] = true if s.lie.get("disown") else out[-1]
            b["kept"][j] = o
        b["ses"] = None
        return out


def opened(sums, bid, j, S, ops): return [(x - sum(h)) % 2**14 for x, h in zip(sums, zip(*[hide(bid, j, p, o) for p, o in zip(S, ops)]))]
