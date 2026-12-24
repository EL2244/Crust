"""The form, the dealer and the signers' exchange for nunatak_options_inputs.py: the tests of Tables A and C in proofs/nunatak.md."""
from _nunatak_options_parts import *

TAGS = lambda net, rq: (6912 + 86 * len(rq["att"])) * net.real()
vec = lambda v: b"".join(int(x).to_bytes(3, "little") for x in np.ravel(v))
unvec = lambda b: np.array([int.from_bytes(b[i:i + 3], "little") for i in range(0, len(b), 3)], np.int64)
digest = lambda salt, sid, i, x: hashlib.shake_256(b"digest" + salt + sid + bytes([i]) + x).digest(64)
chain = lambda sid, h, size: hashlib.shake_256(b"coin" + sid + h).digest(size)


def rotations(s):
    v, out = np.concatenate([8 * s[:1280], -16 * s[1280:]]).reshape(11, 256) % Q, []
    for _ in range(256):
        out.append(v.reshape(-1))
        v = np.concatenate([-v[:, -1:] % Q, v[:, :-1]], axis=1)
    return np.array(out)


def points(field, sid, dg, rels):
    """The weights and the points under Fiat-Shamir, as far as the digests reach."""
    first = chain(sid, dg[0], max(32, rels * field.size))
    h, pts = dg[0] + first[:32], []
    for g in dg[1:]:
        pts.append(field.coin(chain(sid, h + g, 40 * field.size)))
        h += g + field.write(pts[-1])
    return field.read(first)[:rels], pts


def hidden(net, f, K, sid, e):
    """The seed and the five points of the proof of signer e, as bytes and as elements."""
    field, k = FIELD[f.signers], net.seed_size(f)
    x = net.F(f, K, sid, "coins-%d" % e, 0, k + 60 * field.size)
    return x[:k], [z for z in field.read(x[k:]) if whole(z) >= 1 << 16][:5]


weights = lambda field, seed, rels: field.read(hashlib.shake_256(b"weights" + seed).digest(rels * field.size))
draws = lambda net, f, field, K, sid, p, slots: net.els(f, field, K, sid, "proof-%d" % p, 0, sum(counts(slots)) + 1)


class Machine(Party):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, "P%d" % i, corrupt)
        s.i, s.disk, s.lie = i, dict(consents=set()), {}

    @step("form")
    def keep(s, form):
        """The end of key generation, which is ideal, under a form from the caller."""
        f = Form(*form)
        if not listed(f):
            raise Refused("form")
        s.need(fields_are_listed=f.dealer in (192, 256) and f.signers in (192, 256), places_sum_to_b=(sum(f.y), sum(f.w)) == (16, 14))
        s.disk.update(form=tuple(f), pair={J: k for J, k in enumerate(s.net.pair) if J != s.i}, share={J: v for J, v in enumerate(s.net.share) if J != s.i})
        return s.start()

    @step()
    def report(s): return s.disk["form"]

    @step("forms")
    def take_key(s, forms):
        """The caller reads the form in the three reports, whose authentication is ideal, before it uses the key."""
        s.need(form_in_each_report=all(f == s.disk["form"] for f in forms))
        return True

    def start(s):
        s.form, s.K, s.s = Form(*s.disk["form"]), s.disk["pair"], s.disk["share"]
        s.waiting, s.runs, s.ran, s.g, s.att, s.batch, s.marks, s.sessions, s.approvals, s.gave = {}, {}, set(), {}, {}, {}, {}, {}, {}, set()
        return True

    def plan(s, rq, role):
        """The tests of the base on a plan."""
        if sorted(rq["roles"]) != [0, 1, 2] or rq["roles"][role] != s.i or rq["tr"] != KEY.tr or not 1 <= len(rq["att"]) <= 64 or rq["new"] < 0 or set(rq["att"]) != set(range(rq["new"] + len(rq["old"]))):
            raise Refused("plan")
        if role and s.form.sessions == "one" and s.working():
            raise Refused("a batch is in work")
        if role:
            s.olds(rq)

    def olds(s, rq):
        if any(s.g.get(at, (0, None))[1] != rq["roles"] or not s.free(at) for at in rq["old"]):
            raise Refused("old nonce")

    def table(s, session=None): return s.marks.setdefault(session if s.drops("one table of marks") else None, dict(used=set(), spent=set(), live={}))
    def free(s, at, session=None): return at not in s.table(session)["spent"] and at not in s.table(session)["live"]
    def working(s): return list(s.waiting.values()) + [r.rq for r in s.runs.values() if r.sent or r.e == 1]
    def named(s, at): return any(at in rq["old"] for rq in s.working())
    def drops(s, rule): return not s.keeps(rule) and not s.corrupt
    def keys(s, rq): return [s.K.get(i) for i in rq["roles"][::-1]]
    def tag(s, f, rq, e): return s.net.F(f, s.keys(rq)[e - 1], name(rq), "ask-%d" % e, 0, 32)

    @step("roles", "new", "old", "att")
    def propose(s, **plan):
        rq = dict(plan, tr=KEY.tr, form=tuple(s.form), n1=s.fresh())
        s.plan(rq, 1)
        s.waiting[rq["n1"]] = rq
        return rq

    @step("roles", "new", "old", "att", "tr", "form", "n1")
    def answer(s, **rq):
        f = Form(*rq["form"]) if s.drops("form from the store at the second signer") else s.form
        s.need(own_form_at_the_second_signer=rq["form"] == tuple(f))
        s.plan(rq, 2)
        rq["n2"] = s.fresh()
        if s.form.sessions == "one":
            s.runs = {k: r for k, r in s.runs.items() if r.sent}
        s.runs[name(rq)] = Run(s, rq, 2, f)
        return dict(n1=rq["n1"], n2=rq["n2"], tag=s.tag(f, rq, 2))

    @step("n1", "n2", "tag")
    def request(s, n1, n2, tag):
        if n1 not in s.waiting:
            raise Refused("not held")
        rq = dict(s.waiting.pop(n1), n2=n2)
        s.runs[name(rq)] = Run(s, rq, 1)
        return dict(rq=rq, tags=(s.tag(s.form, rq, 1), tag))

    @step("rq", "tags", "form?")
    def deal(s, rq, tags, form=None):
        net, sid = s.net, name(rq)
        f = s.lie.get("form") or (Form(*form) if form and not s.keeps("form from the store at the dealer") else s.form)
        s.need(own_form_at_the_dealer=rq["form"] == tuple(f))
        s.plan(rq, 0)
        if not s.corrupt and tags != (s.tag(f, rq, 1), s.tag(f, rq, 2)):
            raise Refused("request tags")
        (A, B, _), parts = s.keys(rq), [b"", b""]
        if not net.ideal:
            parts = s.engine(f, rq, sid, A, B)
        if net.real():
            for e, (K, V) in enumerate(((A, B), (B, A))):
                chi, masks = net.checker(f, V, sid)
                parts[e] += vec((rotations(s.s[rq["roles"][2 - e]]) @ chi.T + masks) % Q)
                for t, at in enumerate(places(rq)):
                    p, k = net.piece(f, K, sid, t, at), net.draw(f, V, sid, "tag-masks", t, Q, 18)
                    parts[e] += net.eta_tag(f, V, sid, t, p["eta"]) + vec((chi[:, :1280] @ p["xi"] + k[:9]) % Q) + vec((chi[:, 1280:] @ p["low"] + k[9:]) % Q)
        out = [xor(x, net.F(f, K, sid, "dealer", 0, len(x))) for x, K in zip(parts, (A, B))]
        out = [x + net.link(f, K, sid, x) for x, K in zip(out, (A, B))]
        if not s.corrupt:
            net.seen["parts"] += out
        return out

    def engine(s, f, rq, sid, A, B):
        net, one, two, big, field = s.net, [], [], FIELD[f.dealer], FIELD[f.signers]
        progs = [(side, Program(net, side, getattr(f, side)), k) for side, k in (("y", rq["new"]), ("w", len(rq["att"]))) if k]
        for side, p, k in progs:
            IA, IB = net.indices(f, A, rq, side), net.indices(f, B, rq, side)
            h1, h2 = p.add(p.halves(f, A, sid, side, k, True), IA), p.halves(f, B, sid, side, k, False)
            total_ = (IA + IB) % (1 << p.nb)
            val = {("a", i): x for i, x in enumerate(bits(total_, p.nb))} | {m: h1[m] ^ h2[m] for m in p.masks}
            net.seen["a", sid, side] = val
            carries = bits(total_ ^ IA ^ IB, p.nb)
            for w, kind, yz in p.dealt:
                val[w] = (carries[w[1]] if yz is None else val[yz[0]] & val[yz[1]]) ^ s.lie.get((side, w), 0)
                h2[w] = val[w] ^ h1[w]
            one.append(h1), two.append(p.add(h2, IB))
        salt = net.F(f, B, sid, "salt", 0, 32)
        s.lie.get("grind", lambda *a: None)(big, sid, salt, progs, two)
        dealt = b"".join(raw([h[w] for w, _, _ in p.dealt]) for (_, p, _), h in zip(progs, two))
        (u, _, rel), (v, _, _) = (table([p.of_dealer(h, first) for (_, p, _), h in zip(progs, hs)]) for hs, first in ((one, True), (two, False)))
        P, dg, levels = Prover(big, u, v, rel, draws(net, f, big, A, sid, 0, len(rel)), net.els(f, big, B, sid, "proof-0", 0, 1)[0]), [digest(salt, sid, 0, dealt)], b""
        for i in range(1, 6):
            wt, pts = points(big, sid, dg, rel[-1] + 1)
            M = P.level(pts[-1] if pts else wt)
            levels += M
            dg.append(digest(salt, sid, i, M))
        rest = []
        for e, hs, mine, other in ((2, two, B, A), (1, one, A, B)):      # what the peer of signer e needs as second verifier
            u, lin, rel = table([p.of_prover(h) for (_, p, _), h in zip(progs, hs)])
            seed, pts = hidden(net, f, other, sid, e)
            pair = Verifier(field, u, lin, rel, True, weights(field, seed, rel[-1] + 1)).alone(draws(net, f, field, mine, sid, e, len(rel)), pts)
            k = net.els(f, field, mine, sid, "coin-keys-%d" % e, 0, 6)
            rest.append(field.write(np.array(pair)) + field.write(vmul(np.array([field.read(seed[:field.size])[0]] + pts[:4]), np.repeat(k[:1], 5, 0), *field.tail) ^ k[1:]))
        return [b"".join(dg) + rest[0], dealt + levels + rest[1]]

    def guarded(s, sid, f):
        """A refusal ends the batch."""
        if sid not in s.runs:
            raise Refused("no such batch")
        try:
            return f(s.runs[sid])
        except Refused:
            r = s.runs.pop(sid)
            if r.sent:
                s.table()["spent"].update(r.rq["old"])
            raise

    @step("sid", "part")
    def begin(s, sid, part): return s.guarded(sid, lambda r: r.begin(part))

    @step("sid")
    def send(s, sid): return s.guarded(sid, lambda r: r.send())

    @step("sid", "body")
    def take(s, sid, body): return s.guarded(sid, lambda r: r.take(body))


class Cut:
    def __init__(c, x): c.x, c.at = x, 0

    def __call__(c, k):
        if c.at + k > len(c.x):
            raise Refused("length")
        c.at += k
        return c.x[c.at - k:c.at]


class Run:
    """One batch at signer e."""

    def __init__(r, s, rq, e, f=None):
        r.s, r.net, r.rq, r.e, r.f, r.sid, r.sent, r.taken, r.begun, r.mine = s, s.net, rq, e, f or s.form, name(rq), 0, 0, False, None
        r.K, r.C = s.keys(rq)[e - 1], s.keys(rq)[2]
        r.shown = r.coins = r.levels = r.heard = 0
        r.coin, r.passed, r.ended, r.closed, r.P, r.out = None, set(), False, False, None, []
        s.own = r

    def begin(r, part):
        net, f, s, big, field = r.net, r.f, r.s, FIELD[r.f.dealer], FIELD[r.f.signers]
        k = 32 if f.prf == "kmac" else field.size
        r.progs = [] if net.ideal else [(side, Program(net, side, getattr(f, side)), n) for side, n in (("y", r.rq["new"]), ("w", len(r.rq["att"]))) if n]
        slots = lambda kept: sum(n * net.n[side] // 16 * kept(p) for side, p, n in r.progs)
        size = 384 if r.e == 1 else 2 * slots(lambda p: len(p.dealt)) + big.size * sum(counts(slots(lambda p: 2 * sum(p.checked(x[1]) for x in p.dealt))))
        r.most = 2 * slots(lambda p: len(p.opens)) + 64 * 32 + 7 * 32 + 5
        if f.prf == "aes":
            s.need(lengths_before_pad_and_tag=len(part) == (size + 7 * field.size) * (not net.ideal) + TAGS(net, r.rq) + k)
        if r.begun or r.sid in s.ran or len(part) < k or not s.corrupt and net.link(f, r.K, r.sid, part[:-k]) != part[-k:]:
            raise Refused("part")
        r.begun = True
        s.olds(r.rq)
        c = Cut(xor(part[:-k], net.F(f, r.K, r.sid, "dealer", 0, len(part) - k)))
        if not net.ideal:
            r.h = [p.halves(f, r.K, r.sid, side, k, r.e == 1) for side, p, k in r.progs]
            dealt = b""
            for (side, p, k), h in zip(r.progs, r.h):
                if r.e == 2:
                    x = c(len(p.dealt) * k * net.n[side] // 8)
                    dealt += x
                    h.update(zip([w for w, _, _ in p.dealt], planes(x, k * net.n[side])))
                p.add(h, net.indices(f, r.K, r.rq, side))
            t, lin, rel = table([p.of_dealer(h, r.e == 1) for (_, p, _), h in zip(r.progs, r.h)])
            if r.e == 1:
                dg = [c(64) for _ in range(6)]
                wt, pts = points(big, r.sid, dg, rel[-1] + 1)
                r.pair = Verifier(big, t, lin, rel, True, wt).alone(draws(net, f, big, r.K, r.sid, 0, len(rel)), pts)
            else:
                salt, M = net.F(f, r.K, r.sid, "salt", 0, 32), [c(k * big.size) for k in counts(len(rel))]
                dg = [digest(salt, r.sid, i, x) for i, x in enumerate([dealt] + M)]
                wt, pts = points(big, r.sid, dg, rel[-1] + 1)
                V = Verifier(big, t, lin, rel, False, wt, net.els(f, big, r.K, r.sid, "proof-0", 0, 1)[0])
                for i, x in enumerate(M):
                    V.level(big.read(x), pts[i - 1] if i else None)
                r.pair = V.finish(pts[4])
            r.T, r.pt, r.given, r.tags = b"".join(dg), big.write(pts[4]), field.read(c(2 * field.size)), [c(field.size) for _ in range(5)]
            r.seed, r.pts = hidden(net, f, r.K, r.sid, 3 - r.e)
            r.sides = []
            r.grow()
        r.signing = c(TAGS(net, r.rq))
        if c.at != len(c.x):
            raise Refused("length")
        s.corrupt or net.seen["taken parts"].append(part)
        if not net.ideal:
            return True
        g, hat, _ = net.truth(f, r.rq, r.known())
        return r.keep({at: 0 * v for at, v in g.items()}, [0 * v for v in hat]) if "blind" in s.lie else r.keep(g, hat)

    def known(r): return {at: r.s.g[at][0] for at in r.rq["old"]}

    def roundings(r): return r.known() | ({(r.sid, t): v for t, v in enumerate(r.sides[0].value().reshape(-1, r.net.n["y"]))} if r.rq["new"] else {})

    def grow(r):
        """The next side starts once the side before it is done."""
        i = len(r.sides)
        if i < len(r.progs) and (i == 0 or r.sides[-1].done()):
            side, p, _ = r.progs[i]
            r.sides.append(Side(p, r.h[i], (r.net.indices(r.f, r.C, r.rq, side, side == "w" and r.roundings()) + 1) % (1 << p.nb), r.e))

    def added(r): return len(r.sides) == len(r.progs) and r.sides[-1].done()

    def form_half(r):
        x = r.sides[-1]
        x.mine.append(r.s.lie["half"](r, x) if "half" in r.s.lie else x.half())
        r.out.append(x.mine[-1])

    def proofs(r):
        net, f, field = r.net, r.f, FIELD[r.f.signers]
        u, _, rel = table(r.s.lie["prover"](r) if "prover" in r.s.lie else [x.p.of_prover(x.h) for x in r.sides])
        r.P = Prover(field, u, table([x.factors() for x in r.sides])[0], rel, draws(net, f, field, r.K, r.sid, r.e, len(rel)), net.els(f, field, r.C, r.sid, "proof-%d" % r.e, 0, 1)[0])
        v, lin, rel = table([x.of_peer() for x in r.sides])
        r.V = Verifier(field, v, lin, rel, False, weights(field, r.seed, rel[-1] + 1), net.els(f, field, r.C, r.sid, "proof-%d" % (3 - r.e), 0, 1)[0])
        r.keys = net.els(f, field, r.K, r.sid, "coin-keys-%d" % r.e, 0, 6)

    def pad(r, e, j, size): return r.net.F(r.f, r.C, name(r.sid, r.T), "pad-%d" % r.net.sender(e), j, size)

    def send(r):
        f, field, once = r.f, FIELD[r.f.signers], r.f.exchange == "once"
        if not r.begun or r.mine is not None or not once and r.taken != r.sent + r.e - 1:
            raise Refused("order")
        s = r.s
        s.lie.get("before", lambda r: None)(r)
        if not r.added() and len(r.sides[-1].mine) == len(r.sides[-1].out):
            r.form_half()
        x = b"\1" + r.pt + FIELD[f.dealer].write(np.array(r.pair)) if not r.sent else b"\0"
        x += bytes([len(r.out)]) + b"".join(raw(h) for h in r.out)
        r.out = []
        if r.added() and r.shown < 5 and r.shown == r.heard:
            coin = r.seed if not r.shown else field.write(r.pts[r.shown - 1])
            x += b"\1" + r.s.lie.get("coin", lambda r, c: c)(r, coin) + r.tags[r.shown]
            r.shown += 1
        else:
            x += b"\0"
        if r.coin is not None:
            x += b"\1" + r.P.level(r.coin)
            r.coin, r.levels = None, r.levels + 1
        else:
            x += b"\0"
        if not r.ended and r.levels == 5 and r.passed == {0, 1}:
            x += b"\1"
            x += r.net.seal(f, r.C, r.sid, r.T, "end", r.e, r.sent, x)
            r.ended = True
        else:
            x += b"\0"
        if x == bytes(5):
            return b""
        y = x + r.net.seal(f, r.C, r.sid, r.T, "body", r.e, r.sent, x)
        y = xor(y, r.pad(r.e, r.sent, len(y)))
        r.s.ran.add(r.sid)
        r.sent += 1
        r.net.seen["bodies"].append(x)
        if once:
            r.mine = x
        else:
            r.T += x
            r.finish()
        return y

    def take(r, body):
        net, f, s, big, field, o, once = r.net, r.f, r.s, FIELD[r.f.dealer], FIELD[r.f.signers], 3 - r.e, r.f.exchange == "once"
        k = 32 if f.prf == "kmac" else field.size
        if not r.begun or once and r.mine is None or not once and r.sent != r.taken + 2 - r.e or len(body) < k:
            raise Refused("order")
        if f.prf == "aes":
            s.need(lengths_before_pad_and_tag=len(body) <= r.most)
        y = xor(body, r.pad(o, r.taken, len(body)))
        x, c = y[:-k], Cut(y[:-k])
        if not s.corrupt and net.seal(f, r.C, r.sid, r.T, "body", o, r.taken, x) != y[-k:]:
            raise Refused("MAC of a body")
        s.corrupt or net.seen["taken bodies"].append(x)
        if c(1)[0] != (r.taken == 0):
            raise Refused("flag")
        if not r.taken:
            pt, r.other = c(big.size), big.read(c(2 * big.size))
            if not s.corrupt and not (pt == r.pt and passes(big, r.pair, r.other)):
                raise Refused("proof of the dealer")
            r.passed.add(0)
        for _ in range(c(1)[0]):
            if r.added():
                raise Refused("half")
            x_ = r.sides[-1]
            x_.theirs.append(planes(c(len(x_.r[0]) // 8), len(x_.r[0]))[0])
            if len(x_.mine) == len(x_.out):
                if once:
                    raise Refused("half")
                r.form_half()
            x_.open(), r.grow()
        if r.added() and r.P is None:
            r.proofs()
        if c(1)[0]:
            if r.P is None or r.coins == 5 or r.coins != r.levels:
                raise Refused("order")
            coin, tag = c(net.seed_size(f) if not r.coins else field.size), c(field.size)
            if not s.corrupt and field.write(field.mul(field.read(coin[:field.size])[0], r.keys[0]) ^ r.keys[1 + r.coins]) != tag:
                raise Refused("tag on a coin")
            s.corrupt or net.seen["taken coins"].append(coin)
            r.coin = field.read(coin)[0] if r.coins else weights(field, coin, r.P.rel[-1] + 1)
            r.coins += 1
        if c(1)[0]:
            if r.heard == 5 or r.heard != r.shown - 1:
                raise Refused("order")
            r.V.level(field.read(c(counts(len(r.V.rel))[r.heard] * field.size)), r.pts[r.heard - 1] if r.heard else None)
            r.heard += 1
            if r.heard == 5:
                if not s.corrupt and not passes(field, r.given, r.V.finish(r.pts[4])):
                    raise Refused("proof of a signer")
                r.passed.add(1)
        if c(1)[0]:
            head = x[:c.at]
            if r.closed or c(k) != net.seal(f, r.C, r.sid, r.T, "end", o, r.taken, head) and not s.corrupt:
                raise Refused("closing MAC")
            r.closed = True
        if c.at != len(x):
            raise Refused("length")
        r.taken += 1
        r.T += x if not once else r.mine + x if r.e == 1 else x + r.mine
        r.mine = None
        r.finish()
        return True

    def finish(r):
        if r.ended and r.closed and r.mine is None and r.sid in r.s.runs:
            r.keep(r.roundings(), list(r.sides[-1].value().reshape(-1, r.net.n["w"])))

    def keep(r, g, hat):
        s, x = r.s, r.signing
        s.olds(r.rq)
        s.runs.pop(r.sid), s.ran.add(r.sid)
        s.g.update({at: (v, r.rq["roles"]) for at, v in g.items()})
        s.att.update({(r.sid, t): dict(at=at, hat=hat[t], tags=x[6912 + 86 * t:6998 + 86 * t]) for t, at in enumerate(places(r.rq))})
        s.batch[r.sid] = dict(rq=r.rq, e=r.e, U=unvec(x[:6912]).reshape(-1, 9))
        if not s.corrupt:
            r.net.seen["kept"].append((r.rq, r.f, g, hat))
        return True
