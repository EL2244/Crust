"""Parties for nilas_options_inputs.py. Each step takes one message and makes the tests of Table D in proofs/nilas.md.

Keys, sessions and signatures are those of Nilas at ML-DSA-65, on rounded normal draws and SHAKE256, with ideal identity keys, no domain and no dates.
need(), keeps() and by() name a rule that a play drops. base() makes a test of specs/nilas.md or of Table D that always stays.
"""
import functools
from types import SimpleNamespace as Obj

from _inputs_kit import Net, Party, Refused, rising, step
from _one_request_parts import *

VOUCH, KEPT, CAP, WORST, LEFT = b"nilas/vouch", (b"nilas/vouch", b"nilas-87/vouch"), 640, 2402, 450
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
fft = lambda v: np.fft.fft(v * TWIST)
back = lambda x: np.rint((np.fft.ifft(x) / TWIST).real).astype(np.int64) % Q


@functools.cache
def matrix(rho):
    a = intt(expand_a(rho))
    return Obj(lo=fft(a & 4095), hi=fft(a >> 12), steer=np.array([X(k, a[:, 0]) for k in range(256)]))


def times(m, v):
    """A v modulo q, by transforms on halves of 12 bits."""
    lo, hi = fft(v % Q & 4095), fft(v % Q >> 12)
    e = lambda a, b: back(np.einsum("rsn,sn->rn", a, b))
    return (e(m.lo, lo) + ((e(m.lo, hi) + e(m.hi, lo)) % Q << 12) + ((e(m.hi, hi) << 12) % Q << 12)) % Q


def form(*options, rows=None): return dict(options=tuple(sorted(options)), rows=rows)
def reserve(f): return CAP if "cap" in f["options"] else WORST
def fits(ledger, e, held, row): return int((ledger + e).max()) + (held << 32) <= row["B"] << 32
def peaks(e): return int(e.max()) > CAP << 32
def pack(z, bz): return (z + (1 << bz - 1)) % (1 << bz)
def posterior(row, spent): return (1 / row["s"][[0, 5], 0] ** 2 + spent / (row["y"][[0, 5], 0] ** 2 - 4)) ** -0.5


def base(ok):
    if not ok:
        raise Refused("base")


class Toy(Net):
    """The net. It holds the budget that stands in the rows of the base, the oracle H with values set ahead, the kind of challenge, and the record for the judges."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.budget, n.luck, n.table, n.truth, n.runs, n.public, n.kind = None, [], {}, {}, {}, {}, "stock"

    def by(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def prefix(n, f):
        if not f["options"] or not n.by("prefix"):
            return b"nilas/"
        return b"nilas-" + flow(8, f["options"], f["rows"] if n.by("prefix names rows") else None).hex().encode() + b"/"

    def rows(n, f): return f["rows"] or {t: dict(r, B=n.budget or r["B"]) for t, r in ROWS.items()}

    def ball(n, ct): return ball(n.kind, ct)

    def H(n, mu, w1):
        x = mu + (w1.reshape(-1)[::2] | w1.reshape(-1)[1::2] << 4).astype(np.uint8).tobytes()
        if x not in n.table:
            n.table[x] = n.luck.pop() if n.luck else SH(x, 48)
        return n.table[x]


def sound(p, row):
    """The tests on a row of a form. The test on bounds is a stand-in, with the ratios of the printed rows."""
    z2, e2 = row["y"][0, 0] ** 2 + 49 * row["s"][0, 0] ** 2, row["y"][5, 0] ** 2 + (Q / 2 ** row["bw"]) ** 2 / 12
    zs, zp, es, en = row["plain"]
    p.need(posterior=bool((posterior(row, row["B"]) >= (26, 7.5)).all()), room_for_z=zs < 1 << row["bz"] - 1,
           bounds=zs ** 2 >= 100 * z2 and zp ** 2 >= 2.1 * 256 * z2 and row["v"][0] >= 0.999 * e2 and es ** 2 >= 100 * e2 and en ** 2 >= 1.39 * 1536 * (e2 + 49 * row["v"][1]))
    base(row["bw"] >= 9 and row["y"][0, 0] > 1700 and row["B"] // 49 < 1 << 13)


class Role(Party):
    """What each role does at its start."""

    def __init__(s, net, name, f, raw, corrupt=False):
        super().__init__(net, name, corrupt)
        s.raw, s.up = raw, False
        s.configure(form=f)

    @step("form")
    def configure(s, form):
        s.up = False
        base(len(form["rows"] or ()) <= 8 and (not form["rows"] or "more" in form["options"]))
        base(s.raw["T"] <= max(form["rows"] or ROWS))
        for row in (form["rows"] or {}).values():
            sound(s, row)
        s.form, s.up = form, True

    def view(s, f, prefix=None):
        """All that a form fixes for the list."""
        pre, rows, T = prefix or s.net.prefix(f), s.net.rows(f), s.raw["T"]
        row = rows[min(t for t in rows if T <= t)]
        return Obj(f=f, has=f["options"].__contains__, pre=pre, row=row, T=T, W=reserve(f), L=row["B"] // 49, lid=flow(64, pre, "list", s.raw), rho=flow(32, pre, "rho"),
                   ctx=VOUCH if s.net.by("context") else pre + b"vouch")


def spad(v, i, op): return flow(64, v.pre, "share", v.lid, i, op), rng(flow(32, v.pre, "pad", v.lid, i, op)).integers(0, Q, (6, 256))
def npad(v, kid, i, op): return flow(64, v.pre, "nonce", kid, i, op), rng(flow(32, v.pre, "npad", kid, i, op)).integers(0, 1 << v.row["bw"], (6, 256))
def key_id(v, S, F, salt, terms): return flow(64, v.pre, "key", v.lid, S, F, salt, terms)
def turns(v, kid): return exponents(v.T, v.pre, "turn", kid)
def spins(v, kid, mu, q): return exponents(v.T, v.pre, "spin", kid, mu, q["salt"], q["F"])
def most_open(v, W): return (v.row["B"] - LEFT) // W + 1


def steer(net, v, w, mu):
    x = w + matrix(v.rho).steer[:256 if v.has("more") else 16]
    kappa = int((np.maximum(0, v.row["R"] + abs(low(x)) - G2) ** 2).sum((1, 2)).argmin())
    w1 = high_bits(x[kappa])
    ct = net.H(mu, w1)
    return kappa, w1, ct, net.ball(ct)


def session(net, v, kid, S, mu, q, ops):
    """Lines 2 to 4 of Answer."""
    g, bw, pads = spins(v, kid, mu, q), v.row["bw"], [npad(v, kid, j, op) for j, op in zip(S, ops)]
    base(len(ops) == v.T and [cm for cm, _ in pads] == list(q["F"]))
    return g, steer(net, v, dec((q["total"] - sum(X(e, p) for e, (_, p) in zip(g, pads))) % (1 << bw), bw) % Q, mu)


def response_test(v, row, z, g, opened, c, t):
    return within(z, centre((X(g, dec(opened, v.row["bw"])) + mul(c, t) - times(matrix(v.rho), z)) % Q), charge(c), row, row["plain"])


def finish_sum(v, pk, z, ch):
    """Lines 1 to 3 of Combine."""
    kappa, w1, ct, c = ch
    z = z.copy()
    z[0, kappa] += 1
    w = (times(matrix(v.rho), z) - mul(c, t1_of(pk) << 13)) % Q
    h = (high_bits(w) != w1).astype(np.int64)
    return (ct, z, h) if abs(z).max() < G1 - BETA and h.sum() <= OMEGA and (use_hint(h, w) == w1).all() else None


def passes(net, pk, msg, sig):
    """The stock verifier of a library, or for a short challenge the same tests with that challenge."""
    if net.kind == "stock":
        return verify("stock", pk, b"ctx", msg, sig)
    ct, z, h = sig
    w = (times(matrix(pk[:32]), z) - mul(net.ball(ct), t1_of(pk) << 13)) % Q
    return abs(z).max() < G1 - BETA and h.sum() <= OMEGA and point(net.kind, mu_of(SH(pk, 64), b"ctx", msg), use_hint(h, w))[0] == ct


class Host(Role):
    """A party with its host and its identity signer. fault names, in words parted by spaces, what strikes the next step of its kind, or each one for "stuck" and "ledger"."""

    def __init__(s, net, i, f, raw, sk, corrupt=False, few=3):
        super().__init__(net, i, f, raw, corrupt)
        s.i, s.sk, s.few, s.lasting, s.runs, s.names, s.allowed, s.fault = i, sk, few, s.fresh(64), {}, set(), [], None

    def now(s, r, named=None):
        """The form on which a step of run r works."""
        if named and not s.keeps("no form from a request"):
            return s.view(named, r.v.pre)
        return r.v if s.keeps("a run keeps its form") else s.view(s.form, r.v.pre)

    def hit(s, kind):
        kinds = (s.fault or "").split()
        if kind in kinds:
            s.fault = " ".join(k for k in kinds if k != kind or k in ("stuck", "ledger"))
            return True

    @step("ctx", "m")
    def sign_other(s, ctx, m):
        base(ctx not in KEPT)
        return s.net.sign(s.sk, ctx, m)

    @step("name", "lid", "rho")
    def offer(s, name, lid, rho):
        base(s.up)
        v = s.view(s.form)
        if (lid, rho) != (v.lid, v.rho):
            raise Refused("prefix")
        return s.make(v, name)

    @step("name", "run")
    def riding_offer(s, name, run):
        v = s.view(s.form)
        base(run in s.runs)
        s.need(a_riding_offer_keeps_the_form=v.pre == s.runs[run].v.pre)
        return s.make(v, name)

    def make(s, v, name):
        base(s.up and name not in s.names)
        s.names.add(name)
        st = flow(144, v.pre, "draw-share", s.fresh(64), s.lasting, v.lid, s.i)
        x, (cm, p) = draw(st[112:], v.row["s"]), spad(v, s.i, st[:48])
        image = (times(matrix(v.rho), x[:5]) + x[5:]) % Q
        s.runs[name] = Obj(v=v, s1=x[:5], op=st[:48], hedge=st[48:112], cm=cm, image=image if v.has("check") else None, kid=None, tr=None)
        if v.has("check") and not s.keeps("the image is secret"):
            s.net.public[s.i, name] = image
        return dict(cm=cm, body=(image + p) % Q)

    @step("run", "terms", "S", "F", "salt", "total")
    def open(s, run, terms, S, F, salt, total):
        r = s.runs.pop(run, None)
        base(r and r.kid is None and rising(S) and s.i in S and len(S) == len(F) == r.v.T and F[S.index(s.i)] == r.cm and shaped(total, (6, 256), Q))
        r.S, r.p, r.kid = S, S.index(s.i), key_id(r.v, S, F, salt, terms)
        a = turns(r.v, r.kid)
        r.s1, r.opened, r.made, r.nonces, r.bound = X(a[r.p], r.s1), (F, total, terms, a), 0, {}, {}
        r.image = None if r.image is None else X(a[r.p], r.image) % Q
        s.runs[run] = r
        s.net.runs[s.i, r.kid] = r.log = Obj(v=r.v, s1=r.s1.copy(), reveals=[], sent=[])
        return r.op

    @step("run", "ops")
    def finish(s, run, ops):
        r = s.runs.pop(run, None)
        base(r and r.kid and not r.tr)
        F, total, terms, a = r.opened
        pads = [spad(r.v, j, op) for j, op in zip(r.S, ops)]
        base(len(ops) == r.v.T and [cm for cm, _ in pads] == list(F))
        pk = pk_encode(r.v.rho, power2round((total - sum(X(e, p) for e, (_, p) in zip(a, pads))) % Q)[0])
        r.tr, r.revealed, r.closed, r.open, r.ledger, r.failed, r.gain = SH(pk, 64), 0, 0, set(), np.zeros(128, np.int64), 0, 1
        s.runs[run] = r
        return s.net.sign(s.sk, r.v.ctx, (r.v.lid, r.S, pk, terms))

    @step("run", "name")
    def commit(s, run, name):
        r = s.runs.get(run)
        base(r and r.kid and name not in s.names)
        v = s.now(r)
        base(r.made < v.L and len(r.nonces) < 2 * most_open(v, v.W if s.keeps("n_o at the host") else WORST))
        s.names.add(name)
        st = flow(80, v.pre, "draw-nonce", s.fresh(64), r.hedge, r.kid, r.made)
        r.made += 1
        y, (cm, p) = draw(st[48:], v.row["y"]) * (not s.hit("draw")), npad(v, r.kid, s.i, st[:48])
        vec = enc((times(matrix(v.rho), y[:5]) + y[5:]) % Q, v.row["bw"])
        r.nonces[name] = Obj(y1=y[:5], op=st[:48], cm=cm, vec=vec if v.has("check") else None)
        if v.has("check") and not s.keeps("the vector is secret"):
            s.net.public[s.i, name] = vec
        return dict(cm=cm, body=(vec + p) % (1 << v.row["bw"]))

    @step("run", "name", "salt", "F", "total", "ctx", "msg")
    def reveal(s, run, name, salt, F, total, ctx, msg):
        r = s.runs.get(run)
        x = r and r.kid and r.nonces.pop(name, None)
        base(x and r.tr and (run, ctx, msg) in s.allowed and len(F) == r.v.T and F[r.p] == x.cm and r.revealed < r.v.L and shaped(total, (6, 256), 1 << r.v.row["bw"]))
        s.allowed.remove((run, ctx, msg))
        if s.hit("keep"):
            r.nonces[name] = x
        r.revealed += 1
        x.k, x.mu, x.q = r.revealed, mu_of(r.tr, ctx, msg), dict(salt=salt, F=F, total=total)
        r.open.add(x.k)
        r.bound[name] = x
        r.log.reveals.append(salt)
        s.sweep(run)
        return x.op

    def sweep(s, run):
        """The erasure of a run once no nonce can pass for budget."""
        r = s.runs[run]
        live = {x.k for x in r.bound.values()}
        stay = r.open - live if r.v.has("own") else r.open      # with the own charge a refusal closes a bound nonce
        held = min(r.v.W * sum(j < k or j > k and not r.v.has("early") for j in stay) for k in live | {r.revealed + 1}) * s.keeps("reserve")
        if not s.corrupt and not fits(r.ledger, 0, held if s.keeps("erasure by the form") else WORST * (len(r.open) - 1), r.v.row):
            del s.runs[run]

    def close(s, r, x, e):
        r.ledger, r.closed = r.ledger + e, r.closed + 1
        r.open.discard(x.k)

    @step("run", "name", "ops", "form?", "k?", "t?")
    def answer(s, run, name, ops, form=None, k=None, t=None):
        try:
            return s.respond(run, name, ops, form, k, t)
        finally:
            run in s.runs and s.runs[run].tr and s.sweep(run)

    def respond(s, run, name, ops, form, k, t):
        r = s.runs.get(run)
        x = r and r.tr and r.bound.pop(name, None)
        base(x)
        v = s.now(r, form)
        if s.hit("mu"):
            x.mu = s.net.chosen
        try:
            g, (_, _, ct, _) = session(s.net, v, r.kid, r.S, x.mu, x.q, ops)
        except Refused:
            s.keeps("an abort closes nothing") or s.close(r, x, 0)
            raise
        if s.hit("w1"):
            ct = s.net.H(x.mu, s.net.chosen)
        if s.hit("ctilde"):
            ct = s.net.chosen
        to_c = (lambda ct: s.net.chosen) if s.hit("map") else s.net.ball      # the map from ctilde to c, for both derivations
        c = to_c(ct)
        if s.hit("turn"):
            g[r.p] += 1
        e = charge(c)
        if v.has("cap") and s.keeps("peak test") and peaks(e):
            s.keeps("a peak stays open") or s.close(r, x, 0)
            raise Refused("peak test")
        k = x.k if k is None or s.keeps("the number is formed") else k
        held = len(r.open) - 1
        if v.has("early"):
            held = sum(j < k for j in r.open - {x.k}) if s.keeps("a mark for each number") else k - 1 - r.closed
        if not fits(r.ledger, e, v.W * held * s.keeps("reserve"), v.row):
            if v.has("own"):
                s.close(r, x, e if s.keeps("own charge") else 0)
            raise Refused("ledger")
        s.close(r, x, e * (not s.hit("ledger")))
        if s.hit("scale"):
            c = 50 * (np.arange(256) == 0)
        if s.hit("shift"):
            r.s1, r.gain = 8 * r.s1, 8
        y, cs = x.y1 * (not s.hit("nonce")), mul(c, r.s1)
        if s.hit("stuck"):
            cs[0, 0] &= ~1
        z = cs + X(g[r.p], y) * (not s.hit("skip")) + (np.arange(256) == 7) * bool(s.hit("flip"))
        reply = pack(cs if s.hit("pack") else z, v.row["bz"])
        if v.has("check") and s.keeps("own check"):
            again = to_c(ct) if s.keeps("c again") else c
            seen = reply - (1 << v.row["bz"] - 1) if s.keeps("the packed reply") else z
            vec = x.vec if s.keeps("the kept vector") else enc(times(matrix(v.rho), y), v.row["bw"])
            image = r.image if s.keeps("the kept image") else times(matrix(v.rho), r.s1)
            if not response_test(v, v.row, seen, g[r.p], vec, again, image if t is None or s.keeps("no image from a request") else t) and not s.hit("verdict"):
                r.ledger, r.failed = r.ledger - e * (not s.keeps("the charge stays")), r.failed + 1
                if r.failed >= s.few and s.keeps("few refusals"):
                    del s.runs[run]
                raise Refused("own check")
        r.log.sent.append((x.q["salt"], r.gain * c, ct))
        return reply


class Lead(Role):
    """The coordinator. The network calls its steps in the order of delivery. A corrupt one keeps no rule that a play drops, and no budget. begun tells whether the last key has reached Open."""

    def __init__(s, net, f, raw, hosts, corrupt=False, early_test=False):
        super().__init__(net, "lead", f, raw, corrupt)
        s.hosts, s.early_test, s.count, s.named, s.aside, s.cert, s.retired, s.sigs, s.failed, s.filed = hosts, early_test, 0, set(), set(), None, False, [], 0, None
        s.begun = False

    def label(s):
        s.count += 1
        return s.tag, s.count

    def silent(s, replies):
        s.aside |= {i for i, x in zip(s.S, replies) if x is None}
        return any(x is None for x in replies)

    def take_offers(s, S, tag, rides=None):
        v, s.tag = s.view(s.form), tag
        name, under = s.label(), s.v if rides and s.keeps("a riding offer is filed by its key") else v
        s.filed = (under.lid, under.rho), name, [s.hosts[i].riding_offer(name=name, run=rides) if rides else s.hosts[i].offer(name=name, lid=v.lid, rho=v.rho) for i in S]

    def new_key(s, S, tag, bend=None, rides=None):
        if not s.up:
            return False
        s.filed or s.take_offers(S, tag, rides)
        s.v, s.S, s.terms, s.begun = s.view(s.form), tuple(S), (1, 9), False
        v = s.v
        if s.filed[0] != (v.lid, v.rho) and s.keeps("offers keep their form"):
            s.take_offers(S, tag)
            rides = None
        (_, s.run, offers), s.filed = s.filed, None
        if any(x is None for x in offers):
            rides or s.silent(offers)      # a refusal is silence, except for a riding offer
            return False
        F, salt = tuple(x["cm"] for x in offers), s.fresh()
        s.kid = key_id(v, s.S, F, salt, s.terms)
        a = turns(v, s.kid)
        total = sum(X(e, x["body"]) for e, x in zip(a, offers)) % Q
        total = bend(a, offers) if bend else total
        ops, s.begun = [s.hosts[i].open(run=s.run, terms=s.terms, S=s.S, F=F, salt=salt, total=total) for i in S], True
        s.named |= {i for i, op, cm in zip(S, ops, F) if op is not None and spad(v, i, op)[0] != cm}
        if s.silent(ops) or s.named:
            return False
        pads = [spad(v, i, op)[1] for i, op in zip(S, ops)]
        s.t = [X(e, (x["body"] - p) % Q) % Q for e, x, p in zip(a, offers, pads)]
        s.pk = pk_encode(v.rho, power2round((total - sum(X(e, p) for e, p in zip(a, pads))) % Q)[0])
        s.cert = dict(S=s.S, pk=s.pk, terms=s.terms, vouches=[s.hosts[i].finish(run=s.run, ops=ops) for i in S])
        s.named |= {i for i, x in zip(S, s.cert["vouches"]) if x is not None and not s.net.valid(s.raw["keys"][i - 1], x, v.ctx, (v.lid, s.S, s.pk, s.terms))}
        if s.silent(s.cert["vouches"]) or s.named:
            return False
        s.stock, s.sessions, s.ledger, s.retired, s.made = [], [], np.zeros(128, np.int64), False, 0
        s.ask()      # the Commit that rides on Open
        return True

    def ask(s):
        if s.made >= s.v.L or not s.corrupt and len(s.stock) + sum(x.state == "sent" for x in s.sessions) >= 2 * most_open(s.v, s.v.W):
            return False
        name, s.made = s.label(), s.made + 1
        replies = [s.hosts[i].commit(run=s.run, name=name) for i in s.S]
        if not s.silent(replies):
            s.stock.append((name, replies))
            return True

    def held(s, x=None, more=0):
        """What the sessions other than x hold back."""
        live = [y for y in s.sessions if y is not x and y.state != "done" and (y.state != "dropped" or s.keeps("a dropped session counts"))]
        if x and s.v.has("early") and not s.keeps("each session counts"):
            return s.v.W * sum(y.n < x.n for y in live)
        return s.v.W * (len(live) + more)

    def may_go(s):
        return s.corrupt or fits(s.ledger, LEFT << 32, s.held(), s.v.row) and all(fits(s.ledger, x.e, s.held(x, 1), s.v.row) for x in s.sessions if x.state == "tested")

    def request(s, msg, bend=None):
        """A Reveal that is sent and not yet delivered, or None."""
        if not s.corrupt and (s.retired or s.aside or s.named):
            return None
        if not s.may_go() or not s.stock and s.made >= s.v.L or s.view(s.form).pre != s.v.pre and s.keeps("a new key at a change of form"):
            waits = [x for x in s.sessions if x.state != "done" and (x.state != "dropped" or not s.keeps("replaces beside dropped sessions"))]
            s.retired = not waits
            return None
        if not s.stock:
            return None
        name, cs = s.stock.pop(0)
        x = Obj(n=len(s.sessions), name=name, cs=cs, msg=msg, mu=mu_of(SH(s.pk, 64), b"ctx", msg), state="sent", q=dict(salt=s.fresh(), F=tuple(c["cm"] for c in cs)))
        x.g = spins(s.v, s.kid, x.mu, x.q)
        x.q["total"] = bend(x) if bend else sum(X(e, c["body"]) for e, c in zip(x.g, cs)) % (1 << s.v.row["bw"])
        s.sessions.append(x)
        return x

    def reveal(s, x):
        for i in s.S:
            s.hosts[i].allowed.append((s.run, b"ctx", x.msg))
        x.ops, x.state = [s.hosts[i].reveal(run=s.run, name=x.name, ctx=b"ctx", msg=x.msg, **x.q) for i in s.S], "opened"
        return not s.silent(x.ops)

    def test(s, x):
        """True if the openings go on."""
        x.ch = session(s.net, s.v, s.kid, s.S, x.mu, x.q, x.ops)[1]
        s.net.truth[x.q["salt"]], x.e = x.ch[3], charge(x.ch[3])
        if s.v.has("cap") and peaks(x.e) and s.keeps("peak test at the coordinator"):
            x.state = "dropped"
            s.keeps("asks for new Commits") and s.ask()
            return False
        if not fits(s.ledger, x.e, s.held(x), s.v.row) and s.keeps("a failure retires the key"):
            s.retired = True
            return False
        x.state = "tested"
        return True

    def answer(s, x):
        zs = [s.hosts[i].answer(run=s.run, name=x.name, ops=x.ops) for i in s.S]
        if s.silent(zs):
            return None
        zs, x.state, s.ledger = [z - (1 << s.v.row["bz"] - 1) for z in zs], "done", s.ledger + x.e
        sig = finish_sum(s.v, s.pk, sum(zs), x.ch)
        if sig is None or s.early_test:
            rows = s.net.rows(form() if not s.keeps("bounds of the form") else s.v.f if s.keeps("a key keeps its form") else s.form)
            row = rows[min(t for t in rows if s.v.T <= t)]
            s.named |= {i for j, i in enumerate(s.S) if not response_test(s.v, row, zs[j], x.g[j], (x.cs[j]["body"] - npad(s.v, s.kid, i, x.ops[j])[1]) % (1 << s.v.row["bw"]), x.ch[3], s.t[j])}
        s.failed += sig is None
        s.sigs += [(s.cert, x.msg, sig)] * (sig is not None)
        s.named or s.ask()      # the Commit that rides on Answer
        return sig


class Verifier(Role):
    @step("cert", "msg", "sig", "prefix?")
    def takes(s, cert, msg, sig, prefix=None):
        v = s.view(s.form, None if s.keeps("prefix at the verifier") else prefix)
        base(s.up and rising(cert["S"]) and all(1 <= i <= len(s.raw["keys"]) for i in cert["S"]) and len(cert["S"]) == len(cert["vouches"]) == v.T)
        base(all(s.net.valid(s.raw["keys"][i - 1], x, v.ctx, (v.lid, cert["S"], cert["pk"], cert["terms"])) for i, x in zip(cert["S"], cert["vouches"])))
        return bool(passes(s.net, cert["pk"], msg, sig))
