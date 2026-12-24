"""Key generation with no dealer (Table E of proofs/whiteout-helped.md), takers of keys, and parties of Whiteout. Names of rules for Whiteout start with w.
The degree of a dealing and the count of signers come from the list, as in Flurry, and for Whiteout from the head."""
from _whiteout_variants import EMPTY, Base, Sizes
from _whiteout_variants_values import ROWS, weights
from _inputs_kit import H, Refused, rising, step

name = lambda rec: H("key", rec["head"], rec["rho"], rec["t"])
GENERAL = "application"


def context(w, white): return ("whiteout/key" if w.shapes("w own context") else GENERAL) if white else "helped/vouch" if w.shapes("own context") else "flurry/vouch"
def statement(w, D, kid, pk, head): return (kid, pk, head) if w.shapes("own statement") else (D, kid, pk, head)  # after the name of the list; Flurry's holds D


class Maker(Base):
    """Offer, Open and Finish at one place of a list. heads are those that its caller accepts on this list, pick is the one for the next offer, and cap bounds its offers."""

    def __init__(s, net, host, i, lst, sk, heads, cap=9, corrupt=False):
        super().__init__(net, i, corrupt)
        s.host, s.i, s.lst, s.lid, s.sk, s.heads, s.cap, s.count, s.epoch, s.crash, s.pick = host, i, lst, H("list", lst, net.domain), sk, heads, cap, {}, net.rng.bytes(8), False, 0
        s.offers, s.run, s.white = {}, None, heads[0]["form"] == "white"
        bad = lambda j: lst["keys"][j - 1] in net.bad or lst["keys"][i - 1] in net.bad
        s.K = {j: net.shared(s.lid, min(i, j), max(i, j), shown=bad(j)) for j in range(1, lst["N"] + 1)}
        s.last = {j: net.shared("lasting", *sorted((lst["keys"][i - 1], lst["keys"][j - 1])), shown=bad(j)) for j in s.K}

    def rule(s, x): return "w " * s.white + x
    def ring(s, h): return s.net.ar.ring("z" if s.white or not s.net.shapes("ring of dealings") else "p", ROWS[h["row"]])
    def cell(s, h, a, b, cm): return s.net.ar.flat(s.K[a if b == s.i else b], (s.white, "deal", s.lid, a, b, cm), s.ring(h))

    @step("lid", "rho", "head")
    def offer(s, lid, rho, head):
        h, ar, N = s.heads[s.pick], s.net.ar, s.lst["N"]
        s.valid(h)
        s.base(lid == s.lid)
        s.must(s.rule("offer origin"), h["origin"] == "made")
        s.white or s.must("head in request", head == h)
        s.must(s.rule("list at holder"), (h["T"], h["N"]) == (s.lst["T"], N))
        s.must(s.rule("rho from domain"), rho == H("rho", s.net.domain))
        book, at = (s.host if s.keeps(s.rule("count on disk")) else s).count, s.white and not s.keeps("w one count") and H(h)
        s.base(book.get(at, 0) < s.cap, "cap")
        book[at] = count = book.get(at, 0) + 1
        if s.white:
            key = s.net.F(s.last[s.i] if s.keeps("w coins secret") else s.seed(), "draw", s.seed(), s.keeps("w coins list") and s.lid, s.keeps("w coins count") and count, s.i)
        else:
            key = s.net.F(s.K[s.i], "draw", s.seed(), s.lid, s.epoch, count)
        a = ar.draw(key, "a", [v / (1 if s.keeps(s.rule("whole piece")) else N) for v in ar.spread(ROWS[h["row"]])[1]])
        op = s.net.F(key, "op")
        cm, R, Q = H(s.white, "share", s.lid, s.i, op), s.ring(h), ar.ring("q", None)
        free = [(s.i + x - 1) % N + 1 for x in range((h if s.white else s.lst)["T"] - 1)]
        u = {j: s.cell(h, s.i, j, cm) for j in s.K}
        e = {j: ar.add(R, *zip(weights([0] + free, j), [a[0]] + [u[x] for x in free]), (-1, u[j])) for j in s.K if j not in free}
        s.offers[cm] = dict(head=h, op=op, rho=rho)
        s.net.pieces[cm] = (s.corrupt, a)  # for the judge of a play
        return dict(cm=cm, e=e, body=ar.add(Q, (1, ar.image(rho, *a)), (1, ar.flat(op, (s.white, "share", s.lid, s.i), Q))))

    @step("D", "F", "salt", "total", "head")
    def open(s, D, F, salt, total, head):
        s.base(rising(D) and 1 <= D[0] and D[-1] <= s.lst["N"] and len(D) >= s.lst["T"] and len(F) == len(D) and head in s.heads and s.net.ar.fits(total, s.net.ar.ring("q", None)))
        s.must(s.rule("all contribute"), len(D) == s.lst["N"])
        x = s.offers.pop(F[D.index(s.i)], None) if s.i in D else dict(head=head, op=None, rho=H("rho", s.net.domain))
        s.base(x and (s.white or s.i in D))
        s.must(s.rule("head of offer"), head == x["head"])
        run = H(s.white, "key", s.lid, D, F, salt, head, x["rho"])
        s.run = dict(D=D, F=F, total=total, head=head, run=run, rho=x["rho"])
        return dict(op=x["op"], tags={j: s.net.F(s.K[j], s.white, "agree", run, total, s.i, j) for j in s.K if j != s.i})

    def form(s, x, ops, e):
        """Record, name and the fixed part of a disk."""
        ar, h, Q = s.net.ar, x["head"], s.net.ar.ring("q", None)
        s.base(len(ops) == len(x["D"]) and all(H(s.white, "share", s.lid, j, o) == c for j, o, c in zip(x["D"], ops, x["F"])) and ar.fits(e, s.ring(h)))
        t = ar.add(Q, (1, x["total"]), *[(-1, ar.flat(o, (s.white, "share", s.lid, j), Q)) for j, o in zip(x["D"], ops)])
        rec = dict(head=h, rho=x["rho"], t=t, pk=ar.key(x["rho"], t))
        share, kid, F = ar.add(s.ring(h), (1, e), *[(1, s.cell(h, j, s.i, c)) for j, c in zip(x["D"], x["F"])]), name(rec), s.net.F
        if s.white:
            K = {j: F(s.last[j] if s.net.shapes("w pair secret") else s.net.shared(s.lid, "group", shown=True), "pair", s.net.shapes("w pair gid") and kid, min(j, s.i), max(j, s.i)) for j in s.K}
            K[s.i] = F(s.last[s.i] if s.keeps("w own secret") else s.seed(), "own", s.seed(), s.keeps("w own gid") and kid, s.i)
        else:
            K = {j: F(s.K[j], "pair", kid, min(j, s.i), max(j, s.i)) if s.net.shapes("keys for kid") else s.K[j] for j in s.K}
        book = dict(used=0, reserved=0, made=0) if s.white else dict(merge=EMPTY(s.net), split=EMPTY(s.net))
        return kid, dict(rec=rec, i=s.i, share=share, K=K), (H("link", kid, book), book)

    @step("ops", "tags", "e")
    def finish(s, ops, tags, e):
        x, s.run = s.run, None
        s.base(x and all(tags.get(j) == s.net.F(s.K[j], s.white, "agree", x["run"], x["total"], j, s.i) for j in x["D"] if j != s.i))
        kid, fixed, state = s.form(x, ops, e)
        if s.crash and s.keeps(s.rule("disk first")):
            raise Refused("crash")
        s.crash or s.host.first(s, kid, fixed, state)
        s.kept = x
        return s.net.sign(s.sk, context(s.net, s.white), s.lid, *((kid,) if s.white else statement(s.net, x["D"], kid, fixed["rec"]["pk"], x["head"])))

    @step("ops", "e")
    def enter(s, ops, e):
        """Flurry's Enter, where the memory of the run stands for the tag keep."""
        s.must(s.rule("no enter"), False)
        kid, fixed, state = s.form(s.kept, ops, e)
        s.host.disk[kid] = (dict(fixed, K=s.host.disk[kid][0]["K"]), state)
        return True


class Taker(Base):
    """A verifier or coordinator with its own list and head."""

    def __init__(s, net, lst, head, count=None):
        super().__init__(net, "taker")
        s.lst, s.h, s.lid, s.white, s.count = lst, head, H("list", lst, net.domain), head["form"] == "white", count

    def signed(s, sigs, ctx, *m):
        ok = [j for j, sig in sigs if 1 <= j <= s.lst["N"] and s.net.valid(s.lst["keys"][j - 1], sig, ctx, s.lid, *m)]
        return len(set(ok)) if not s.white or s.keeps("w distinct signers") else len(ok)

    def enough(s): return s.lst["N"] if s.count and s.keeps("w " * s.white + "publish on all") else (s.h if s.white else s.lst)["T"]

    @step("kid", "pk", "head", "sigs", "t?", "rho?")
    def take(s, kid, pk, head, sigs, t=None, rho=None):
        """A coordinator also gets t. For Whiteout all takers get the record."""
        s.valid(s.h)
        s.must("w " * s.white + "list at taker", (s.h["T"], s.h["N"]) == (s.lst["T"], s.lst["N"]))
        s.must("w " * s.white + "head at taker", head == s.h)
        rho = rho if s.white else H("rho", s.net.domain)
        if t is not None or s.white:
            s.must("w " * s.white + "name formed", kid == name(dict(head=head, rho=rho, t=t)))
            pk = s.net.ar.key(rho, t) if s.white else pk
        s.base(s.signed(sigs, context(s.net, s.white), *((kid,) if s.white else statement(s.net, list(range(1, s.lst["N"] + 1)), kid, pk, head))) >= s.enough(), "signatures")
        s.rec, s.kid = dict(head=head, rho=rho, t=t, pk=pk), kid
        return True

    @step("D", "kid", "pk", "head", "sigs")
    def flurry(s, D, kid, pk, head, sigs):
        """Flurry's verifier, which trusts the list beside T - 1 cheaters and does not read the free bytes of the terms."""
        s.base(rising(D) and len(D) >= s.lst["T"] and 1 <= D[0] and D[-1] <= s.lst["N"] and {j for j, _ in sigs} <= set(D))
        s.base(s.signed(sigs, "flurry/vouch", D, kid, pk, head) >= s.lst["T"], "signatures")
        return True


class White(Base, Sizes):
    """A process of Whiteout, with the tests of its specification and no rotations."""

    def __init__(s, net, host, gid, corrupt=False):
        fixed, (_, s.book) = host.disk[gid]
        super().__init__(net, fixed["i"], corrupt)
        s.gid, s.i, s.rec, s.h, s.share, s.K = gid, fixed["i"], fixed["rec"], fixed["rec"]["head"], fixed["share"], fixed["K"]
        s.book.update(used=s.book["used"] + s.book["reserved"], reserved=0)
        s.nonces, s.open, s.approved = {}, {}, set()

    @step("kappa")
    def commit(s, kappa):
        s.base(s.h["T"] <= kappa <= s.h["N"])
        ar, v = s.net.ar, s.net.ar.spread(s.rows())[0]
        y = ar.draw(s.net.F(s.K[s.i], "nonce", s.seed(), kappa, s.book["made"]), "y", (v[0] / kappa, v[1] / kappa - ar.cut(s.rows(), kappa)))
        s.book["made"] += 1
        data = ar.enc(ar.image(s.rec["rho"], *y), s.rows(), kappa)
        s.nonces[H("commit", s.gid, s.i, kappa, data)] = dict(y=y[0], data=data, kappa=kappa)
        return H("commit", s.gid, s.i, kappa, data)

    @step("q")
    def reveal(s, q):
        S, x, (v, key, left) = [j for j, _ in q["list"]], s.nonces.pop(dict(q["list"]).get(s.i), None), s.net.ar.spread(s.rows())
        s.base(x and rising(S) and S[-1] <= s.h["N"] and s.h["T"] <= len(S) <= q["kappa"] == x["kappa"] and q["msg"] in s.approved)
        w = max(q["kappa"] / a / (1 / b - 1 / k) for a, b, k in zip(v, left, key)) / (len(S) - s.h["f"]) ** 2
        s.base(s.book["used"] + s.book["reserved"] + w * s.rows()["P"] <= 1 / (s.h["N"] - s.h["f"]), "room")
        s.book["reserved"] += w * s.rows()["P"]
        s.open[H(q)] = dict(x, q=q, w=w, S=S)
        return x["data"]

    def total(s, q, data):
        if len(data) == len(q["list"]) and all(cm == H("commit", s.gid, j, q["kappa"], d) for (j, cm), d in zip(q["list"], data)):
            return s.net.ar.dec(s.net.ar.add(s.ring("w", q["kappa"]), *[(1, d) for d in data]), s.rows(), q["kappa"])

    @step("at", "data")
    def respond(s, at, data):
        x, ar, R = s.open.pop(at, None), s.net.ar, s.ring("z")
        s.base(x)
        s.book["reserved"] -= x["w"] * s.rows()["P"]
        w, mu = s.total(x["q"], data), ar.mu(s.rec["pk"], x["q"]["msg"])
        ch = w is not None and s.challenge(mu, w)
        if not ch:
            raise Refused("no challenge")
        s.book["used"] += x["w"] * max(ch["spec"])
        masks = [(1 if l > s.i else -1, ar.flat(s.K[l], ("mask", s.gid, mu, ch["ct"], x["q"]["list"]), R)) for l in x["S"] if l != s.i]
        return ar.add(R, (1, x["y"]), (1, ar.times(ch["c"], weights(x["S"], 0)[x["S"].index(s.i)], s.share, R)), *masks)
