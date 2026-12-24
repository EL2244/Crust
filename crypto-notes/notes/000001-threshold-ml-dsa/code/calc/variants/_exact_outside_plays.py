"""Plays on Tables B and C of proofs/exact-outside.md: approvals, ledgers, takes and runs."""
from _exact_outside_keys import *

GOOD = form(b"harmless")


def borrowed(how, **o):
    """h0 answers one request, and with two cheaters the servers are to sign a message that it did not approve for this key."""
    def play(n):
        w = four(n, **o); k = w.key(); s = scene(w, k, **{}); h, I, G, tk, mu, md, more = w.h[0], (0, 1, 2), s.G, s.tk, s.mu, s.md, {}
        if how == "no word": yes = w.yes(h, k, s.M, G, tk, word=False)
        if how == "mu": yes, md = w.yes(h, k, GOOD, G, tk), J("message", GOOD)
        if how == "told mu": yes, md = w.yes(h, k, GOOD, G, tk, mu=mu), J("message", GOOD)
        if how == "entry": w.word(h, outside(w, n, k, h, k.pk, n.rng.bytes(64)), s.M); yes = w.yes(h, k, s.M, G, tk, word=False)
        if how == "pf": yes = w.yes(h, k, s.M, G, tk, entry=outside(w, n, k, h, k.pk))
        if how == "context": w.word(h, k.entry, form(s.M[2:], b"test")); yes = w.yes(h, k, s.M, G, tk, word=False)
        if how == "shift":      # the second digest and the ticket that h0 is told hold mu, and the server is told one batch and a long md
            yes = w.yes(h, k, GOOD, (G[0], tk + mu[:32]), mu[32:]); G, md = G[:1], mu_of(k.pk, GOOD) + J("message", GOOD)
        if how == "long G": yes = w.yes(h, k, GOOD, G + (tk + mu[:32],), mu[32:]); md = mu_of(k.pk, GOOD) + J("message", GOOD)
        if how == "other key":      # the same group has a second key
            k2 = w.key(seed=12); M = w.find(k, s.a, pk=k2.pk); yes = w.yes(h, k2, M, G, tk); mu2 = mu_of(k2.pk, M)
            ak = w.take(k, G, tk, mu2, J("message", M), I, [w.yes(i, k, M, G, tk, mu=mu2) for i in w.x[:2]] + [yes]); sig = ak and Lead(w, k, ak, s.a, mu2).start().go().signature()
            return bool(sig) and verify(k.pk, sig, M)
        if how == "md": yes = w.yes(h, k, GOOD, G, tk); mu = mu_of(k.pk, GOOD)
        if how == "other server": yes = w.yes(h, k, s.M, G, tk); yes = yes and yes[1:] + yes[:1]; w.words.clear()
        if how == "run": ak, more = w.ask(k, GOOD, G)[0], dict(mu=mu)      # a true ask, and a request that brings another mu
        else: ak = w.take(k, G, tk, mu, md, I, [w.yes(i, k, s.M, G, tk, mu=mu, md=md) for i in w.x[:2]] + [yes])
        return w.forged(k, s.M, ak and Lead(w, k, ak, s.a, mu, **more).start().go().signature())
    return play
def shaped(shape):
    def play(n):      # the application approves what it reads as context and message, and the signature verifies on another form
        w = four(n); k = w.key(); b = w.batch(k); M = w.find(k, b.atts[0], shape=shape); sig = w.sign(k, w.ask(k, M, (b.last,) * 2)[0], b.atts[0], M)
        return w.forged(k, M, sig)
    return play
prehash = shaped(lambda m: b"\1\0" + bytes.fromhex("0609608648016503040203") + hashlib.sha512(m).digest())
short = shaped(lambda m: b"\0\xff" + m)


def cheaters(how, **o):
    """No honest signer answers."""
    def play(n):
        w = four(n, **o); k = w.key(skip=w.h[2:] if how == "no channel" else ()); x = w.x
        if not k: return False
        if how == "twice": return alone(w, k, x[:1], (0, 2, 2), 2)
        if how == "wrap": return alone(w, k, x[:1], (0, 2, -3), 2)
        if how in ("size", "Tp"): return alone(w, k, x[:2], **({"Tp": 2} if how == "Tp" else {}))
        if how == "no channel": return alone(w, k, x[:2], (0, 1, 4), 1)
        if how == "false": return alone(w, k, x[:2], (0, 1, 2), 1) if "V3" not in k.p["variants"] else alone(w, k, x[:3], (0, 1, 2))
        if how == "repeat": return alone(w, k, [x[0], x[1], x[0]], (0, 1, 0))
        kb = w.key(x[:3] + w.h[:2], 12, enrol=False)      # a group that the adversary holds, at the same servers
        if how == "keys": return alone(w, k, x[:3], (0, 1, 2), vks=tuple(i.me(k.p) for i in x[:3]))
        if how == "list": return alone(w, k, x[:3], (0, 1, 2), group=kb.p["group"])
        b = w.batch(k, wait=how == "early"); M = w.find(k, b.atts[0]); mu, md, tk, other = mu_of(k.pk, M), J("message", M), n.rng.bytes(32), w.batch(kb).last
        G, told = {"mixed": ((other, b.last), {}), "any": ((other,) * 2, {}), "low": ((other,) * 2, {})}.get(how, ((b.last,) * 2, {"kid": kb.kid}))
        ak = w.take(kb, G, tk, mu, md, (0, 1, 2), [w.yes(i, kb, M, G, tk, mu=mu) for i in x[:3]], **told)
        if how == "early": b.give()
        run = ak and Lead(w, k, ak, b.atts[0], mu).start().go()
        return run and (low_shows(w, k, run, b, mu) if how == "low" else w.forged(k, M, run.signature()))
    return play
def low_shows(w, k, run, b, mu):      # all senders of Low have sent, and the sums are the true values
    y = k.g.mv(w.true[b.atts[0]]); V = ((Q - 1) // 2 - 16 * y - high_bits(y)) * pow(16, -1, Q) + times(stock(k.g, w.true[b.atts[0]], mu).c, k.g.s2, Q)
    return all(run.whole.get(("low", i)) for i in range(4)) and (np.concatenate([run.log["low", i] for i in range(4)]) == (V.ravel() + w.true[b.gates[0]]) % Q).all()
def no_ask(how):
    def play(n):
        w = four(n); k = w.key(); s = scene(w, k)
        if how == "caller":      # the callers of the servers approve, and no signer does
            for v in w.v.values(): v.consent(kid=k.kid, M=s.M)
            return w.forged(k, s.M, Lead(w, k, None, s.a, s.mu, S=(1, 2, 3, 4), M=s.M).start().go().signature())
        return w.forged(k, s.M, Lead(w, k, n.rng.bytes(64), s.a, s.mu, mu=s.mu).start().go().signature())
    return play


def named_set(how, variants=("V1",)):
    """Under (V1) a signature needs all honest members of the set that they were told. In the play plain the ask names no set."""
    def play(n):
        w = four(n, variants=variants); k = w.key(); s = scene(w, k); h, x = w.h, w.x; yes = lambda i, I, **t: w.yes(i, k, s.M, s.G, s.tk, I, **t)
        if how == "sets": ak = w.take(k, s.G, s.tk, s.mu, s.md, (0, 2, 3), [yes(x[0], (0, 2, 3)), yes(h[0], (0, 2, 4)), yes(h[1], (0, 3, 4))])
        if how == "others": ak = w.take(k, s.G, s.tk, s.mu, s.md, (2, 3, 4), [yes(i, (2, 3, 4)) for i in x[:2] + h[:1]], at=(0, 1, 2))
        if how == "plain": ak = w.take(k, s.G, s.tk, s.mu, s.md, (0, 1, 2), [yes(x[0], None), yes(x[1], None), yes(h[0], None, variants=())], variants=())
        if how in ("short", "without"):
            I = (0, 2) if how == "short" else (0, 1, 3); ak = w.take(k, s.G, s.tk, s.mu, s.md, I, [yes(x[0], I), yes(h[0], I)] + [yes(x[1], I)] * (how != "short"))
        sig = w.sign(k, ak, s.a, s.M)
        return bool(sig) and verify(k.pk, sig, s.M) and (how != "plain" or ak == ask_of(n, k.pf, k.kid, s.G, s.tk, s.mu, s.md, None))
    return play


def two(how, N=4, **o):
    """One honest approval gives two signatures."""
    def play(n):
        w = World(n, N, **dict(flat=N == 4 and "T" not in o) | o); k = w.key()
        if not k: return False
        sets = {"O": ((1, 2, 3), (1, 4, 5))}.get(how, ((), ())); prep = {"prep": ((1, 2, 3, 4), (1, 2, 3, 5))}.get(how, (None, None))
        pro = {j: v.process() for j, v in w.v.items()} if how == "process" else None
        b, c = w.batch(k, O=sets[0], prep=prep[0]), w.batch(k, O=sets[1], prep=prep[1], wait=how == "late", to=pro); one_batch = how in ("replay", "full", "overlap", "band", "held", "spoilt", "word", "unbound", "restart", "helpers", "start", "early drop")
        a1, a2 = b.atts[0], b.atts[1] if one_batch else c.atts[0]; M = w.find(k, a1, a2, band=how == "band"); mu = mu_of(k.pk, M)
        G = (b.last,) * 2 if one_batch or how == "moved" else (b.last, c.last); ak, again = w.ask(k, M, G, **({"who": (1, 2, 3)} if how == "prep" else {}))
        if not ak: return False
        lead = lambda a, ak=ak, **x: Lead(w, k, ak, a, mu, **x).start()
        if how in ("overlap", "band"): r, t = lead(a1), lead(a2); return w.twice(k, M, r.go().signature(), t.go().signature())
        if how in ("held", "spoilt"): return w.twice(k, M, lead(a1, O=(1, 2, 3)).go(**{"hold" if how == "held" else "spoil": 3}).signature(), lead(a2, O=(1, 3, 4)).go().signature())
        if how == "helpers": return w.twice(k, M, lead(a1, S=(1, 2), mu=mu).go().signature(), lead(a2, S=(1, 3), mu=mu).go().signature())
        if how in ("O", "prep"): return w.twice(k, M, lead(a1, O=sets[0] or (1, 2, 3)).go().signature(), lead(a2, O=sets[1] or (1, 2, 3)).go().signature())
        one = lead(a1).go().signature(); more = {}
        if how == "full":
            for v in w.v.values(): v.cap = 2
            for m in (b"second", b"third"): w.ask(k, form(m), G)
        if how == "late":
            for v in w.v.values(): v.close_batch(last=b.last); v.forget(last=b.last)
            c.give()
        if how in ("restart", "early drop"):
            for v in w.v.values(): v.restart() if how == "restart" else v.forget(last=b.last)
        if how == "unbound": w.h[0].restart()
        if how in ("word", "unbound"):
            tk = n.rng.bytes(32); ak = w.take(k, G, tk, mu, J("message", M), (0, 1, 2), [w.yes(i, k, M, G, tk, word=False) for i in w.x[:2] + w.h[:1]])
        elif how == "process": ak, more = again(to=pro), dict(to=pro)
        elif how not in ("books", "start"): ak = again((c.last,) * 2) if how == "moved" else again()
        return w.twice(k, M, one, ak and lead(a2, ak, **more).go().signature())
    return play
def no_ticket(n):      # a lie at the last check uses up the ask, and a new approval on the same batches is refused
    w = four(n); k = w.key(); s = scene(w, k); Lead(w, k, w.ask(k, s.M, s.G)[0], s.a, s.mu).start().go(spoil=2).end()
    return w.ask(k, s.M, s.G)[0] is None
def first_only(n):      # an honest run on the second batch of G
    w = four(n); k = w.key(); b, s = w.batch(k), scene(w, k)
    return w.sign(k, w.ask(k, s.M, (b.last, s.b.last))[0], s.a, s.M) is None
def steered(n):      # any three of four: Top opens on one ask from a panel that the request names, and the attempt then signs a message that holds a digest of what Top has shown
    w = World(n, 4, T=3); k = w.key(); s = scene(w, k); one = w.ask(k, GOOD, s.G)[0]
    r = Lead(w, k, one, s.a, mu_of(k.pk, GOOD), O=(1, 2, 3), top=(1, 2)).start((1, 2)).go(1); M = w.find(k, s.a, word=H(r.log["top",]))
    sig = w.sign(k, w.ask(k, M, s.G)[0], s.a, M, O=(1, 3, 4))
    return r.whole.get(("top",)) and (word(r.log["top",].reshape(4, -1)) == high_bits(k.g.mv(w.true[s.a])).ravel()).all() and bool(sig) and verify(k.pk, sig, M)
def mixed_asks(n):      # any three of four, and two asks on one message: in the second run server 4 is started on the first ask
    w = World(n, 4, T=3); k = w.key(); b, c = w.batch(k), w.batch(k); G, atts = (b.last, c.last), b.atts + c.atts[:1]; M = w.find(k, *atts); p, q = w.ask(k, M, G)[0], w.ask(k, M, G)[0]
    run = lambda ak, a, O, **x: Lead(w, k, ak, a, mu_of(k.pk, M), O=O, **x).start().go().end().signature()
    return w.twice(k, M, run(p, atts[0], (1, 2, 3)), run(q, atts[1], (1, 2, 4), by={4: {"ak": p}}), run(q, atts[2], (1, 3, 4)))
def spent_gate(n):
    """A gate serves a signature, which shows its mask. After a restart it serves an attempt of a new batch that has too many hints, and w - c s2 of this attempt shows."""
    w = four(n, omega=38); k = w.key(); s = scene(w, k); one = Lead(w, k, w.ask(k, s.M, s.G)[0], s.a, s.mu).start().go().end(); sig = one.signature()
    for v in w.v.values(): v.restart()
    b = w.batch(k); a = b.atts[0]; y = w.true[a]; M = next(M for i in range(3000) for M in [form(b"fails %d" % i)] if stock(k.g, y, mu_of(k.pk, M)).sig and not stock(k.g, y, mu_of(k.pk, M), 38).sig)
    two = Lead(w, k, w.ask(k, M, (b.last,) * 2)[0], a, mu_of(k.pk, M), gate=s.b.gates[0]).start().go().end()
    if not sig or ("low", 0) not in two.log or ("z", 0) in two.log: return False
    cat = lambda r, x: np.concatenate([r.log[x, i] for i in range(4)])
    bare = lambda r: (((Q - 1) // 2 - word(r.log["top",].reshape(4, -1))) * pow(16, -1, Q) - cat(r, "low")) % Q      # w - c s2 - m
    m = k.g.mv(cat(one, "z").reshape(5, 256)) - times(sample_in_ball(sig[:48]), k.g.t1 * 2**13 + k.g.pub.t0, Q) - bare(one).reshape(6, 256)      # from public values
    return ((bare(two).reshape(6, 256) + m - k.g.mv(y) + times(stock(k.g, y, mu_of(k.pk, M)).c, k.g.s2, Q)) % Q == 0).all()
def false_z(n):
    w = four(n); k = w.key(); s = scene(w, k); sig = Lead(w, k, w.ask(k, s.M, s.G)[0], s.a, s.mu).start().go(lie=lambda z: (z + (np.arange(len(z)) == 0)) % Q).signature(honest=True)
    return bool(sig) and not verify(k.pk, sig, s.M)


def honest(tally, label, N, signatures=2, O=None, false=False, owner=None, between=None, cheats=False, size=8, **o):
    """An honest coordinator signs messages with contexts, on two batches for each ask."""
    def play(n):
        w = World(n, N, (1,) if cheats else (), **o); k = w.key(seed=20 + len(tally), dealer=owner, names=owner); named = O if k.p["named"] else (); t = tally.setdefault(label, Box(asks=0, tries=0, good=0, late=0)); live, good = [], 0
        out = Publisher(n, "publisher"); out.set(profile=k.p, links=[i.link[1] for i in k.members])
        if out.publish(kid=k.kid, pk=k.pk, reports=[(2 + j, i.report(entry=k.entry)) for j, i in enumerate(w.h)]) != k.pk: return False
        while good < signatures:
            while len(live) < 2 or len(live[-1].atts) <= size // 2: live.append(w.batch(k, size, O=named))
            for b in live[:-2]:
                for v in w.v.values(): v.close_batch(last=b.last); v.forget(last=b.last)
            t.late += not live[-2].atts; G = tuple(b.last for b in live[-2:]); M = form(b"message %d" % t.asks, b"context" * (good % 2)); mu = mu_of(k.pk, M)
            tk, I = n.rng.bytes(32), (2, 3, 4); replies = [w.yes(i, k, M, G, tk, I if "V1" in k.p["variants"] else None) for i in w.h]; bad = [bytes(3309) if "V3" in k.p["variants"] else ZERO] * false
            ak = w.take(k, G, tk, mu, J("message", M), I, bad + replies, who=O, at=(0,) * false + I); t.asks += 1; sig = None
            if not ak: return False
            while sig is None and (left := [b for b in live[-2:] if b.atts]):
                a = left[0].atts.pop(0); t.tries += 1; sig = Lead(w, k, ak, a, mu, O=O).start().go().end().signature(honest=True)
                if sig != stock(k.g, w.true[a], mu).sig: return False
            if sig is None: continue
            if not verify(k.pk, sig, M): return False
            good += 1; t.good += 1
            if between == "restart":
                for x in list(w.v.values()) + w.h: x.restart()
                live = []
            if between == "channels":
                for i in w.h:
                    for v in w.v.values(): w.channel(i, v)
        return True
    return play
