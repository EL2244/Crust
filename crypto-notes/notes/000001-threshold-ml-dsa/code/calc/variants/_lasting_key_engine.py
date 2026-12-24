"""The engine of section 2 of specs/group-key.md and the run machine of tracked Moulin, for lasting_key_tied.py."""
from _lasting_key import *


class Run:
    """The memory of one run at one party. A program is a generator that yields messages and takes replies."""

    def __init__(r, s, K, S, f, start):
        n = s.net
        r.s, r.n, r.K, r.S, r.f, r.me, r.view, r.round, r.signed, r.used = s, n, K, S, f, place(K, s.vk), H(start), 0, False, 0
        r.open, r.L, r.opened, r.lie = s.fresh(), weights(sorted(set(S))), [], s.lie
        r.coins = [n.F(r.open, "coin", i) for i in range(2)]
        r.peers = [j for j in dict.fromkeys(S) if j != r.me]

    def stream(r, key, count, *label): return r.n.stream(key, count, r.rid, *label)
    def draw(r, count, *label): return r.stream(r.open, count, *label)

    def greet(r):
        keys = {j: r.n.pair("kem") for j in r.peers if j < r.me}
        [r.n.rule((r.open,), dk) for dk, _ in keys.values()]
        body = dict(seed=H(r.open), coins=[H(c) for c in r.coins], keys={j: ek for j, (_, ek) in keys.items()})
        first = (yield dict(entry=dict(body=body, sig=r.s.sign("first", r.view, r.me, body))))["entries"]
        r.s.need(first_signed=lambda: all(r.s.valid(r.K[j - 1], e["sig"], "first", r.before, j, e["body"]) for j, e in first.items()))
        r.rid, r.first = r.view, {j: e["body"] for j, e in first.items()}
        out = {j: r.n.encaps(r.first[j]["keys"][r.me], r.n.F(r.open, "kem", r.rid, j)) for j in r.peers if j > r.me}
        got = (yield dict(entry={j: ct for j, (ct, _) in out.items()}))["entries"]
        ss = {j: out[j][1] if j > r.me else r.n.decaps(keys[j][0], got[j][r.me]) for j in r.peers}
        r.pair = {j: r.n.F(x, "pair", r.rid) for j, x in ss.items()}
        if not r.n.on("fresh pair seeds"):
            r.pair = {j: r.s.mem.setdefault(("pair", j), x) for j, x in r.pair.items()}

    def zero(r, count, rule, *use):
        """A share of zero, from pads with neighbours on the ring."""
        ring, d = sorted(r.L), r.f // 2 + 1 if r.n.on("ring distance") else 1
        near = {ring[(ring.index(r.me) + x) % len(ring)] for x in range(-d, d + 1)} - {r.me}
        return sum((r.stream(r.pair[j], count, "zero", use) * (1 if r.me < j else -1) for j in near if r.n.on(rule)), vec([0] * count))

    def fed(r, i):
        ring = sorted(r.L)
        return [ring[(ring.index(i) + x) % len(ring)] for x in range(1, min(r.f + 2, len(ring)))]

    def deal(r, forms, numbers):
        """It leaves the points of this many extracted forms and numbers."""
        per = len(r.L) - r.f if r.n.on("extract") else len(r.L)
        a, b = -(-forms // per), -(-numbers // per)
        flowing = lambda key, i, j: np.concatenate([r.stream(key, a, "row", i, j), vec(number(key, r.rid, i, j, k) for k in range(b))])
        base = {j: flowing(r.pair[j], r.me, j) for j in r.fed(r.me)}
        sent = {j: read(base, j) + r.stream(r.pair[j], a + b, "pad", r.me, j) + r.lie.get("dealt", {}).get(j, 0) for j in r.peers if j not in base}
        got = yield dict(entry={j: H(v) for j, v in sent.items()}, parts=sent)
        r.s.need(part_digest=lambda: all(H(v) == got["entries"][i].get(r.me) for i, v in got["parts"].items()))
        pts = {i: read(base, i) if i == r.me else flowing(r.pair[i], i, r.me) if r.me in r.fed(i) else got["parts"][i] - r.stream(r.pair[i], a + b, "pad", i, r.me) for i in r.L}
        rows = [sum(pts[i] * w for i, w in zip(sorted(r.L), row)) for row in cauchy(per, sorted(r.L))]
        every = [row[k] for k in range(a + b) for row in rows]
        r.forms, r.numbers = every[:a * per], every[a * per:]

    def take(r, count=1):
        r.used += count
        return r.forms[r.used - count:r.used]

    def terms(r, jobs):
        """A job (x, y, l) opens x y - l, where x is a point of a number, or 1. Its term is weighted and takes a share of zero."""
        return vec(times(x, y) - l for x, y, l in jobs) * r.L[r.me] + r.zero(len(jobs), "zero in openings", "open", r.round)

    def note(r, jobs, sums): r.opened += [(x, y, l + v) for (x, y, l), v in zip(jobs, sums, strict=True)]

    def coin(r, i, **more):
        got = (yield dict(entry=dict(share=r.coins[i], **more)))["entries"]
        r.s.need(coin_hash=lambda: all(H(e["share"]) == r.first[j]["coins"][i] for j, e in got.items()))
        return number([got[j]["share"] for j in sorted(got)])

    def check(r, a, tail=(), **more):
        """One level of interpolation over all openings, behind a triple of masks. It ends on four bare values."""
        early = None if r.n.on("coin after") else (yield from r.coin(1))
        b, l = r.take(2) if r.n.on("mask of the check") else (Lin(0), r.take(2)[1])
        m = len(r.opened)
        F = lambda k, at, head: read({0: head} | {i + 1: t[k] for i, t in enumerate(r.opened)}, at)
        jobs = [(a, b, l)] + [(F(0, e, a), F(1, e, b), x) for e, x in zip(range(m + 1, 2 * m + 1), r.take(m))]
        got = yield dict(terms=np.concatenate([r.terms(jobs), vec(tail)]), **more)
        third = {0: l + got["sums"][0]} | {i + 1: t[2] for i, t in enumerate(r.opened)} | {m + 1 + i: j[2] + v for i, (j, v) in enumerate(zip(jobs[1:], got["sums"][1:m + 1]))}
        z = early or (yield from r.coin(1))
        rest = sum(x * pow(z, i + 1, PRIME) for i, x in enumerate(r.forms[:-1] + r.numbers)) + (r.forms[-1] if r.n.on("mask of the check") else 0)
        own = vec([F(0, z, a), F(1, z, b), read(third, z), rest])
        bare = (yield dict(entry=r.lie["bare"](r, own, z) if "bare" in r.lie else own))["entries"]
        v = read(dict(list(bare.items())[:r.f + 1]))
        r.s.need(bare_degree=lambda: fits({j: x[:3] for j, x in bare.items()}, r.f), fourth_value=lambda: fits({j: x[3:] for j, x in bare.items()}, r.f),
                 bare_product=lambda: const(v[0]) is not None and same(times(v[0], v[1]), v[2]))
        return got

    def close(r):
        """The erasure of the commit round. held is what a cheater keeps, or a party that has dropped this rule."""
        r.signed, r.held = True, (r.open, r.pair)
        if r.s.keeps("erasure at the commit"):
            r.held, r.key, r.opened = (None, {}), None, []
        r.open = r.pair = r.forms = r.numbers = None

    def memory(r): return [v for k, v in vars(r).items() if k not in ("s", "n", "program")]      # what a read of the process shows; the locals of the program count as erased


class Member(Machine):
    def __init__(s, *a):
        super().__init__(*a)
        s.lie, s.height, s.links = {}, 0, {}
        s.lsk, s.lk = s.net.pair("sig")

    def linked(s, link, lk, hand, *request):
        """The handshake reads the key that the request names, as in the base. The list gives the key of each member."""
        if not s.net.valid(lk, hand, "link", link, s.vk, request):
            raise Refused("link")
        s.need(link_key=s.links.get(link) == lk)

    def begin(s, tag, run, program):
        run.program, run.link = program, tag
        s.mem[tag] = run
        run.sent = next(program)
        return run.sent

    @step("tag", "link", "entries", "sums", "parts")
    def reply(s, tag, link, entries, sums, parts):
        r = s.mem.get(tag)
        if r is None or r.program is None or link != r.coordinator:
            raise Refused("no run")
        try:
            s.need(senders=sorted(entries) == sorted(set(r.S)), own_entry=lambda: same(entries.get(r.me), r.sent.get("entry")))
            r.before, r.view, r.round = r.view, H(r.view, entries, sums), r.round + 1
            r.sent = r.program.send(dict(entries=entries, sums=sums, parts=parts))
            return r.sent
        except StopIteration:
            r.program = None
            return dict(done=True)
        except Refused:
            r.program = None
            raise

    @step("tag")
    def exit(s, tag):
        r = s.mem.get(tag)
        if r is None:
            raise Refused("no run")
        s.need(no_exit_after_signing=not r.signed)
        del s.mem[tag]
        seed, pair = r.held if r.signed else (r.open, getattr(r, "pair", {}))
        return dict(seed=seed, pair=pair)


def calls(by, link, to, *request):
    """The handshake of the machine by, which names link as the coordinator. Plays call it on cheaters, or for requests that an honest coordinator makes."""
    return dict(link=link, lk=by.lk, hand=by.net.sign(by.lsk, "link", link, to.vk, request))


def drive(net, ms, tag, link, first, hook=None, stop=99):
    """The coordinator and the network. ms maps places to machines, and first holds their first messages.
    hook(round, messages, reply, place) gives the reply for one place, or None to hold it back. It gives True if all honest members ended the program."""
    msgs = first
    for k in range(1, stop):
        net.show(msgs)
        if any(msgs.get(j) is None for j in ms):
            return False
        if all("done" in x for j, x in msgs.items() if not ms[j].corrupt):
            return True
        terms, out = [x["terms"] for x in msgs.values() if "terms" in x], {}
        for j in sorted(ms, key=lambda j: ms[j].corrupt):
            rep = dict(entries={i: msgs[i].get("entry") for i in sorted(msgs)}, sums=sum(terms) if terms else None, parts={i: x["parts"][j] for i, x in msgs.items() if j in x.get("parts", {})})
            rep = hook(k, msgs, rep, j) if hook else rep
            out[j] = rep and ms[j].reply(tag=tag, link=link, **rep)
        msgs = out
    net.show(msgs)
    return msgs
