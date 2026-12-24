"""Parties that take messages, with part of the tests of Tables A and B of proofs/stateless-seven.md.

A party is a function of its store, its approvals and the request. What it passed or took travels in cookies.
Ideal: the proofs on the sums of step 3, the product tree of a link (an ideal part tests its claim, in a group of order 2^61 - 1) and signatures.
A proof of linear size stands for the proofs on bits in a link. The residues obey the relations of proofs/nunatak-wider.md, section A1, and nine partial products stand for the relation of degree ten.
"""
from _seven_values import *

COMMON = ("msg", "kind", "items", "form", "mu?", "shift?", "wide?")
WEIGHTS = np.array([2**k - (2**(k - 10) if k >= 10 else 0) for k in range(23)])
FAMILIES = ("a link proves the flags", "a link proves the residues", "a link proves the larger preimage", "a link proves the lowest bit of a residue")


def nonce_of(item): return item[0] if type(item) is tuple else item
def shaped(x, shape, top, kind=np.uint8): return isinstance(x, np.ndarray) and x.dtype == kind and x.shape == shape and bool(((0 <= x) & (x < top)).all())
def coin(n, top, *x): return (lambda low: low + (raw(H("coin", x), b"", 8 * int(np.prod(n))).view("<u8") % (top - low)).astype(np.int64).reshape(n))(3 * (top != Q))
def fold(x, mask, t): return EMB[x] ^ kmul(t, EMB[x] ^ mask)
def third(t, zero, a, b): return (lambda L: kmul(L(0, 1, 2), zero) ^ kmul(L(1, 0, 2), a) ^ kmul(L(2, 0, 1), b))(lambda i, j, k: kmul(kmul(t ^ j, t ^ k), kinv(kmul(i ^ j, i ^ k))))


class Session:
    """What a party forms from the common fields of a request."""

    def __init__(c, w, mu, kind, items, form, shift, wide, g):
        c.w, c.mu, c.kind, c.items, c.form, c.shift, c.wide, c.g = w, mu, kind, items, form, shift, wide, g
        c.add, c.n = adder(kind, w.n, form), w.z.nl if kind == "nonces" else w.z.nk
        c.V0 = w.lab("V0", w.opt("V0 names mu", mu), w.opt("V0 names the kind", kind), w.opt("V0 names the list", items), w.opt("V0 names the form", form))
        c.nonces = sorted({nonce_of(x) for x in items})

    def groups(c, nu): return c.w.groups(c.w.shift(c.mu, nu) if c.shift is None else c.shift)
    def entry(c, h, j, item): return h.entry(c.groups(nonce_of(item))[j][1], j, c.mu, item, c.g.get(nonce_of(item)), c.wide)
    def value(c, h, j, item): return h.value(c.groups(nonce_of(item))[j][1], j, c.mu, item, c.g.get(nonce_of(item)), c.wide)
    def on(c, entries, nu, j): return [entries[p][j] for p, x in enumerate(c.items) if nonce_of(x) == nu]
    def first(c, entries): return H("V1", c.V0, c.w.opt("the view absorbs entries", entries))

    def views(c, entries, replies):
        out = [c.first(entries)]
        for x in replies:
            out.append(H("V", out[-1], x))
        return out

    def run(c, h, entries, replies):
        """For each round so far and the next one: the points of x y + linear part + mask + zero, and of the masks, for each item."""
        w, out, views = c.w, [], c.views(entries, replies)
        trace = H(c.mu, c.kind, c.items, c.form, c.shift, c.wide, entries)
        for t, V in enumerate(views[:len(c.add.shape)]):
            if (h.i, h.hide, trace) not in w.memo:
                if t:
                    states = [c.add.absorb(st, l ^ o) for (st, _, l), o in zip(out[-1], replies[t - 1])]
                else:
                    states = [c.add.start([h.cover(Us, c.mu, x)[0] ^ entries[p][j][0] for j, (_, Us) in enumerate(c.groups(nonce_of(x)))]) for p, x in enumerate(c.items)]
                w.memo[h.i, h.hide, trace] = [(st, *c.terms(h, st, V, views[0], t, x)) for st, x in zip(states, c.items)]
            out.append(w.memo[h.i, h.hide, trace])
            trace = H(trace, replies[t]) if t < len(replies) else None
        return out

    def terms(c, h, st, V, V1, t, item):
        w, (x, y, u, product, shown) = c.w, c.add.plan(st)
        top, item, at_ = np.array([s is not None for s in shown])[:, None], w.opt("places name the item", item), V if w.has("masks read the view") else V1
        l = h.bits(None, w.lab("l", at_, t, item), x.size).reshape(x.shape)
        if top.any():
            l = np.where(top, h.bits(None, w.lab("eta", V if w.has("eta reads the view") else c.V0, t, item), x.size).reshape(x.shape), l)
        zero, power = np.zeros_like(x), 1
        for e in range(w.f * (h.i is not None)):
            power = MUL[power, h.i + 1]
            zero ^= MUL[power * (e == w.f - 1 or w.has("a zero has f parts"))][h.bits(None, w.lab("z", at_, t, item, e), x.size, nibs if w.has("zeros lie in the field") else bits).reshape(x.shape)]
        return MUL[x, y] ^ u ^ l ^ zero * (np.array(product)[:, None] & (~top | w.has("a zero on a top bit with a product"))), l

    def sent(c, h, entries, replies, t, windows):
        weights = np.array([weight(tuple(l for l in W if l != h.i), 0, h.i + 1)[0] * (h.i in W) for W in windows])
        return np.array([MUL[weights[:, None], term] & 1 for _, term, _ in c.run(h, entries, replies)[t]])

    def weighted(c, V, rounds):
        x = np.concatenate([r.ravel() for r in rounds])
        return int(total(kmul(EXP[int(LOG[coin(1, 65536, V)[0]]) * np.arange(1, len(x) + 1) % 65535], EMB[x])))

    def sum(c, i, entries, replies, windows):
        """The true sum of party i in a check. An ideal part gives it to the other parties in place of a proof."""
        key = ("sum", i, H(c.mu, c.kind, c.items, c.form, c.shift, c.wide, entries, replies, windows))
        if key not in c.w.memo:
            c.w.memo[key] = c.weighted(H(c.views(entries, replies)[-1], windows), [c.sent(Holder(c.w, i), entries, replies, t, W) for t, W in enumerate(windows)])
        return c.w.memo[key]

    def eta(c, h, entries, replies): return vec([run[p][2][k] for p in range(len(c.items)) for run, (_, shown) in zip(c.run(h, entries, replies), c.add.shape) for k, s in enumerate(shown) if s is not None])

    def tops(c, replies, eta):
        it = iter(eta.reshape(-1, c.n))
        return [number([v for _, v in sorted(((s, o[p][k] ^ next(it)) for o, (_, shown) in zip(replies, c.add.shape) for k, s in enumerate(shown) if s is not None), key=lambda x: x[0])]) for p in range(len(c.items))]

    def low(c, h, entries, item, ct, share): return (sum(h.cover(Us, c.mu, item)[1] + entries[c.items.index(item)][j][1] for j, (_, Us) in enumerate(c.groups(item[0]))) - 16 * times(ball(c.w.z, ct), (c.w.t - c.w.A @ share) % Q)) % Q
    def high(c, h, nu, ct, share): return (sum(h.nonce(Us, c.mu, nu)[0] for _, Us in c.groups(nu)) + 8 * times(ball(c.w.z, ct), share)) % Q


class Link:
    """A link on group j and some items of one nonce. Each method takes a holder, so it gives points or values."""

    def __init__(k, c, entries, j, covers):
        k.c, k.w, k.entries, k.j, k.covers, (k.knowers, k.Us) = c, c.w, entries, j, covers, c.groups(nonce_of(covers[0]))[j]
        k.W0 = k.w.lab("W0", k.w.opt("W0 names V1", c.first(entries)), k.w.opt("W0 names the group", j), k.w.opt("W0 names the items", covers))
        k.low, k.kb = (6, 3) if c.kind == "nonces" else (8, 4)
        k.rows, k.pool = k.low + 10, k.w.layout(c.wide)[3] * (c.kind == "attempts")
        first = [0, 1, 2, 3, 3, 5, 5, 5][:3 * k.kb - 4]      # the products of one claim share its weight
        first += range(len(first), len(first) + 22)
        one = np.r_[(np.array(first)[:, None] * c.n + np.arange(c.n)).ravel(), len(first) * c.n + np.arange(k.pool)]
        k.tie = np.concatenate([one + p * len(one) for p in range(len(covers))])
        k.count = len(k.tie)
        k.shape = dict(bits=((len(covers), k.rows, c.n), 2, np.uint8), flags=((len(covers), k.pool), 2, np.uint8), e=((k.w.z.rows,), Q, np.int64), k=((k.w.z.rows, KBITS), 2, np.uint8), p=((2,), 65536, np.int64))

    def mask(k, h, name, n, draw="bits"): return getattr(h, draw)(k.Us, k.w.lab(name, k.W0), n)

    def wires(k, h, m):
        """For each item: the bits of F, the arc, the dither, the witnesses, the residue, and the bits behind an attempt."""
        mine = k.mask(h, "bits", m["bits"].size).reshape(m["bits"].shape) ^ m["bits"]
        for x, b in zip(k.covers, mine):
            (mb, mr), (eb, er), (xi, u) = h.cover(k.Us, k.c.mu, x), k.entries[k.c.items.index(x)][k.j], h.nonce(k.Us, k.c.mu, nonce_of(x))
            parts = h.parts(k.Us, k.c.mu, x, k.c.wide) if k.pool else None
            yield np.vstack([b[:k.low], (mb ^ eb)[:-k.kb]]), (mb ^ eb)[-k.kb:], parts[0].reshape(4, -1) if parts else u, b[k.low:], (mr + er) % Q if parts else xi, xi, u, parts

    def relations(k, h, m):
        """x, y and s for each product in a claim on bits, with the family of the claim. A claim says that the sum of its x y is the sum of its s."""
        out = []
        for (F, a, u, wit, *_, parts), flags in zip(k.wires(h, m), m["flags"]):
            g, sigma, p, zero = F[10:], wit[0], np.vstack([F[0], wit[1:]]), F[0] * 0
            d, l = a ^ u ^ F[:k.kb] ^ g[:k.kb], a ^ F[:k.kb] ^ u ^ 1
            out += [(d[0], zero + 1, zero, 3), (a[1] ^ u[1] ^ 1, F[1] ^ u[1] ^ 1, sigma ^ u[1] ^ 1, 1), (u[0] ^ g[0], F[0] ^ g[0], d[1] ^ F[0] ^ g[0], 1), (d[1], u[0] ^ 1, d[2] ^ 1 ^ sigma, 1), (g[1] ^ 1, l[1], zero, 1)]
            out += [(d[2], sigma, d[3] ^ u[2], 1), (a[2] ^ u[2] ^ 1, F[2] ^ u[2] ^ 1, zero, 1), (g[2] ^ 1, l[2], zero, 1)] if parts else []
            out += [(p[:9], F[1:10], p[1:], 2), (np.repeat(p[9:], 13, 0), g ^ 1, g * 0, 2)] + ([(parts[3], parts[4], flags, 0)] if parts else [])
        return *(np.concatenate([r[i].ravel() for r in out]) for i in range(3)), np.concatenate([np.full(r[0].size, r[3]) for r in out])

    def views(k, m):
        W1 = H(k.W0, m["bits"], m["flags"])
        W2 = H(W1, m.get("e"), m.get("k"))
        return W1, W2, H(W2, m.get("p"))

    def rho(k, m):
        x = coin((k.w.z.rows, len(k.covers), 1 + bool(k.pool), k.c.n), Q, "rho", H(k.W0, k.w.opt("the first coin reads the bits", m["bits"]), m["flags"]))
        return x if k.w.has("a coin for each relation") else np.repeat(x[:, :, :1], x.shape[2], 2)

    def chi(k, m): return [int(x) for x in coin(k.w.z.rows, ORDER, "chi", k.views(m)[1] if k.w.has("chi reads k") else H(k.views(m)[0], m["e"]))]
    def zeta(k, m): return int(coin(1, 65536, "zeta", k.views(m)[1 + k.w.has("the last coin reads the last values")])[0])

    def weights(k, m, family):
        W1 = H(k.W0, m["bits"], k.w.opt("the coin of the proofs reads the flags", m["flags"]))
        return coin(k.count, 65536, "r", H(W1, *(k.w.opt("the coin of the proofs reads e and k", m.get(x)) for x in "ek")))[k.tie] * np.array([k.w.has(x) for x in FAMILIES])[family]

    def shared(k, h, m):
        """S - nu, the side modulo q."""
        out = -k.mask(h, "nu", k.w.z.rows, "resid")
        for x, (*_, res, xi, _, parts), rho in zip(k.covers, k.wires(h, m), np.moveaxis(k.rho(m), 1, 0)):
            out = out + (rho[:, 0] * res % Q).sum(1)
            if parts:
                out = out + (rho[:, 1] * ((res - 2 * (k.w.A @ xi % Q) - k.w.offset(k.j, k.c.g[x[0]])) % Q) % Q).sum(1)
        return out % Q

    def gap(k, m):
        """Z - e - sum of nu + q M for each row, on the values of the wires."""
        h, w, out = Holder(k.w, None), k.w, []
        for t, rows in enumerate(k.rho(m)):
            Z = 0
            for (F, _, u2, _, _, _, u, parts), flags, rho in zip(k.wires(h, m), m["flags"], rows):
                terms = [(WEIGHTS[:, None] * rho[0], F)]
                if parts:
                    a, (c, off), n = rho[1] @ w.A % Q, (54, 95) if w.N == 7 else (22, 43), w.layout(k.c.wide)[4]
                    trit, up = np.zeros(k.pool, np.int64), parts[1].reshape(-1, w.z.nl)
                    kept = np.nonzero(flags == 0)[0][:n]
                    trit[kept] = np.concatenate([-16 * a, -48 * a, 16 * rho[1], 48 * rho[1], 144 * rho[1]])[:len(kept)]
                    terms += [(-2 * a << np.arange(3)[:, None], u), (rho[1] << np.arange(4)[:, None], u2), (trit, parts[3]), (-trit, parts[4]), (np.array([-144 << e for e in range(len(up) - 1)] + [-16 * c])[:, None] * a, up),
                              (144 * rho[1] * (not k.c.wide), parts[2]), (np.array([16 * off * int(a.sum()) - 80 * int(rho[1].sum()) * (not k.c.wide)]), np.ones(1, np.uint8))]
                Z += sum(int((x % Q * y).sum()) for x, y in terms)
            out.append(Z - int(m["e"][t]) - sum(int(resid(s, w.lab("nu", k.W0) + b"q", w.z.rows)[t]) for s, _ in h.on(k.Us)) + Q * (len(k.Us) + 1))
        return out

    def tree(k, m):
        ks = number((k.mask(Holder(k.w, None), "k", m["k"].size).reshape(m["k"].shape) ^ m["k"]).T)
        return sum(x * (y - Q * int(z)) for x, y, z in zip(k.chi(m), k.gap(m), ks)) % ORDER == 0

    def last(k, h, m):
        x, y, s, family = k.relations(h, m)
        t, (a, b), mu = k.zeta(m), k.mask(h, "mix", 2 * k.count, "elems").reshape(2, -1), k.mask(h, "p", 2, "elems") ^ m["p"]
        return vec(k=np.r_[fold(x, a, t), fold(y, b, t), third(t, total(kmul(k.weights(m, family), EMB[s])), *mu)], r=k.shared(h, m))

    def holds(k, m, opened): return (lambda f, g: total(kmul(k.weights(m, k.relations(Holder(k.w, None), m)[3]), kmul(f, g))) == opened[1][-1])(*opened[1][:-1].reshape(2, -1))

    def compose(k, F=None, flags=None, bend=lambda name, m: m):
        """The message of a prover. F, flags and bend serve cheaters."""
        h, m = Holder(k.w, None), dict(bits=np.zeros(k.shape["bits"][0], np.uint8))
        hidden, bits_ = k.mask(h, "bits", m["bits"].size).reshape(m["bits"].shape), []
        for p, (x, (_, arc, u, *_)) in enumerate(zip(k.covers, k.wires(h, m))):
            f = F[p] if F else k.c.value(h, k.j, x)[2]
            bits_.append(np.vstack([places(f, k.low), arc[1] + (f >> 1 & 1) + (u[1] ^ 1) > 1, [f % 2**e == 2**e - 1 for e in range(2, 11)]]).astype(np.uint8))
        m = dict(bits=np.array(bits_) ^ hidden, flags=np.array(flags if flags is not None else [(lambda p: p[3] & p[4])(h.parts(k.Us, k.c.mu, x, k.c.wide)) if k.pool else [] for x in k.covers], np.uint8).reshape(k.shape["flags"][0]))
        m = bend("bits", m)
        m = bend("e", m | dict(e=k.shared(h, m)))
        m = bend("k", m | dict(k=places(np.array([x // Q % 2**KBITS for x in k.gap(m)]), KBITS).T ^ k.mask(h, "k", k.w.z.rows * KBITS).reshape(-1, KBITS)))
        (x, y, _, family), (a, b) = k.relations(h, m), k.mask(h, "mix", 2 * k.count, "elems").reshape(2, -1)
        return bend("p", m | dict(p=np.array([total(kmul(k.weights(m, family), kmul(fold(x, a, t), fold(y, b, t)))) for t in (1, 2)]) ^ k.mask(h, "p", 2, "elems")))


class Member(Party):
    def __init__(s, w, i, approved=(), corrupt=False):
        super().__init__(w, i, corrupt)
        s.w, s.i, s.approved, s.h, s.full, s.share = w, i, set(approved), Holder(w, i), Holder(w, None), w.share[i]
        blocks = [set(range(w.N)) - set(K) for K in w.knowers]
        try:
            s.need(blocks_of_2f=all(len(B) == 2 * w.f for B in blocks), each_set_lies_in_a_block=all(any(set(U) <= B for B in blocks) for U in w.sets))
            s.version = True
        except Refused as e:
            s.version = w.refused.append((i, "version", e.args[0]))

    def must(s, ok):
        if not ok and not s.corrupt:
            raise Refused("form")

    def tag(s, sender, to, text): return H("tag", s.w.pairs[min(sender, to), max(sender, to)], s.w.kd, sender, to, text)
    def tags(s, *body): return (lambda text: {l: s.tag(s.i, l, text) for l in range(s.w.N) if l != s.i})(H(body))
    def state(s, sign, *body): return dict(tags=s.tags(*body), sig=s.w.sign(s.w.ids[s.i][0], s.w.kd, s.i, body) if sign else None)
    def cookie(s, *body): return H("cookie", s.w.cookies[s.i], s.w.kd, body)

    def voice(s, x, rule, *body):
        """x is (party, tag), or (party, signature, key that the message offers)."""
        if x[0] not in range(s.w.N) or x[0] == s.i:
            return False
        if len(x) == 3:
            return not s.keeps("signatures are tested") or s.w.valid(s.w.ids[x[0]][1] if s.keeps("keys from the store") else x[2], x[1], s.w.kd, x[0], body)
        return bool(rule) and not s.keeps(rule) or x[1] == s.tag(x[0], s.i, H(body))

    def fact(s, mu, kind, nu, x=None): return "fact", kind, s.w.opt("facts name mu", mu), s.w.opt("facts name the nonce", nu), s.w.opt("facts name the value" if kind == "g" else "facts name the attempt", x)
    def give(s, mu, *fact): return fact, s.cookie(*s.fact(mu, *fact)), s.tags(*s.fact(mu, *fact))

    def holds(s, mu, facts, *fact):
        own, said = facts.get(fact, (None, ()))
        if own is not None and (not s.keeps("the cookie of a fact is tested") or own == s.cookie(*s.fact(mu, *fact))):
            return True
        good = [x[0] for x in said if s.voice(x, "tags on a fact are tested", *s.fact(mu, *fact))]
        return len(set(good) if s.keeps("distinct tags on a fact") else good) >= s.w.f + s.keeps("f + 1 tags on a fact")

    def start(s, r, early=True):
        """The fields of each request (Table A). Steps 1 to 4 are early."""
        z, items, kind, facts = s.w.z, r["items"], r["kind"], r.get("facts", {})
        s.must(s.version and kind in ("nonces", "attempts") and r["form"] in ("ripple", "tree", "turned", "short") and items and all(type(x) is int if kind == "nonces" else type(x) is tuple and list(map(type, x)) == [int, int] for x in items))
        s.need(approval=r["msg"] in s.approved, a_listed_form=r["form"] in s.w.forms_, the_list_rises=rising(items))
        mu, by = r["mu"] if "mu" in r and not s.keeps("mu is formed") else s.w.mu(r["msg"]), {}
        for x in items * (kind == "attempts"):
            by.setdefault(x[0], []).append(x[1])
        s.need(no_gap_in_an_interval=all(max(a) - min(a) < len(a) for a in by.values()),
               numbers_in_range=all(0 <= nonce_of(x) < 1024 for x in items) and all(0 <= min(a) and max(a) < z.tries for a in by.values()),
               the_span_of_nonces=not by or max(by) < min(by) + z.wide, the_length_of_an_interval=all(len(a) <= z.span for a in by.values()))
        s.must(by or len(items) <= z.most)
        g = {x[1]: x[2] for x in facts if x[0] == "g" and x[1] in by}
        if by and early:
            s.must(g.keys() == by.keys())
            s.need(g_is_a_fact=lambda: all(s.holds(mu, facts, "g", nu, x) for nu, x in g.items()),
                   attempts_below_the_interval_failed=lambda: all(s.holds(mu, facts, "low", nu, a) for nu in by for a in range(min(by[nu]))),
                   unlisted_lower_nonces_failed=lambda: all(s.holds(mu, facts, "nonce", nu) for nu in range(max(by)) if nu not in by))
        c = Session(s.w, mu, kind, items, r["form"], None if s.keeps("the shift is formed") else r.get("shift"), s.w.wide if s.keeps("the width is formed") else r.get("wide", s.w.wide), {nu: np.frombuffer(x, np.uint8).astype(np.int64) for nu, x in g.items()})
        if "entries" in r:
            e, o = r["entries"], r.get("replies", [])
            form = lambda top: len(e) == len(items) and all(len(x) == s.w.n and all(shaped(b, (c.add.w, c.n), top) and shaped(v, (c.n * bool(by),), Q, np.int64) for b, v in x) for x in e)
            back = lambda top: len(o) <= len(c.add.shape) and all(shaped(x, (len(items), len(p), c.n), top) for x, (p, _) in zip(o, c.add.shape))
            s.must(form(16) and back(16))
            s.need(entries_are_bits=form(2), replies_are_bits=back(2))
        return c

    def vouch(s, c, nu, j, digest): return "vouch", s.w.opt("a vouch names V0", c.V0), s.w.opt("a vouch names the nonce", nu), s.w.opt("a vouch names the group", j), digest
    def own(s, c, nu, j, items=None): return [c.entry(s.full, j, x) for x in items or c.items if nonce_of(x) == nu]

    @step(*COMMON, "facts", "pairs", "sign")
    def enter(s, **r):
        c = s.start(r)
        s.must(all(nu in c.nonces and s.i in c.groups(nu)[j][0] for nu, j in r["pairs"]))
        return {(nu, j): (lambda e: dict(entries=e, hash=H(e), **s.state(r["sign"], *s.vouch(c, nu, j, H(e)))))(s.own(c, nu, j)) for nu, j in r["pairs"]}

    @step(*COMMON, "facts", "entries", "replies", "windows")
    def round(s, **r):
        c, t = s.start(r), len(r["replies"])
        s.must(t < len(c.add.shape) and len(r["windows"]) == len(c.add.shape[t][0]) and all(len(set(W)) == len(W) and set(W) <= set(range(s.w.N)) for W in r["windows"]))
        return c.sent(s.h, r["entries"], r["replies"], t, r["windows"])

    def listed(s, c, r):
        """The hash of the view and the list of windows of a check, and the provers."""
        W, f = r["windows"], s.w.f
        s.must(len(r["replies"]) == len(W) == len(c.add.shape) and all(len(x) == len(p) and all(len(set(y)) == len(y) in (f + 1, 2 * f + 1) and set(y) <= set(range(s.w.N)) for y in x) for x, (p, _) in zip(W, c.add.shape)))
        s.must(all(len(y) > 2 * f for x, (_, shown) in zip(W, c.add.shape) for y, top in zip(x, shown) if top is None))
        s.need(a_top_bit_with_a_product_has_a_full_window=all(len(y) > 2 * f for x, (p, _) in zip(W, c.add.shape) for y, u in zip(x, p) if u))
        return H(c.views(r["entries"], r["replies"])[-1], W), sorted({l for x in W for y in x for l in y})

    @step(*COMMON, "facts", "entries", "replies", "windows", "sign")
    def prove(s, **r):
        c = s.start(r)
        V, _ = s.listed(c, r)
        x = c.sum(s.i, r["entries"], r["replies"], r["windows"])
        return dict(sum=x, **s.state(r["sign"], "sum", V, x))

    @step(*COMMON, "facts", "entries", "replies", "windows", "sums", "tags")
    def ends(s, **r):
        c = s.start(r)
        V, who = s.listed(c, r)
        s.must(sorted(r["sums"]) == who and all(r["sums"][l] == c.sum(l, r["entries"], r["replies"], r["windows"]) if l == s.i else r["tags"].get(l, (None,))[0] == l and s.voice(r["tags"][l], None, "sum", V, r["sums"][l]) for l in who))
        return s.tags("ends", V, r["sums"])

    def vouched(s, c, r, nu, j):
        K, e, (said, given) = c.groups(nu)[j][0], c.on(r["entries"], nu, j), r["vouches"].get((nu, j), ((), None))
        digest = H(e) if s.keeps("the hash of entries is formed") or given is None else given
        good = [x[0] for x in said if (x[0] in K or not s.keeps("only knowers vouch")) and s.voice(x, "vouches are tested", *s.vouch(c, nu, j, digest))]
        mine = s.i in K and (not s.keeps("its own word needs equal entries") or H(s.own(c, nu, j)) == H(e))
        return len(set(good) if s.keeps("distinct vouches") else good) + mine >= len(K) - (not s.keeps("all knowers vouch"))

    def linked(s, V1, j, covers): return s.cookie("link", s.w.opt("a passed link names V1", V1), s.w.opt("a passed link names the group", j), s.w.opt("a passed link names its items", covers))

    def proved(s, c, r, nu, j):
        got = {x for covers, cookie in r["links"].get((nu, j), ()) if cookie == s.linked(c.first(r["entries"]), j, covers) for x in covers}
        want = {x for x in c.items if nonce_of(x) == nu}
        return want <= got if s.keeps("links cover all items") else bool(want & got)

    @step(*COMMON, "facts", "entries", "replies", "windows", "sums", "ends", "vouches", "links")
    def check(s, **r):
        c = s.start(r)
        V, who = s.listed(c, r)
        s.must(sorted(r["sums"]) == who and len({x[0] for x in r["ends"] if s.voice(x, None, "ends", V, r["sums"])}) >= 2 * s.w.f)
        s.must(all(r["sums"].get(l) == c.sum(l, r["entries"], r["replies"], r["windows"]) for l in who) and total(list(r["sums"].values())) == c.weighted(V, r["replies"]))
        s.need(each_group_is_vouched_or_linked=lambda: all(s.vouched(c, r, nu, j) or s.proved(c, r, nu, j) for nu in c.nonces for j in range(s.w.n)))
        return s.cookie("pass", s.w.opt("a pass names V", c.views(r["entries"], r["replies"])[-1]), c.mu)

    def link(s, r):
        c, covers = s.start(r), r["covers"]
        s.must(covers and rising(covers) and set(covers) <= set(c.items) and len({nonce_of(x) for x in covers}) == 1 and r["j"] in range(s.w.n))
        return Link(c, r["entries"], r["j"], covers)

    @step(*COMMON, "facts", "entries", "j", "covers", "sign")
    def compose(s, **r):
        k = s.link(r)
        s.must(s.i in k.knowers)
        s.need(a_prover_holds_its_own_entries=lambda: H(s.own(k.c, nonce_of(k.covers[0]), k.j, k.covers)) == H([k.entries[k.c.items.index(x)][k.j] for x in k.covers]))
        m = k.compose()
        return dict(message=m, **s.state(r["sign"], "link", k.views(m)[2]))

    def read(s, r):
        k, m = s.link(r), r["message"]
        s.must(m.keys() == k.shape.keys() and all(shaped(m[x], *k.shape[x]) for x in m))
        s.need(the_prover_is_a_knower=r["p"] in k.knowers)
        if r["p"] == s.i:
            s.need(a_prover_knows_its_message=lambda: H(k.compose()) == H(m))
        else:
            s.need(the_tag_of_the_prover=lambda: r["tag"][0] == r["p"] and s.voice(r["tag"], None, "link", k.views(m)[2]))
        return k, m, k.views(m)[2], k.last(s.h, m)

    def string(s, kind, V, item, x): return "point", kind, s.w.opt("openings name the view", V), s.w.opt("openings name the attempt", item), H(x)
    def send(s, kind, V, item, own): return dict(points=own, tags=s.tags(*s.string(kind, V, item, own)))

    def take(s, kind, V, item, own, got):
        """A robust opening, as in the base."""
        given = got["points"]
        s.must(len(given) == s.w.f and s.i not in given and all(l in range(s.w.N) and like(x, own) for l, x in given.items()))
        poly = given | {s.i: own}
        good = {x[0] for x in got["tags"] if x[0] in range(s.w.N) and s.voice(x, None, *s.string(kind, V, item, vec(*at(poly, x[0] + 1))))}
        s.w.report = s.i, {x[0] for x in got["tags"]} - good      # the senders that a refusal names
        s.must(len(good) >= 2 * s.w.f)
        return at(poly, 0)

    @step(*COMMON, "facts", "entries", "j", "covers", "p", "message", "tag")
    def show(s, **r): return (lambda k, m, W, own: s.send("link", W, None, own))(*s.read(r))

    @step(*COMMON, "facts", "entries", "j", "covers", "p", "message", "tag", "opening")
    def accept(s, **r):
        k, m, W, own = s.read(r)
        x = s.take("link", W, None, own, r["opening"])
        s.need(e_is_the_opened_value=np.array_equal(x[2], m["e"]), the_last_test_on_bits=lambda: k.holds(m, x), the_last_test_of_the_tree=lambda: k.tree(m))
        return s.linked(k.c.first(k.entries), k.j, k.covers)

    def late(s, r):
        c = s.start(r, early=False)
        s.must(len(r["replies"]) == len(c.add.shape))
        return c, c.views(r["entries"], r["replies"])[-1]

    def passed(s, r, rule="a pass before eta"):
        c, V = s.late(r)
        s.need(**{rule: r["passed"] == s.cookie("pass", s.w.opt("a pass names V", V), c.mu)})
        return c, V, c.eta(s.h, r["entries"], r["replies"])

    @step(*COMMON, "entries", "replies", "passed")
    def unmask(s, **r): return (lambda c, V, own: s.send("eta", V, None, own))(*s.passed(r))

    def took(s, c, V, tops): return s.cookie("top", s.w.opt("what it took names V", V), c.mu, s.w.opt("what it took holds w1", tops))

    @step(*COMMON, "entries", "replies", "passed", "opening")
    def tops(s, **r):
        c, V, own = s.passed(r, "a pass before the tags on eta")
        x = s.take("eta", V, None, own, r["opening"])[0]
        tops = c.tops(r["replies"], x)
        return dict(tops=tops, cookie=s.took(c, V, tops), facts=[s.give(c.mu, "g", nu, g.astype(np.uint8).tobytes()) for nu, g in zip(c.items, tops) if c.kind == "nonces"])

    def item(s, r):
        c, V = s.late(r)
        s.must(c.kind == "attempts" and r["item"] in c.items and len(r["took"][0]) == len(c.items) and all(shaped(x, (c.n,), 16, np.int64) for x in r["took"][0]))
        s.need(step_6_rests_on_what_it_took=r["took"][1] == s.took(c, V, r["took"][0]))
        w1 = r["took"][0][c.items.index(r["item"])]
        return c, V, r["item"], w1, r["ct"] if "ct" in r and not s.keeps("c is formed") else FI.challenge(c.mu, w1)

    def kept(s, kind, mu, x, ct): return s.cookie("kept", s.w.opt("a kept pass names its vector", kind), mu, s.w.opt("a kept pass names its attempt", x), s.w.opt("a kept pass names c", ct))

    @step(*COMMON, "entries", "replies", "took", "item", "ct?")
    def low(s, **r): return (lambda c, V, x, w1, ct: s.send("low", V, x, vec(r=c.low(s.h, r["entries"], x, ct, s.share))))(*s.item(r))

    @step(*COMMON, "entries", "replies", "took", "item", "opening", "verdict?")
    def low_test(s, **r):
        c, V, x, w1, ct = s.item(r)
        if "verdict" in r and not s.keeps("a fact follows an accepted opening"):
            return dict(fact=s.give(c.mu, "low", *x))
        ok = s.w.low_test(s.take("low", V, x, vec(r=c.low(s.h, r["entries"], x, ct, s.share)), r["opening"])[2], w1, ct, c.wide)
        return dict(kept=s.kept("low", c.mu, x, ct)) if ok else dict(fact=s.give(c.mu, "low", *x))

    def first(s, r):
        c, V, x, w1, ct = s.item(r)
        s.need(psi_needs_a_pass_of_the_low_part=r["kept"] == s.kept("low", c.mu, x, ct), lower_listed_attempts_failed=lambda: all(s.holds(c.mu, r["facts"], "low", *y) for y in c.items if y[0] == x[0] and y < x))
        return c, V, x, ct

    @step(*COMMON, "entries", "replies", "took", "item", "kept", "facts")
    def high(s, **r): return (lambda c, V, x, ct: s.send("high", V, x, vec(r=c.high(s.h, x[0], ct, s.share))))(*s.first(r))

    @step(*COMMON, "entries", "replies", "took", "item", "kept", "facts", "opening")
    def high_test(s, **r):
        c, V, x, ct = s.first(r)
        ok = s.w.high_test(s.take("high", V, x, vec(r=c.high(s.h, x[0], ct, s.share)), r["opening"])[2])
        return dict(kept=s.kept("high", c.mu, x, ct)) if ok else dict(fact=s.give(c.mu, "nonce", x[0]))

    @step("msg", "nu", "facts")
    def tired(s, **r):
        s.must(r["msg"] in s.approved and r["nu"] in range(1024))
        s.need(all_attempts_failed=lambda: all(s.holds(s.w.mu(r["msg"]), r["facts"], "low", r["nu"], a) for a in range(s.w.z.tries)))
        return dict(fact=s.give(s.w.mu(r["msg"]), "nonce", r["nu"]))

    @step(*COMMON, "entries", "replies", "took", "item", "kept", "facts", "copies", "points", "of?")
    def release(s, **r):
        """copies lists groups, and points lists (group, part, places)."""
        c, V, x, w1, ct = s.item(r)
        s.need(a_release_needs_a_pass_of_psi=r["kept"] == s.kept("high", c.mu, x, ct), all_lower_nonces_failed=lambda: all(s.holds(c.mu, r["facts"], "nonce", nu) for nu in range(x[0])))
        x = r["of"] if "of" in r and not s.keeps("a release opens its own attempt") else x
        gs, out = c.groups(x[0]), {}
        s.must(all(s.i in gs[j][0] for j in r["copies"]) and all(j in range(s.w.n) and part in ("u", "upper", "pool", "cover") for j, part, _ in r["points"]))
        s.need(no_mask_of_an_entry_opens=all(part != "cover" for _, part, _ in r["points"]))
        for j in r["copies"]:
            _, upper, low, first, second = s.full.parts(gs[j][1], c.mu, x, c.wide)
            out[j] = number(s.full.nonce(gs[j][1], c.mu, x[0])[1]), s.w.masks(upper, low, first, second, first & second, c.wide)[0]
        for j, part, keep in r["points"]:
            p = s.h.parts(gs[j][1], c.mu, x, c.wide)
            out[j, part] = vec(*dict(u=[s.h.nonce(gs[j][1], c.mu, x[0])[1]], upper=[p[1]], pool=[[p[3][keep], p[4][keep]]], cover=[(), (), s.h.cover(gs[j][1], c.mu, x)[1]])[part])
        return out
