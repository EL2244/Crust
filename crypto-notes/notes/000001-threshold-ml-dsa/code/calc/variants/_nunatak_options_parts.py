"""Forms, streams, MACs, pieces and the program of the adder for nunatak_options_inputs.py (proofs/nunatak.md, section 5)."""
import collections
import hashlib
from itertools import combinations

from Cryptodome.Cipher import AES

from _fips204 import BETA, G1, G2, OMEGA, Q, challenge, expand_a, high_bits, mat, pack, pk_encode, power2round, sample_in_ball, sig_encode
from _inputs_kit import Net, Party, Refused, controls, flow, step, xor
from _ntt_layers import intt, ntt
from _nunatak_options_check import *

G, BIG = 2 * G2, FIELD[256]
Form = collections.namedtuple("Form", "schedule sessions prf y w dealer signers exchange", defaults=(5, "one", "kmac", (3,) + (1,) * 13, (3,) + (1,) * 11, 256, 256, "turns"))
RADIX = dict(y=(3,) + (2,) * 6 + (1,), w=(3,) + (2,) * 5 + (1,))
SIDE = dict(y=(16, 3), w=(14, 4))      # b and the number of top bits
LABELS = ("nonce attempt eta ask-1 ask-2 adder-y adder-w salt proof-0 proof-1 proof-2 coins-1 coins-2 coin-keys-1 coin-keys-2 dealer link pad-1 pad-2 body-1 body-2 end-1 end-2 xk mk "
          "chi key-masks eta-key tag-masks").split()
mac = lambda k, label, x: flow(32, "MAC", k, label, hashlib.sha256(x).digest())
name = lambda *a: flow(64, "name", *a)
bits = lambda v, n: ((v[None] >> np.arange(n)[:, None]) & 1).astype(np.uint8)
number = lambda b: sum(x.astype(np.int64) << i for i, x in enumerate(b))
index = lambda X, b: (X << b) // Q
raw = lambda planes: np.packbits(np.asarray(planes, np.uint8), bitorder="little").tobytes()
planes = lambda b, n: np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, n)
unpack = lambda b, w: planes(b, w).astype(np.int64) @ (1 << np.arange(w))
times = lambda c, v: intt(ntt(c) * ntt(v.reshape(-1, 256)) % Q).reshape(-1)
listed = lambda f: (f.schedule in (5, 3) and f.sessions in ("one", "many") and f.prf in ("kmac", "aes") and f.exchange in ("turns", "once")
                    and all(d[0] in (2, 3) and set(d[1:]) <= {1, 2} for d in (f.y, f.w)))


def pull(x, at, size, w, m, count):
    """A sampler of specs/nunatak.md, section 2: candidates of size bytes from byte at on, cut to w bits and kept below m. Gives count values and the byte at which the stream goes on."""
    v = np.frombuffer(x, np.uint8, (len(x) - at) // size * size, at).reshape(-1, size).astype(np.int64) @ (256 ** np.arange(size)) & (1 << w) - 1
    kept = np.flatnonzero(v < m)[:count]
    return v[kept], at + size * (kept[count - 1] + 1)


class Key:
    def __init__(k, seed):
        r = np.random.default_rng(seed)
        k.rho, k.s = r.bytes(32), r.integers(-4, 5, 2816)
        k.A = expand_a(k.rho)
        k.t = (k.mul(k.s[:1280]) + k.s[1280:]) % Q
        k.t1, k.t0 = power2round(k.t)
        k.pk = pk_encode(k.rho, k.t1)
        k.tr = hashlib.shake_256(k.pk).digest(64)

    def mul(k, v): return intt(mat(k.A, ntt(v.reshape(5, 256)))).reshape(-1)
    def mu(k, M): return hashlib.shake_256(k.tr + b"\0\0" + M).digest(64)


KEY = Key(1)


class World(Net):
    """n holds the coordinates of an item on each side. With ideal set, the adder and its check are one ideal step. seen notes what honest parties took or gave."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.n, n.ideal, n.pair, n.seen = dict(y=1280, w=1536), True, [n.rng.bytes(32) for _ in range(3)], collections.defaultdict(list)
        n.share = [n.rng.integers(0, Q, 2816) for _ in range(2)]
        n.share.append((KEY.s - sum(n.share)) % Q)

    def small(n, size=32): n.n, n.ideal = dict(y=size, w=size), False
    def real(n): return n.n["y"] == 1280

    def keeps(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def F(n, f, K, at, label, t, size):
        if f.prf == "kmac":
            return flow(size, "F", K, at, label, t)
        sub = flow(32, "subkey", K, at if n.keeps("the subkey reads the name") else at[:2])
        block = np.zeros(((size + 15) // 16, 4), "<u4")
        block[:, 0], block[:, 1], block[:, 2] = LABELS.index(label) * n.keeps("label in the block"), t * n.keeps("number in the block"), np.arange(len(block))
        if not n.keeps("fields of the block apart"):
            block[:, 1], block[:, 2] = block[:, 1] + block[:, 2], 0
        return AES.new(sub, AES.MODE_ECB).encrypt(block.tobytes())[:size]

    def draw(n, f, K, at, label, t, m, count):
        """count values below m from the start of a stream: BelowQ for m = q, and Small(4) for m = 16."""
        w = (m - 1).bit_length()
        return pull(n.F(f, K, at, label, t, (w + 7) // 8 * (count + count // 100 + 64)), 0, (w + 7) // 8, w, m, count)[0]

    def els(n, f, field, K, at, label, t, count): return field.read(n.F(f, K, at, label, t, count * field.size))

    def blocks(n, field, x):
        w = field.size if n.keeps("blocks cover each byte") else 32
        size, x = len(x), field.read(x + bytes(-len(x) % w), w)
        return np.concatenate([x, words(size)[None]]) if n.keeps("length in the tag") else x

    def once(n, field, key, x):
        """The one-time MAC under key = (Delta, beta)."""
        x = n.blocks(field, x)
        return field.write(key[1] ^ (horner(x, key[0], *field.tail) if n.keeps("powers from one") else x[0] ^ horner(x[1:], key[0], *field.tail)))

    def link(n, f, K, sid, x):
        """The MAC on a part of the dealer."""
        if f.prf == "kmac":
            return mac(n.F(f, K, sid, "link", 0, 32), "dealer", x)
        return n.once(FIELD[f.signers], n.els(f, FIELD[f.signers], K, sid, "link" if n.keeps("own labels for MAC keys") else "dealer", 0, 2), x)

    def sender(n, e): return e if n.keeps("sender in the labels of pads") else 1

    def seal(n, f, K, sid, T, kind, e, j, x):
        """The MAC on a body, or the closing MAC."""
        if f.prf == "kmac":
            return mac(n.F(f, K, sid, "xk", 0, 32), (kind, e), T + x)
        label = "%s-%d" % (kind, e) if kind == "end" or n.keeps("own labels for MAC keys") else "pad-%d" % n.sender(e)
        return n.once(FIELD[f.signers], n.els(f, FIELD[f.signers], K, name(sid, T) if n.keeps("MAC keys read the run") else sid, label, j, 2), x)

    def online(n, f, K, sid, label, x):
        if f.prf == "kmac" or n.keeps("signing keeps MAC"):
            return mac(n.F(f, K, sid, "mk", 0, 32), label, x)
        return n.once(BIG, n.els(f, BIG, K, sid, "mk", 0, 2), label.encode().ljust(32) + x)

    def seed_size(n, f): return FIELD[f.signers].size if n.keeps("a seed of one element") else 32

    def eta_tag(n, f, K, sid, t, eta):
        field = BIG if n.keeps("tags on eta in the large field") else FIELD[f.signers]
        key = n.els(f, field, K, sid, "eta-key", t, 2)
        return (key[1] ^ horner(field.read(pack(eta, 4), 32), key[0], *field.tail)).tobytes()

    def checker(n, f, K, sid): return n.draw(f, K, sid, "chi", 0, Q, 9 * 2816).reshape(9, 2816), n.draw(f, K, sid, "key-masks", 0, Q, 2304).reshape(256, 9)

    def nonce(n, f, K, at):
        """Algorithm 1 of specs/nunatak.md: all values Y, and then the dithers."""
        k = n.n["y"]
        x = n.F(f, K, at[0], "nonce", at[1], 4 * k + 192)
        Y, end = pull(x, 0, 3, 23, Q, k)
        return 8 * Y + pull(x, end, 1, 3, 8, k)[0]

    def piece(n, f, K, sid, t, at, g=None):
        """One piece of attempt t on the nonce that at names. Piece C takes the rounding g."""
        eta = n.draw(f, K, sid, "eta", t, 16, n.n["w"]) * (g is None)
        if not n.real():
            return dict(W=n.draw(f, K, sid, "attempt", t, 16 * Q, n.n["w"]), eta=eta)
        X, x = n.nonce(f, K, at), n.F(f, K, sid, "attempt", t, 12500)
        m, end = pull(x, 0, 2, 9, 342, 1280)      # Algorithm 2
        m2, end = pull(x, end, 2, 5, 18, 1536)
        m, m2, u2 = m - 171, m2 - 9, pull(x, end, 1, 4, 16, 1536)[0]
        W = (16 * ((KEY.mul((X // 8 - m - (0 if g is None else 2 * G * g + G)) % Q) + m2) % Q) + u2 + (0 if g is None else 8 * G)) % (16 * Q)
        return dict(W=W, eta=eta, xi=X % Q, u=X % 8, m=m, low=W % Q)

    def indices(n, f, K, rq, side, g=None):
        sid, b = name(rq), SIDE[side][0]
        if side == "y":
            return np.concatenate([index(n.nonce(f, K, (sid, t)), b) for t in range(rq["new"])] + [np.zeros(0, np.int64)])
        p = [n.piece(f, K, sid, t, at, g and g[at]) for t, at in enumerate(places(rq))]
        return np.concatenate([(index(x["W"], b) + (x["eta"] << b)) % (1 << 18) for x in p])

    def truth(n, f, rq, old):
        """The true roundings, from the three pair keys. The ideal step and the judges read them."""
        sid, (A, B, C) = name(rq), (n.pair[i] for i in rq["roles"][::-1])
        y = (sum(n.indices(f, K, rq, "y") for K in (A, B, C)) + 1) % (1 << 19)
        g = dict(old) | {(sid, t): v >> 16 for t, v in enumerate(y.reshape(-1, n.n["y"]))}
        w = (n.indices(f, A, rq, "w") + n.indices(f, B, rq, "w") + n.indices(f, C, rq, "w", g) + 1) % (1 << 18)
        return g, list((w >> 14).reshape(-1, n.n["w"])), y


def places(rq):
    sid = name(rq)
    return [(sid, a) if a < rq["new"] else rq["old"][a - rq["new"]] for a in rq["att"]]


def anf(d, test):
    """Row r holds the coefficients over F_2 of a -> test(a + r) on digits of d places."""
    t = np.array([[test(a + r) for a in range(1 << d)] for r in range(1 << d)], np.uint8)
    for i in range(d):
        for s in range(1 << d):
            if s >> i & 1:
                t[:, s] ^= t[:, s ^ 1 << i]
    return t


OVER, EDGE = {d: anf(d, lambda x: x >= 1 << d) for d in (2, 3)}, anf(2, lambda x: x == 3)
mono = lambda S: ("a", S[0]) if len(S) == 1 else ("p",) + tuple(S)
subsets = lambda i, d: [(sum(1 << (j - i) for j in S), S) for k in range(1, d + 1) for S in combinations(range(i, i + d), k)]


class Program:
    """The wires of one side. dealt: (wire, kind, factors). opens: (kind, place, wires with a coefficient, wires with the coefficient 1)."""

    def __init__(p, net, side, digits):
        p.net, (p.b, nu), p.digits, d = net, SIDE[side], digits, digits[0]
        p.nb = p.b + nu
        p.dealt = [(("k", i), "carry", None) for i in range(1, p.nb)] + [(mono(S), "first %d" % d, (mono(S[:-1]), mono(S[-1:]))) for _, S in subsets(0, d) if len(S) > 1]
        p.masks, p.opens, p.steps, i = [], [], {}, d
        carry, last = ([mono(S) for _, S in subsets(0, d)], []), "digit of %d" % d
        for w in digits[1:]:
            m = ("m", i)
            p.masks.append(m)
            p.opens.append(("after " + last, i, carry[0], carry[1] + [m]))
            if w == 1:
                p.dealt.append((("x", i), "binary", (m, ("a", i))))
                carry, last = ([("a", i), m], [("x", i)]), "binary"
            else:
                low = [mono(S) for _, S in subsets(i, 2)]
                p.dealt += [(low[2], "aa", (low[0], low[1]))] + [(("x",) + x[1:], k, (m, x)) for x, k in zip(low, ("ma", "mb", "mab"))]
                carry, last = (low + [m] + [("x",) + x[1:] for x in low], []), "radix"
            p.steps[i], i = w, i + w
        p.top = i
        p.opens += [("top after " + last, j, carry[0] + carry[1], [("a", j)]) for j in range(i, p.nb)]

    def checked(p, kind): return kind in ("carry", "first 3", "binary", "after binary", "after digit of 3", "top after binary") or p.net.keeps("relation " + kind)

    def halves(p, f, K, sid, side, items, first):
        """What a seed gives: for the first signer halves of all dealt values and of masks, and for the second halves of masks."""
        wires, n = ([w for w, _, _ in p.dealt] if first else []) + p.masks, p.net.n[side]
        x = np.concatenate([planes(p.net.F(f, K, sid, "adder-" + side, t, len(wires) * n // 8), n) for t in range(items)], axis=1)
        h = dict(zip(wires, x))
        for i, w in p.steps.items():
            if w == 2 and first and not p.net.keeps("a plane for each dealt value"):
                h["x", i + 1] = h["x", i]
            if w == 2 and p.steps.get(i - 2) == 2 and not p.net.keeps("a mask for each step"):
                h["m", i] = h["m", i - 2]
        return h

    def add(p, h, I):
        for i, x in enumerate(bits(I, p.nb)):
            h["a", i], h["own", i] = x ^ h.setdefault(("k", 0), 0 * x) ^ (h["k", i] if i else 0), x
        return h

    def of_dealer(p, h, first):
        """The table of a verifier of the dealer's proof: rows of (factors, linear part)."""
        out = []
        for w, kind, yz in p.dealt:
            if not p.checked(kind):
                continue
            if yz is None:
                A, k = h["own", w[1] - 1], h["k", w[1] - 1]
                out.append(([A, k] if first else [A ^ k, A], h[w] ^ A & k))
            else:
                y, z = h[yz[0]], h[yz[1]]
                out.append(([y, z] if first else [z, y], h[w] ^ y & z))
        return out

    def of_prover(p, h): return [([h[w] for w in terms], np.bitwise_xor.reduce([h[w] for w in ones])) for kind, _, terms, ones in p.opens if p.checked(kind)]


def table(sides):
    """Lanes from rows: coordinate i lies in lane i mod 16."""
    us, ls, rels, at = [], [], [], 0
    for rows in sides:
        k = len(rows[0][1]) // 16
        cut = lambda x: np.array(x, np.uint8).reshape(len(x), k, 16).transpose(2, 1, 0).reshape(16, -1)
        us.append(cut([x for r in rows for x in r[0]])), ls.append(cut([r[1] for r in rows]))
        rels.append((at + len(rows) * np.arange(k)[:, None] + np.repeat(np.arange(len(rows)), [len(r[0]) for r in rows])[None]).reshape(-1))
        at += k * len(rows)
    return np.ascontiguousarray(np.concatenate(us, 1)), np.ascontiguousarray(np.concatenate(ls, 1)), np.concatenate(rels)


class Side:
    """A signer's part of the adder on one side. rows[j] holds the coefficients and the public term of opening j."""

    def __init__(s, p, h, r, e):
        s.p, s.h, s.r, s.e, s.rows, s.mine, s.theirs, s.out = p, h, bits(r, p.nb), e, [], [], [], []
        d = p.digits[0]
        co = OVER[d][number(s.r[:d])]
        s.carry, s.pi, s.alpha = ([co[:, k] for k, _ in subsets(0, d)], co[:, 0]), 1 + 0 * s.r[0], 0 * s.r[0]
        s.next()

    def done(s): return len(s.out) == len(s.p.opens)

    def next(s):
        kind, i, terms, _ = s.p.opens[len(s.rows)]
        co, const = s.carry
        if kind.startswith("top"):
            co, const = [s.pi & x for x in co + [s.pi] * (len(terms) - len(co))], s.r[i] ^ s.alpha ^ s.pi & const
        s.rows.append((co, const))

    def half(s):
        j = len(s.mine)
        (_, _, terms, ones), (co, const) = s.p.opens[j], s.rows[j]
        return np.bitwise_xor.reduce([c & s.h[w] for c, w in zip(co, terms)] + [s.h[w] for w in ones] + [const * (s.e == 1)])

    def open(s):
        j = len(s.out)
        e, (kind, i, _, _), r = s.mine[j] ^ s.theirs[j], s.p.opens[j], s.r
        s.out.append(e)
        if kind.startswith("top"):
            o = e ^ r[i]
            s.pi, s.alpha = (1 ^ o) & s.pi, o & r[i] ^ (1 ^ o) & s.alpha
        elif s.p.steps[i] == 1:
            s.carry = [r[i] ^ e, r[i]], r[i] & e
        else:
            g, p = OVER[2][number(r[i:i + 2])], EDGE[number(r[i:i + 2])]
            s.carry = [g[:, k] ^ p[:, k] & e for k in (1, 2, 3)] + [p[:, k] for k in range(4)], g[:, 0] ^ p[:, 0] & e
        s.done() or s.next()

    def value(s): return number(s.out[s.p.b - s.p.nb:])
    def kept(s): return [j for j, o in enumerate(s.p.opens) if s.p.checked(o[0])]
    def factors(s): return [(s.rows[j][0], s.rows[j][1]) for j in s.kept()]
    def of_peer(s): return [(s.rows[j][0], s.theirs[j] ^ s.rows[j][1] * (s.e == 2)) for j in s.kept()]
