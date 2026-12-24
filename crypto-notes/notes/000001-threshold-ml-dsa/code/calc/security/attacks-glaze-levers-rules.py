"""Glaze on samples with levers, at full size: five rules are dropped, one at a time (proofs/glaze-lasting-levers.md, rules that must not be dropped).

Run: python3 attacks-glaze-levers-rules.py      (needs the packages of ../requirements.txt; about three minutes on two cores)
Model: sessions of variants/_lasting_levers_full.py for 17 signers among 25, with three blocks of 20 coins, in class A (plays 1 to 3) and class A' (plays 4 and 5). The store is dealt, and
commitments and proofs of scores are ideal. Digests, matrices and weights follow from relayed messages, and the play reads some of them at the last signer.
1. No pad on products. Parties 0 and 7 are honest, and 16 cheat, one of them outside the set. The weighted share of party 0 then holds 4/7 of the key, so its five bits give each
   square and cross of total phases modulo 7. The play does not go on to the roots of these squares.
2. No z in the digest that gives chi. The coordinator alone shifts one entry of the sum of samples by Q / 7, and adds to z a short vector that cancels the shift in all three lanes.
3. V_1 of each block holds the digest of the first blocks. Block 3 is scored before its program runs, so the weights of all five lanes are known. For each coin the coordinator alone
   moves six squares, or six later openings, by a vector that all lanes miss. The coin is then false, and falls into the window with the chance 1/8, whatever the scores are.
4. No samples of y in the digest that gives G. The coordinator shifts as in 2. One cheater reads G before the reply to Upload and commits again, to masks that cover the shift.
5. No test on quotients, of which the move needs only the range. The coordinator alone adds a long vector of the kernel of G to the quotients of party 0.
In plays 2, 4 and 5 three signers make the digit tests, and product shares leave on a long phase. In 2 and 4 the bits of one square then give the honest phase modulo 7 at most places.
The way on to the engine key is not played here. Controls: the same moves under the rules.
"""
import contextlib
import importlib
import io
import sys
from math import log2
from multiprocessing import Pool
from pathlib import Path

from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
full, near_vector = importlib.import_module("_lasting_levers_full"), importlib.import_module("lasting_levers_toy").near_vector
globals().update({k: v for k, v in vars(full).items() if not k.startswith("_")})

K, OPENINGS, SQUARES, S = 20, [21, 22, 23, 24, 25, MQ], [0, 2, 4, 6, 7, 9], [0, *range(2, 18)]


class Loose(Lever):
    """A signer with a switch for each rule on how a value is formed. The test on quotients is that of the model."""
    zsum = None

    def zs(s, n, *label): return Lever.zs(s, n, *label) * (label[0] != "product" or s.keeps("pad on products"))

    def view(s, *x):
        if x[0] is not s.zsum or s.keeps("z in the digest"):
            Lever.view(s, *(x if len(x) < 4 or s.keeps("masks in the digest") else x[:3]))

    def ahead(s):
        out = Lever.ahead(s)
        if not s.keeps("own digest"):
            s.ready = {b: s.ready[0] for b in s.ready}
        return out


def solve(rows, m):
    """Elimination modulo m on the first columns."""
    for i in range(len(rows)):
        rows[i] = [x * pow(rows[i][i], -1, m) % m for x in rows[i]]
        rows = [x if j == i else [(u - x[i] * v) % m for u, v in zip(x, rows[i])] for j, x in enumerate(rows)]
    return rows


@njit
def reduced(b):
    """The reduction of Lenstra, Lenstra and Lovasz on rows of integers that doubles hold exactly."""
    n, k = b.shape[0], 1
    mu, r, c = np.zeros((n, n)), np.zeros(n), np.zeros(n)
    c[0] = b[0] @ b[0]
    while k < n:
        moved = True
        while moved:
            moved = False
            for j in range(k):
                r[j] = b[k] @ b[j] - mu[j, :j] @ r[:j]
                mu[k, j] = r[j] / c[j]
            for j in range(k - 1, -1, -1):
                if abs(mu[k, j]) > 0.51:
                    x, moved = np.rint(mu[k, j]), True
                    b[k] -= x * b[j]
                    mu[k, :j] -= x * mu[j, :j]
        c[k] = b[k] @ b[k] - mu[k, :k] @ (mu[k, :k] * c[:k])
        if c[k] + mu[k, k - 1] ** 2 * c[k - 1] < 0.99 * c[k - 1]:
            b[k], b[k - 1] = b[k - 1].copy(), b[k].copy()
            k = max(k - 1, 1)
            c[0] = b[0] @ b[0]
        else:
            k += 1
    return b


def modulo_seven(x):
    """The count of coefficients of all products that the cheaters read, from the bits of party 0 less known terms, with or without their pads toward it."""
    y, f, ring, bad = x.uploaded.branch({}, S[:3]), x.f, x.f.ring, [j for j in range(18) if j not in (0, 7)]
    bits, c, cb = y.tested()[0][0], y.p[S[-1]], bt(T) - 43
    w = [a * pow(b, -1, f.Q) * f.weight(S, 0) % f.Q for a, b in lag([0] + [j + 1 for j in bad], 1)]
    own = ring.to(sum(u * ring.back(x.disk.share(j)[0], f.Q) for u, j in zip(w[1:], bad)) % f.Q)
    (a, b), ct = map(list, zip(*c.prods)), ring.to(f.cut(c.sum))
    ax = ring.to(ring.back(ring.add(ring.mul(c.a, own[:, None, :f.rank]), 2), f.Q))
    times = lambda u, v: ring.back(ring.mul(u[:, a], v[:, b]), f.Q)
    known = ring.back(ring.add(ring.mul(f.once(c.quads, "aa", c.sid), own[:, None, f.rank:]), 2), f.Q) - times(ct, ax) - times(ax, ct) + (1 - w[0]) * times(ct, ct)
    pads = np.array([join(sum(stream(f.w, 256, x.disk.pair(0, j), ("product", e, c.dg)) for j in bad if j in S)) for e in range(len(a))])
    t = ring.to(f.cut(sum(p.ph for p in y.p.values())), 80)
    true = ring.exact(ring.mul(t[:, a], t[:, b]))
    near = lambda k: (14 * (((2 * bits + 1) * f.Q >> cb + 1) - k % f.Q) + f.Q) // (2 * f.Q)
    return max(int(((4 * true + f.Q * near(k)) % 7 == 0).sum()) for k in (known, known + pads)), true.size


def fitted_z(x, size=8):
    y, f = x.uploaded.branch({}, S[:3]), x.f

    def fit(z):
        seen = y.p[S[-1]]
        chi = f.res(3 * f.m, "chi", seen.dg).reshape(3, -1)
        rows = solve([[int(c) for c in r[:size]] + [int(r.dot(obj(seen.gm[:, 5]))) * x.by % f.Q] for r in chi], f.Q)
        basis = [[f.Q * (i == j) for j in range(size)] for i in range(3)] + [[-rows[j][i] % f.Q for j in range(3)] + [int(i == j) for j in range(3, size)] for i in range(3, size)]
        y.move = near_vector(basis, [r[-1] for r in rows] + [0] * (size - 3))
        return z + obj(y.move + [0] * (f.m - size))
    y.lies.update(ct=bump(5, x.by >> f.t), z=fit)
    return y.tested() and y


def fitted_block(x, squares):
    """The squares are those of sources that come first in their unit, whose weights read V_1 alone. A factor keeps all six moved squares in the residues, as C7 asks."""
    y = x.two.branch({})
    y.scored(2, b"an approved message")
    seen, move, places = y.p[S[-1]], {}, SQUARES if squares else OPENINGS
    for k in range(2 * K, 3 * K):
        v1, forms = H(seen.content[2][0], seen.ready[0], k, 0, y.o[k]), coin(k, [1] * SQ, dict.fromkeys(range(MQ + 1), 1))
        factors = lambda psi: [sum(psi[j] * forms[j].get(("sq", ("m", k, i)), 0) for j in range(MQ + 1)) % P for i in range(MQ)]
        weights = [lane(words(v1, "psi %d" % l, MQ + 1), words(v1, "omega %d" % l, SQ, True), factors, SQ, MQ)[squares] for l in range(LANES)]
        move[k] = dict(zip(places, [r[-1] for r in solve([[u[j] for j in places[:5]] + [-u[places[5]] % P] for u in weights], P)] + [1]))

    def square(v):
        v = v.reshape(K, SQ).copy()
        for row, e in zip(v, move.values()):
            new = next(n for c in range(1, P) for n in [[(row[j] + c * e[j]) % P for j in places]] if all(a and residue(a) for a in n))
            row[places] = new
        return v.reshape(-1)
    y.lies.update({"squares": square} if squares else {"sums": lambda v: obj((t + move.get(n[0], {}).get(n[1], 0)) % P for n, t in zip(seen.wait, v))})
    y.k = y.finish(y.opens(2)) and y.passing(2)[:1]
    y.z = y.k and y.call(y.k[0], 0)
    return y.z and y


def long(f, phase):
    """log2 of the least length of d' times the phase, modulo Q, for d' up to d_max."""
    return min(log2(sum(((d * phase + f.Q // 2) % f.Q - f.Q // 2) ** 2)) / 2 for d in range(1, f.r["dmax"] + 1))


def sevenths(y, by):
    """The places at which the summed bits of the first square, less the square of the shift, give the honest phase of sample 0 modulo 7."""
    f, cb, t = y.f, bt(T) - 43, sum(p.ph[:256] for p in y.p.values())
    v = (((2 * sum(m[0][0] for m in y.made.values()) + T) * f.Q >> cb + 1) - by * by * obj(np.arange(256) == 10)) % f.Q
    return int((((14 * v + f.Q) // (2 * f.Q) - 2 * np.append(-t[-5:], t[:-5])) % 7 == 0).sum())


def hashed_matrix(y, ct, *fields):
    """G from the messages of Upload, on this sum of samples."""
    f, edge = y.f, 256 * y.lead.last
    seen = (np.append(ct[:edge] % (1 << f.w - f.t), ct[edge:]), *({j: m[name] for j, m in y.up.items()} for name in ("cm", "more", *fields)))
    return matrix(H("G", flow(64, "view", y.lead.sid, seen)), f.m, len(ct))[0]


def fitted_masks(x):
    y, f = x.uploaded.branch({"ct": bump(5, x.by >> x.f.t)}, S[:3]), x.f
    c = y.p[S[-1]]
    masks = (c.y - obj(hashed_matrix(y, y.lie("ct", sum(m["ct"] for m in y.up.values())))[:, 5]) * x.by) % f.Q
    c.ys, old, c.held, hand = c.sample(f.Q, masks, "y"), c.held, {}, {}
    for h in c.o:
        w = old[h][0][f.m:]
        v = c.sample(f.Q, w, "handed", c.slice(c.i, h, len(w)))
        ctr, m = c.tagged(h, [c.ys, v])
        c.held[h], hand[h] = (np.append(masks, w), m), (v["top"], ctr, c.tag(c.i, h, 1, c.sid, c.ys["top"], v["top"], ctr))
    y.up = y.up | {c.i: y.up[c.i] | dict(hand=hand, tops=c.ys["top"])}
    return y.tested() and y


def long_quotient(x, size=120, kernel=True):
    y = x.uploaded.branch({}, S[:3])
    g = hashed_matrix(y, sum(m["ct"] for m in y.up.values()), "tops")[:, :size]
    short = reduced(np.concatenate([np.eye(size), 2.0**20 * g.T], 1))[0]
    assert not short[size:].any()
    y.move = obj(list(short[:size]) + [0] * (256 - size)) * (2**64 // int(abs(short).max())) if kernel else obj([2**64] + [0] * 255)
    y.lies["qu"] = lambda qu: np.array([qu[0] + y.move, *qu[1:]], object)
    return y.tested() and y


def case(number):
    net, cls, ok = Net(5), lev.CLASSES[number], []
    net.nodes, net.theta, net.room = {}, {}, {}
    disk, keys = Disk(form(cls), net, T, N), Group(net.rng)
    net.samples, w = Samples(disk), (net, disk, keys)
    x = Levers(w, S, (number, K, 3, 1))
    x.upload()
    x.uploaded, x.by, bound = x.branch({}), x.f.Q // 7 >> x.f.t << x.f.t, log2(cls["X0"])
    say = lambda good, text: (print("ok  " if good else "FAIL", text), ok.append(bool(good)))

    def without(rule, play):
        net.drop = {rule}
        y = play(x)
        net.drop = set()
        return y

    def shifted(text, rule, play):
        y = without(rule, play)
        size, read = y and long(x.f, y.lead.sum - sum(p.ax for p in y.p.values())), y and sevenths(y, x.by)
        say(y and size > bound and read > 128, "%s: product shares leave on a total phase of length 2^%.1f, where X_0 is 2^%.1f, and one square gives the honest phase modulo 7 at %d of 256 places" % (text, size, bound, read))
        ok.append(control(w, "the same move under the rule", lambda: play(x), ["K4"]))
    if cls["hashed"]:
        shifted("4, no samples of y in the digest", "masks in the digest", fitted_masks)
        y = without("quotient", long_quotient)
        say(y and long(x.f, y.p[0].ph) > bound, "5, no test on quotients: product shares leave on a phase of party 0 of length 2^%.1f, where X_0 is 2^%.1f" % (long(x.f, y.p[0].ph), bound))
        ok.append(control(w, "the same move under the rule", lambda: long_quotient(x), ["quotient"]))
        ok.append(control(w, "no test on quotients, a long entry outside the kernel", lambda: without("quotient", lambda x: long_quotient(x, kernel=False)), ["bits"]))
        return all(ok)
    read, count = without("pad on products", modulo_seven)
    say(read > 0.999 * count, "1, no pad on products: the bits of party 0 give %d of %d coefficients of squares and crosses modulo 7" % (read, count))
    read, count = modulo_seven(x)
    say(read < count / 6, "control, the same move under the rule: %d of %d, as by a guess" % (read, count))
    shifted("2, no z in the digest", "z in the digest", fitted_z)
    say(x.tested(b"a first message") and x.carried() and sevenths(x, 0) < 60, "control, an honest session: the same reading fits at %d of 256 places" % sevenths(x, 0))
    x.two = x.branch({})
    for squares, name in ((1, "squares"), (0, "openings")):
        y = without("own digest", lambda x: fitted_block(x, squares))
        false, k = sum(a != b for a, b in map(y.coin, range(2 * K, 3 * K))), y.k[0]
        true = (y.coin(k)[0] + sum(net.theta[y.lead.sid, i, k] for i in S)) % P
        sig = y.sign(k, list(y.z.values()))
        say(false == K and not inside(true) and sig and whole._mldsa.stock_verify(ps, keys.pk, b"", y.msg, sig),
            "3, the digest of the first blocks in V_1, moved %s: %d of %d coins are false, with %d in the window; a stock verifier takes a signature where true coin and scores sum to %.2f nat, and the window starts at %.2f"
            % (name, false, K, len(y.passing(2)), ((true + P // 2) % P - P // 2) / NAT, LEVEL / NAT))
        ok.append(control(w, "the same move under the rule", lambda: fitted_block(x, squares), ["K9 class"]))
    return all(ok)


def told(number):
    full.Lever = Loose
    with contextlib.redirect_stdout(io.StringIO()) as out:
        ok = case(number)
    return ok, out.getvalue()


if __name__ == "__main__":
    with Pool(2) as pool:
        got = pool.map(told, [0, 3])
    print("".join(text for _, text in got) + ("all checks pass" if all(ok for ok, _ in got) else "FAILED"))
    sys.exit(0 if all(ok for ok, _ in got) else 1)
