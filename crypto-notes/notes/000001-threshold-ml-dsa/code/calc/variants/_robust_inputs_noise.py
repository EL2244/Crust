"""Two plays at full size for tables_robust_inputs.py, whose gain reads the noise of Commit.

Six of seven holders prepare, so a batch has one slot. Holders 4 and 5 are corrupt, with the coordinator, which audits attempt 0 of each batch and lists attempt 1, until a
response opens. The adversary reads the messages and the state of these two holders. Of the ideal outputs of a batch the plays read only its name, panels and variance.
A move works if it gives all of s_1. Rounded floats stand for exact Gaussians.
"""
from numba import njit

from _robust_inputs_blame import *
from _robust_inputs_full import Full, I, M17, T, q

BAD, SIGNERS = (4, 5), [1, 3, 4, 5, 6]


def released(net):
    """Batches and lists up to a pass. Gives the batch, the challenge and the points of the response."""
    A = Full(net, 7, 2)
    g = Lead(net, A, dict(N=7, f=A.f, T=A.T, kinds=KINDS, dealer=None), BAD, corrupt=True)
    g.late = {2}
    while True:
        a = g.item("attempt")
        v = g.view(a, g.item("kit"), SIGNERS, b"m")
        v.update(g.coin(v, A.add("K", g.listing(v).values())))
        if v["pick"]:
            two = each(g, "number", SIGNERS, d1=v["d1"], star=v["star"])
            keys = g.keys(two, SIGNERS)
            v["P"] = A.poly("N", SIGNERS, g.unlock(v, "wrap", g.code.d2(v), two, keys))
            three, d = g.ask("release", SIGNERS, lambda j: dict(d1=v["d1"], key=keys[j], P=v["P"])), g.code.d3(v)
            keys = g.keys(three, SIGNERS)
            if all(g.code.tag(d, j, keys[j]) == three[j]["tag"] for j in SIGNERS):
                return g, a, A.c(v["pick"][0]), g.unlock(v, "lock", d, three, keys)


def points(g, c, x, theirs=True):
    """The points of all holders on the wires of x_1 in attempt 1, from the values x and the points of the cheaters."""
    A = g.A
    slot = A.g.fill(x % 2 ** 17, A.g.L) @ A.R.IN
    bad = [g.P[j].batches[c["rid"]]["own points"][1]["x"][0] if theirs else 0 * slot for j in BAD]
    return T.apply(T.weights(np.r_[A.g.sl[:1], A.g.pt[A.low(BAD)]], A.g.pt, A.R.taps), np.array([slot] + bad), A.R.taps) & M17


def key(g, c, nu):
    """c s_1 modulo 20 gives s_1, since c is a unit modulo 4 and modulo 5."""
    def mul(a, b):
        x = np.r_[np.convolve(a, b), 0]
        return (x[:256] - x[256:]) % 20
    inv, power = np.eye(256, dtype=I)[0], 512 * (5 ** 128 - 1) - 1
    for bit in bin(power)[2:]:
        inv = mul(mul(inv, inv), c) if bit == "1" else mul(inv, inv)
    return all((T.centre(mul(inv, x), 20) == s).all() for x, s in zip(nu.reshape(5, 256), g.A.g.K.s[:1280].reshape(5, 256)))


def noise_key(net):
    """The audit shows the noise keys. Response less noise is a multiple of the step of the nonce plus c s_1."""
    g, a, (c, _), Z = released(net)
    A, b = g.A, a["c"]
    box, step_ = A.box(b), q * T.CON.k1 / 2 ** 17
    panel, zero = box.items[1].R[0], np.zeros((512, A.R.w), T.U)
    seed = lambda j: g.code.seed(b, 1, j + 1, b["passed"][j + 1]["keys"][0]["eta"])
    y = lambda px: sum(A.g.commit(box, box.items[1], j, b["gn"], seed(j), dict.fromkeys(range(7), b""), (px[j], zero), np.zeros(640, I))[1][:1280] for j in panel)
    z = A.g.slots({j - 1: x[0] for j, x in Z.items()}, A.low(sorted(Z))) + a["e"]
    x = np.rint(T.centre(z - y(points(g, b, np.zeros(1280, I), False)), q) / step_).astype(I)
    return key(g, c, T.centre(z - y(points(g, b, x)), q))


@njit(cache=False)
def best(r, table, cost, var, most):
    """The row of the table, sorted by its first column, that lies nearest to r, if its cost is under most."""
    n, at, reach = len(table), -1, int((min(most, 25) * var) ** .5)
    t = np.searchsorted(table[:, 0], (r[0] - reach) % q)
    for _ in range(n):
        t = t % n
        if (table[t, 0] - r[0] + reach) % q > 2 * reach:
            break
        d = cost[t]
        for i in range(len(r)):
            e = (r[i] - table[t, i] + q // 2) % q - q // 2
            d += e * e / var
            if d >= most:
                break
        if d < most:
            at, most = t, d
        t += 1
    return at, most


@njit(cache=False)
def nonce_from(s, off, unit, k1, small, table, cost, var):
    """For each wire the three values of x_1 that fit best, on the two places of the bundle that lies in this wire. It gives up at a wire with no fit."""
    out, r = np.zeros((427, 3), np.int64), np.zeros(2 * len(s), np.int64)
    for i in range(427):
        most = 70.0
        for x in small:
            prior = (x * x).sum() * 3 / 8
            if prior >= most:
                break
            for h in range(len(s)):
                for lane in range(i % 2, i % 2 + 2):
                    share = (off[h, 3 * i + lane] + (unit[h, :, lane] * x).sum()) * k1 % 2 ** 17
                    r[2 * h + lane - i % 2] = (s[h, 3 * i + lane] - (q * share >> 17)) % q
            at, d = best(r, table, cost, var, most - prior)
            if at >= 0:
                most, out[i] = d + prior, x
        if most == 70.0:
            break
    return out.ravel()[:1280]


def term_label(net):
    """The audit shows the subkeys under term, so the single terms of Commit lose their pads. A term plus the point of the response is noise, a centre that three small values
    of x_1 fix, and a form in two small values of c s_1. The weights of the panel 1, 3, 5, 6, 7 are fractions, so four honest terms for each place fix these values modulo 20."""
    g, a, c, Z = released(net)
    A, b = g.A, a["c"]
    box = A.box(b)
    panel = box.items[1].R[0]
    good, theirs = [j for j in panel if j + 1 not in BAD], np.array([A.response(dict(mu=[0]), g.P[j].keys[g.kid]["turns"], c)[0] for j in BAD])
    span = np.arange(-90, 91)
    pairs, s, table = np.array(np.meshgrid(span, span)).reshape(2, -1), [], []
    for j in good:
        w, lam = A.g.over(panel, False)[:2, panel.index(j)], T.qweights(A.g.qs[:2] + list(BAD), [j + 1])[0]
        pad = A.g.qp_(j, {l - 1: k for l, k in b["passed"][j + 1]["keys"][0]["term"].items()}, panel, ("commit", b["gn"], 0), 1280)
        rest = (A.at("Z", Z, j + 1)[0] - lam[2:] @ theirs) % q
        s.append((b["ready"][j + 1][1][1][0] - pad + (rest[:, None] * w % q).ravel()) % q)
        table += [(lam[:2] @ pairs % q) * x % q for x in w]
    order = np.argsort(table[0])
    s, pairs, table = np.array(s), pairs[:, order], np.ascontiguousarray(np.array(table).T[order])
    cost, var = (pairs ** 2).sum(0) / (49 * 20 / 3), box.V[0]
    shares = lambda px, n: np.array([A.g.shares(j, panel, px[j], 1, n) for j in good])
    unit = np.array([shares(points(g, b, e, False), 3) for e in np.eye(3, dtype=I)]).transpose(1, 0, 2)
    small = np.array(np.meshgrid(*[np.arange(-8, 9)] * 3)).reshape(3, -1).T
    x = nonce_from(s, shares(points(g, b, np.zeros(1280, I)), 1281), unit, T.CON.k1, small[np.argsort((small ** 2).sum(1), kind="stable")], table, cost, var)
    r = (s - (q * (shares(points(g, b, x), 1280) * T.CON.k1 % 2 ** 17) >> 17)) % q
    return key(g, c[0], np.array([pairs[:, best(np.ascontiguousarray(r[:, 2 * i:2 * i + 2]).ravel(), table, cost, var, 70.0)[0]] for i in range(640)]).ravel())
