"""The secret first coin of proofs/pingo-helpers-ahead.md, section 5, at true sizes: signers 1, 2, 3 and helpers 4, 5, two corrupt.

Run: python3 helpers_ahead_coin.py   (about ten seconds)

All 37 equations, rows of 16, 99 deposited places for each prover, hand pads, screen and factors. Key, latents, masks and relation are those of
_shared_first_toy.py, whose first part is read from that file. The powers of the coin are dealt ideally, and the check in the second field is left out.
"""
import random
from pathlib import Path

exec((Path(__file__).absolute().parent / "_shared_first_toy.py").read_text().split("secret, part = keygen()")[0].split('"""', 2)[2])
R = random.Random(7)
A, HELP, S = ACTIVE, (4, 5), tuple(G.S)
inv = lambda x: pow(int(x) % P, -1, P)
def lagr(pts, j, x):
    v = 1
    for u in pts:
        if u != j: v = v * (x - u) * inv(j - u) % P
    return v
def mono(pts, j):
    c = [1]
    for u in pts:
        if u != j:
            s = inv(j - u); c = [((c[e-1] if e else 0) - u * (c[e] if e < len(c) else 0)) * s % P for e in range(len(c) + 1)]
    return c
M1 = [mono(range(16), t) for t in range(16)]
M2 = [mono(range(31), t) for t in range(31)]
PTS = [t for t in range(31) if t != 15]
M3 = {t: [(a - (b if t < 15 else 0)) % P for a, b in zip(M2[t], M2[15])] for t in PTS}
ev = lambda c, x: sum(a * pow(x, e, P) for e, a in enumerate(c)) % P
LP = {i: lagr(A, i, 0) for i in A}
shared = lambda j, *label, known_to=None: int(G.value(j, lambda s: field(s, *label), known_to)[0] % P)
pair = lambda j, i, n, *label: np.array(field(G.pair[min(i, j), max(i, j)], *label, n=n), dtype=object)
zero = lambda i, *label: sum((1 if i < l else -1) * pair(i, l, 1, "zero", *label)[0] for l in A if l != i)
fmask = lambda j, p, ser: G.value(j, lambda s: field(s, "fold43", ser, p, n=43), p) % P
def deal(v):
    c = [v] + [R.randrange(P) for _ in range(2)]
    return {j: sum(x * pow(j, e, P) for e, x in enumerate(c)) % P for j in (0,) + S}
def powers(pool, ser, err=None):
    lam, z = {j: shared(j, "blind", pool) for j in (0,) + S}, shared(0, "coin", pool, ser)
    mu, v = [lam], lam[0]
    for u in range(1, 31):
        v = (v * z + (err or {}).get(u, 0)) % P
        mu.append(deal(v))
    return mu

def layout(x, kappa, s0, pub, b, fill=None):
    """X, Y (592 places, row-major, 37 rows of 16) and Z, with (R7) as <O^T k, a> and n reading chi."""
    g = lambda name: x[PLACE[name]]
    b = dict(zip("norm rank radius pad1 pad2 product up down".split(), b)) | dict(shell=b[8:24], bit=b[24:37])
    a, rad, f_ = g("direction"), g("radius")[0], g("product")[0]
    k = np.concatenate([ring(kappa, pub["c"]), g("pad")])
    e = np.concatenate([[1 - g("shell").sum()], g("shell")])
    b0 = s0 - 2 * g("parity"); chi = np.array(pub["chi"], dtype=object); beta = b0 + chi - 2 * chi * b0
    r = g("rank")[0] + pub["shift"] - M * g("wrap")[0]
    n = pub["o"] + sum(beta[l] * 2**l for l in range(13)) - 2**13 * g("carry")[0]
    squares = np.concatenate([g(s) for s in ("norm_squares", "rank_squares", "radius_squares", "pad_squares", "score_squares")])
    sign = np.repeat([b["norm"], -b["rank"], -b["radius"], b["pad1"], -b["pad2"], -b["up"], -b["down"]], 3)
    z15 = np.zeros(15, dtype=object) if fill is None else np.array(fill, dtype=object)
    X = np.concatenate([a, z15, k, squares, e, b0, [r, rad], np.zeros(11, dtype=object)])
    Y = np.concatenate([4 * b["norm"] * a + b["product"] * (pub["OT"] @ k), 4 * b["norm"] * z15, 4 * (b["pad1"] + b["pad2"]) * k, sign * squares,
                        np.array(b["shell"], dtype=object) * e, np.array(b["bit"], dtype=object) * b0,
                        [4 * b["rank"] * (e @ BOUND - r), 4 * b["radius"] * (e @ HIGH - rad) + 4 * (b["down"] - b["up"]) * f_], np.zeros(11, dtype=object)])
    known, B2 = SCALE * n + pub["half"], pub["B"]**2
    Z = (b["norm"] * (4 * (NORM + 8)**2 + 1) - b["rank"] - b["radius"] + b["pad1"] * (4 * B2 + 1) + b["pad2"] * (4 * B2 - 8 * k[-1] - 1)
         + b["product"] * f_ + b["up"] * (4 * known - 4 * pub["tol"] - 1) - b["down"] * (4 * known + 4 * pub["tol"] + 1)
         + np.array(b["shell"], dtype=object) @ e + np.array(b["bit"], dtype=object) @ b0)
    assert len(X) == len(Y) == 592
    return (X % P).reshape(37, 16), (Y % P).reshape(37, 16), Z % P, b["norm"]
at = lambda V, t: (V @ np.array([ev(M1[l], t) for l in range(16)], dtype=object)) % P

def six(X, Y, Z, h, m, sent=None):
    X = np.concatenate([X, [m[12]], np.zeros(26, dtype=object)]); Y = np.concatenate([Y, np.zeros(27, dtype=object)])
    out, half = [], inv(2)
    for l in range(6):
        n = len(X) // 2; dX, dY = X[n:] - X[:n], Y[n:] - Y[:n]
        if sent is None: out += [(X[:n] @ Y[:n] - m[2*l]) % P, ((X[n:] + dX) @ (Y[n:] + dY) - m[2*l+1]) % P]
        pr = (sent or out)[2*l:2*l+2]; g0, g2 = pr[0] + m[2*l], pr[1] + m[2*l+1]
        h = H("level", h, pr); t = field(h)[0]
        X, Y = (X[:n] + t * dX) % P, (Y[:n] + t * dY) % P
        Z = (g0 * (t-1) * (t-2) * half - (Z - g0) * t * (t-2) + g2 * t * (t-1) * half) % P
    return X[0], Y[0], Z, h, out

def products(j, p, pool, ser, mu):
    """Holder j's points of blind times masks at the 99 places of prover p, then 128 for kappa and 1 for the constant."""
    r, s0, m = G.mask(j, p, ser), G.parity(j, p, ser), fmask(j, p, ser)
    w1 = [sum(M1[t][u] * mu[u][j] for u in range(16)) % P for t in range(16)]
    ra = list(r[:257]) + [0] * 15
    rows = [sum(w1[t] * ra[16*i + t] for t in range(16)) % P for i in range(17)]
    gs = sum(sum(M3[t][u] * mu[u][j] for u in range(31)) * m[n] for n, t in enumerate(PTS)) % P
    rest = [mu[0][j] * x % P for x in list(r[257:]) + list(s0) + list(m[30:])]
    series = rows + [gs] + rest
    assert len(series) == 99
    return np.array(series + [mu[0][j] * x % P for x in G.kappa_mask(j, p, pool)] + [mu[0][j]], dtype=object)

def delta_from(vec, p, first, second, pub, zp, vw1):
    """The check value of prover p at z', affine in the 99 + 128 mask values vec."""
    rows, gs, other, s0, late, km = vec[:17], vec[17], vec[18:73], vec[73:86], vec[86:99], vec[99:227]
    x = np.concatenate([first["v"][:257], first["v"][257:] + np.array(CENTRE[257:], dtype=object) - other])
    X, Y, Z, bn = layout(x, masked[p] - km, s0, pub, field(first["h0"], n=37), first.get("fill"))
    Xz, Yz = at(X, zp), at(Y, zp)
    Xz[:17] = (Xz[:17] - rows) % P; Yz[:17] = (Yz[:17] - 4 * bn * rows) % P
    Gz = (sum(ev(M3[t], zp) * first["g"][n] for n, t in enumerate(PTS)) + gs + ev(M2[15], zp) * Z) % P
    Xf, Yf, Zf, h, _ = six(Xz, Yz, Gz, H("start", vw1, zp, p), late, second["sent"])
    return (field(h, second["x"])[0] * (Xf - second["x"]) + second["x"] * Yf - Zf) % P

def first_part(p, ser, x, pub, know=None, fill=None):
    v = x - CENTRE + G.mask(0, p, ser)
    assert all(abs(a) < b for a, b in zip(v, G.range))
    h0 = H("h0", ser, p, pub["view"], pub["o"], pub["chi"], list(v), fill)
    X, Y, Z, _ = layout(x, part[p]["kappa"], G.parity(0, p, ser), pub, field(h0, n=37), fill)
    Gv = {t: int(at(X, t) @ at(Y, t) % P) for t in range(31)}
    true = sum(Gv[t] for t in range(16)) % P == Z
    if know is not None:
        got = (sum(ev(M3[t], know) * Gv[t] for t in PTS) + ev(M2[15], know) * Z) % P
        Gv[16] = (Gv[16] + (int(at(X, know) @ at(Y, know)) - got) * inv(ev(M3[16], know))) % P
    m = fmask(0, p, ser)
    return dict(v=v, h0=h0, g=[(Gv[t] - m[n]) % P for n, t in enumerate(PTS)], fill=fill), (X, Y, true)

def second_part(p, ser, XY, zp, vw1):
    x, _, _, _, sent = six(at(XY[0], zp), at(XY[1], zp), 0, H("start", vw1, zp, p), fmask(0, p, ser)[30:])
    return dict(sent=sent, x=x)

def make(p, ser, false=None, long=False):
    t = latent(*rotation(ser, p)); att = ("attempt", ser)
    if long:
        kc = ring(part[p]["kappa"], c); k = np.append(kc.astype(float), (BI**2 - kc @ kc)**0.5) / UNIT
        forced = lambda t: round((-k @ (t["O"] @ t["a"]) / NORM * t["radius"] - (BI / UNIT)**2 / 2) / STEP)
        t = dict(t, a=t["a"] * (-30 if forced(t) < 0 else 30)); n = forced(t)
    else:
        n = false if false is not None else score(part[p], nonce(part[p], t)[1], c)
    pub = public(p, t, c, n, att, b"c"); pub["OT"] = pub["O"].T
    s0 = G.parity(0, p, ser); pub["chi"] = [int(a + b) % 2 for a, b in zip(G.parity(0, p, att), s0)]
    x = witness(p, part[p], t, n, pub); x[PLACE["parity"]] = s0 // 2
    return x, pub, n

def run(pool, ser, lie=None, move=0, know=False, err=None, gamma0=1, long=False, fill=None, shift=lambda e: e, choose=None, provers=A):
    mu = powers(pool, ser, err); z = shared(0, "coin", pool, ser)
    dep = {p: sum((G.L[j] * products(j, p, pool, ser, mu) + sum(np.concatenate([pair(j, i, 99, "hand", ser, p), pair(j, i, 128, "handk", pool, p), pair(j, i, 1, "hand1", pool)]) for i in A)) % P for j in HELP) % P for p in provers}
    depn = {k: sum(G.L[j] * shared(j, "nu", ser, k) * shared(j, "a", ser) + sum(pair(j, i, 1, "w", ser, k)[0] for i in A) for j in HELP) % P for k in A}
    w = {p: make(p, ser, lie if p == 1 else None, long and p == 1) for p in provers}
    fl = {p: (fill(w[p][0]) if fill and p == 1 else None) for p in provers}
    fp = {p: first_part(p, ser, w[p][0], w[p][1], z if know and p == 1 else None, fl[p]) for p in provers}
    vw1 = H("vw1", ser, [(list(fp[p][0]["v"]), fp[p][0]["g"], w[p][1]["o"], w[p][1]["chi"]) for p in provers])
    zp = (sum(LP[i] * shared(i, "coin", pool, ser) + zero(i, vw1, "coin") for i in A) + move) % P
    assert zp == (z + move) % P
    sp = {p: second_part(p, ser, fp[p][1], zp, vw1) for p in provers}
    vw = H("vw", vw1, zp, [(sp[p]["sent"], sp[p]["x"]) for p in provers]); gam = field(vw, n=len(provers) + 1)
    base_ = {p: delta_from(np.zeros(227, dtype=object), p, fp[p][0], sp[p], w[p][1], zp, vw1) for p in provers}
    form = lambda p, vec: gam[1 + provers.index(p)] * (delta_from(vec[:-1], p, fp[p][0], sp[p], w[p][1], zp, vw1) - base_[p] + base_[p] * vec[-1])
    hand = lambda i, p: sum(np.concatenate([pair(j, i, 99, "hand", ser, p), pair(j, i, 128, "handk", pool, p), pair(j, i, 1, "hand1", pool)]) for j in HELP)
    opens = {i: sum(form(p, (G.L[i] * products(i, p, pool, ser, mu) - hand(i, p)) % P) for p in provers) - LP[i] * shared(i, "a", ser)
             + gamma0 * gam[0] * LP[i] * (mu[1][i] - zp * mu[0][i]) + zero(i, vw, "open") for i in A}
    e = shift((sum(opens.values()) + sum(form(p, dep[p]) for p in provers)) % P)
    out = {k: (sum(e * LP[l] * shared(l, "nu", ser, k) + G.L[l] * shared(l, "nu", ser, k) * shared(l, "a", ser) - sum(pair(j, l, 1, "w", ser, k)[0] for j in HELP)
                   + zero(l, vw, e, k) for l in A) + depn[k]) % P for k in A}
    return all(v == 0 for v in out.values()), [fp[p][1][2] for p in provers], w[1][2] * STEP

secret, part = keygen()
masked = {i: part[i]["kappa"] + G.kappa_mask(0, i, "pool") for i in A}
c = np.zeros(256, dtype=np.int64); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)


def fill(x):
    """Two free values whose squares repair the norm of a long direction."""
    a = x[PLACE["direction"]]
    want = ((NORM + 8)**2 - a @ a + inv(4)) % P
    for y in range(1, 200):
        r = sqrt_mod((want - y * y) % P, P)
        if r is not None:
            return [y, int(r)] + [0] * 13


def say(text, found, wanted):
    print(text, found, flush=True)
    assert found == wanted


lie, two = round(3 / STEP), dict(provers=(1, 3))
say("true proofs of three provers open all keys:", [run("pool", x)[0] for x in ("s1", "s2")], [True, True])
say("a score of three nats opens them:", run("pool", "s3", lie=lie, **two)[0], False)
say("true proofs on a coin that was opened falsely:", run("pool", "s4", move=5, **two)[0], False)
say("true proofs, with an error in the last power:", run("pool", "s7", err={30: 1}, **two)[0], False)
say("a direction thirty times too long:", run("pool", "s8", long=True, **two)[0], False)
say("control: a score of three nats, with the coin known ahead:", run("pool", "s6", lie=lie, know=True, **two)[0], True)
say("control: the long direction, with free values in the fill places:", run("pool", "s9", long=True, fill=fill, **two)[0], True)
