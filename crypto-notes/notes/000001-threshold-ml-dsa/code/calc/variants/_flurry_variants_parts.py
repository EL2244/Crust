"""Parts for flurry_variants_inputs.py: forms, strings and ideal proofs of the variants of Flurry.

Keys, shares and sessions have the sizes of specs/reference/flurry.py, with SHAKE256 for G and drawn pair keys. Only the budget is small, so that a play can pass it.
Strings that all roles form alike read the rules of the net. Tests of the base have no name of a rule and are never dropped.
"""
from math import log, log1p

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _resets_gifts_parties import DIGEST, F, G, N, RAW, SK, T, Net, Party, R, Refused, b, base, controls, copy, np, on, ref, rising, step, struct, u64

Q, P, ONE, BUDGET, SCALE, ALL = R.Q, F.PEAK, 1 << 32, (4000, 5800), (1, 5, 25, 125), tuple(range(1, N + 1))
FLAGS = ("counted", "cancel", "mu", "givers", "c", "names")


def form(*flags, kappa=1, rows=0): return b(sum(1 << FLAGS.index(f) for f in flags), kappa, rows) if flags or kappa != 1 or rows else b""
def read_form(x): v, k, r = x or b(0, 1, 0); return R.Obj(**{f: bool(v >> n & 1) for n, f in enumerate(FLAGS)}, kappa=k, rows=r, spot=k != 1)
def sessions(B, bits=20):  # the count L of the counted form, at a chance of 2^-20 in place of 2^-232
    return max(L for L in range(1, B // 49) if min((log(128) + bits * log(2) - L * log1p(-k / 200)) / (k / 200 / 49) for k in range(1, 200)) <= B)
COUNT = tuple(sessions(B) for B in BUDGET)
def listed(net, f):
    lst = F.make_list(RAW, DIGEST)
    lst.lid = G("list", RAW + DIGEST + f * on(net, "form in lid")).read(64)
    return lst
def terms_of(gated=0): return struct.pack("<QQB", 1, 900, 1) + b(gated)
def weight(c):  # |c(zeta)|^2 at the 128 roots, with no slack
    return ((c @ R.COS[R.ROOTS % 512]) ** 2 + (c @ R.COS[(R.ROOTS + 384) % 512]) ** 2) / ONE
def times(M, v): return np.array([sum(R.mul(a, [x % Q])[0] % Q for a, x in zip(row, v)) for row in M]) % Q
def matrix(label, x, r, c): return F.polys(G(label, x), r * c).reshape(r, c, 256)


# ---- offers from a seed and subkeys ----
def subkey(net, K, lid, i, j, cm, n):  # n is the number of the offer in its batch, which serves only if the digest is dropped
    return G("subkey", K + lid * on(net, "list in the subkey") + b(i, j) * on(net, "places in the subkey") + (cm if on(net, "digest in the subkey") else b(n))).read(32)
def bits(k, lid, i, j, cm): return R.unpack(G("bits", k + lid + b(i, j) + cm).read(512), 1)
B1, B2 = matrix("commit-matrix", R.rho(), 2, 14), matrix("pad-matrix", R.rho(), 5, 9)
def commitment(x): return R.pack((x[:2] + times(B1, x[2:])) % Q, 23)
def pad(x): return (x[2:7] + times(B2, x[7:])) % Q
def cell(f, k, lid, i, j, cm): return pad(bits(k, lid, i, j, cm)) if f.names else F.polys(G("deal", k + lid + b(i, j) + cm), R.L)
def piece(lst, i, seed):
    st = G("draw-offer", seed + lst.lid + b(i))
    op, a1, a2 = st.read(48), R.Draw(st, F.US1, R.L), R.Draw(st, F.US2, R.K)
    cm, mask = R.padded("share", lst.lid + b(i) + op, 23)
    return R.Obj(op=op, a1=a1, a2=a2, cm=cm, body=R.pack((R.matvec(R.ExpandA(R.rho()), a1) + a2 + mask) % Q, 23))
def dealt(f, lst, i, o, keys):
    """The bytes of an offer: digest, body, padded points and, with identifiable abort, commitments."""
    u, places = {j: cell(f, keys[j], lst.lid, i, j, o.cm) for j in ALL}, F.free(i, lst)
    at = lambda x: sum(w * v for w, v in zip(F.lagrange([0] + places, x), [o.a1] + [u[j] for j in places]))
    e = b"".join(R.pack((at(j) - u[j]) % Q, 23) for j in ALL if j not in places)
    return o.cm + o.body + e + b"".join(commitment(bits(keys[j], lst.lid, i, j, o.cm)) for j in ALL if f.names)
def parts(lst, i, x):
    rest, end = [j for j in ALL if j not in F.free(i, lst)], 4480 + 3680 * (N - T + 1)
    return R.Obj(cm=x[:64], body=x[64:4480], e=dict(zip(rest, F.cut(x[4480:end], 3680))), com=dict(zip(ALL, F.cut(x[end:], 1472))))
def offer_hash(net, lid, i, x):
    return G("offer", lid + b(i) + x[:64] + x[64:4480] * on(net, "body in the hash") + x[4480:] * on(net, "points in the hash")).read(64)
def attested(lid, i, j, cms, keys): return G("attest", lid + b(i, j) + b"".join(cms) + b"".join(keys)).read(32)
def matched(lid, i, j, cm, com): return G("match", lid + b(i, j) + cm + com).read(32)


# ---- tokens, masks and tags ----
def nonce(row, kid, i, seed):
    st = G("draw-token", seed)
    op, y1, y2 = st.read(48), R.Draw(st, row.uy1, R.L), R.Draw(st, row.uy2, R.K)
    return op, y1, y2, *committed(row, kid, i, op, y1, y2)
def committed(row, kid, i, op, y1, y2):
    cm, mask = R.padded("nonce", kid + b(i) + op, row.bw)
    return cm, R.pack((R.Enc((R.matvec(R.ExpandA(R.rho()), y1) + y2) % Q, row.bw) + mask) % (1 << row.bw), row.bw)
def bound(net, f, bw, rq, ctilde, c):
    more = b"" if not (f.c and on(net, "c in the label")) else bytes((c % 3 if on(net, "signs of c") else c % 2).tolist())
    return G("bind", b(bw) + rq + ctilde + more).read(64)
def wide(net, kid, bd, l): return matrix("mask-matrix", (bd if on(net, "request in A") else kid) + b(l) * on(net, "copy in A"), 5, 9)
def noise(net, K, bd, l, i, j):
    x = K * on(net, "pair key in n") + bd * on(net, "request in n") + b(l) * on(net, "copy in n") + F.both(i, j) * on(net, "places in n")
    return R.unpack(G("mask-noise", x).read(480), 3) * on(net, "noise in the mask")
def drop_tag(net, K, cd, i, j):
    return G("cancel" if on(net, "label of the tag") else "confirm", K + cd * on(net, "request in the tag") + (b(i, j) if on(net, "direction in the tag") else F.both(i, j))).read(32)
def lag(S, i): return int(F.lagrange(list(S), 0)[list(S).index(i)])
def scaled(x, v): return (v.astype(object) * x % Q).astype(np.int64)


# ---- an ideal proof system. It shows the witness if the statement is false, if the tape is known, or if one tape serves two statements. ----
def said(net, st):  # what the verifier ties the proof to
    if len(st) == 5: return repr(st if on(net, "opening in the statement") else st[:4])
    return repr(st if on(net, "challenge in the statement") else st[:6] + st[8:])
def prove(net, tape, known, statement, true, witness):
    table, key = net.__dict__.setdefault("proofs", {}), said(net, statement)
    old = [v for v in table.values() if v[0] == tape and v[1] != key]
    if not true or known or old: net.__dict__.setdefault("shown", []).extend([witness] + [v[3] for v in old])
    table[name := net.rng.bytes(32)] = (tape, key, true, witness)
    return name
def verify(net, name, statement): v = getattr(net, "proofs", {}).get(name); return bool(v and v[1] == said(net, statement) and v[2])
def binary(net, xs): return not on(net, "bits are bits") or all(x.min() >= 0 and x.max() <= 1 for x in xs)
def inside(net, v, u, rule):  # the range holds all values of the sampler, or else four deviations
    return not on(net, rule) or R.size(v) <= (143 * sum(u) if on(net, "ranges hold all values") else 4 * 12.8 * np.hypot.reduce(u))
def deals(net, lst, st, wit):  # the relation of Open
    kid, D, i, x, op = st
    o, (a1, a2, xs) = parts(lst, i, x), wit
    at = {0: a1 % Q} | {j: (pad(xs[j]) + (F.below_q(o.e[j]) if j in o.e else 0)) % Q for j in ALL}
    nodes = [0] + F.free(i, lst)
    line = all(((sum(scaled(int(w), at[m]) for w, m in zip(F.lagrange(nodes, j), nodes)) - at[j]) % Q == 0).all() for j in o.e)
    image = ((F.below_q(o.body) - R.padded("share", lst.lid + b(i) + op, 23)[1] - R.matvec(R.ExpandA(R.rho()), a1) - a2) % Q == 0).all()
    return bool(line and image and R.size(a1) <= 143 * 8 and R.size(a2) <= 143 * 4 and binary(net, xs.values()) and all(commitment(xs[j]) == o.com[j] for j in ALL))
def answers(net, st, wit):  # the relation of Prove: noise is bounded and not fixed
    kid, D, cms, e, i, S, bd, c, g, made, op, zs, into, across = st
    y1, y2, xin, xm, ns = wit
    c, row = np.frombuffer(c, np.int8).astype(np.int64), F.row_of(D)
    share = (F.below_q(e) + sum(R.X(a, pad(xin[j])) for j, a in zip(D, F.turn(kid, D)))) % Q
    r = (R.X(g, y1) + R.mul(c, scaled(lag(S, i), share))) % Q
    want = [(SCALE[l] * r + sum(F.mask_sign(i, j) * (times(wide(net, kid, bd, l), xm[j][7:]) + ns[l][j]) for j in xm)) % Q for l in range(4)]
    return bool(b"".join(committed(row, kid, i, op, y1, y2)) == made and inside(net, y1, row.uy1, "range of y1") and inside(net, y2, row.uy2, "range of y2")
                and binary(net, [*xin.values(), *xm.values()]) and len(zs) == len(want) and all(R.pack(w, 23) == z for w, z in zip(want, zs))
                and all(commitment(xin[j]) == into[j] for j in D) and all(commitment(xm[j]) == across[j] for j in xm) and all(0 <= n.min() and n.max() < 8 for l in ns for n in l.values()))


# ---- what the adversary computes ----
V = np.array([[pow(1753, (2 * k + 1) * j, Q) for j in range(256)] for k in range(256)])
W = np.array([[pow(1753, -(2 * k + 1) * j % 512, Q) for k in range(256)] for j in range(256)])
def ntt(x): return (x % Q) @ V.T % Q
def intt(x): return (x % Q) @ W.T % Q * pow(256, -1, Q) % Q
def inv(x): return np.array([pow(int(v), Q - 2, Q) for v in x])
def divide(v, d): return intt(ntt(v) * inv(ntt(d)) % Q)
def solve(M, v):
    """The solution of M x = v in the ring, by elimination in each slot, on the first rows that serve."""
    a = np.concatenate([ntt(M), ntt(v)[:, None]], 1)
    for k in range(M.shape[1]):
        a[k] = a[k] * inv(a[k, k]) % Q
        for r in range(len(a)):
            if r != k: a[r] = (a[r] - a[r, k] * a[k]) % Q
    return intt(a[:M.shape[1], -1])
def stock(pk, M, sig):  # the ML-DSA-65 verifier of a library, with an empty context
    try: return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, M) is None
    except InvalidSignature: return False
def forge(net, pk, D, s1):
    """Signs a message that nobody approved, from the first part of a key."""
    row, mu = F.row_of(D), R.mu_of(R.H(pk, 64), b"", b"forged")
    for _ in range(4):
        _, y1, y2, _, _ = nonce(row, bytes(64), 1, net.rng.bytes(64))
        ch = R.Challenge((R.matvec(R.ExpandA(R.rho()), y1) + y2) % Q, mu, row)
        z = R.centre(y1 + R.mul(ch[3], s1 % Q), Q)
        if R.size(z) < 1 << 19 and (sig := R.Combine([z], pk, ch, b"", None)) and stock(pk, b"forged", sig): return True
    return False
