# Steps 4 to 7 of a session over GF(2^148), with the inner protocol of Section 11, on a small random circuit.
# The value f(z) stands for the decryption, and a random string for the root of the nonce tree. All randomness comes
# from a fixed seed.
# The validator's weight is computed from one copy of the circuit, as on the page.
import hashlib, random

P, KAPPA, SKEW = 149, 148, 8
FULL = (1 << P) - 1
WORD_VARS, GATE_VARS, COPY_VARS, USED, PUBLIC = 2, 8, 3, 6, 16
A, NU = WORD_VARS + COPY_VARS, GATE_VARS + COPY_VARS
rnd = random.Random(1)


def normal(x):
    return x ^ FULL if x & 1 else x


ONE = normal(1)


def spread(x):
    return int.from_bytes(format(x, "b").encode().translate(bytes.maketrans(b"01", b"\0\1")), "big")


PARITY = bytes(48 + (i & 1) for i in range(256))


def mul(x, y):
    r = int((spread(x) * spread(y)).to_bytes(2 * P, "big").translate(PARITY), 2)
    return normal((r & FULL) ^ (r >> P))


def rotate(x, k):  # times zeta^k
    k %= P
    return normal((x << k | x >> (P - k)) & FULL)


def frobenius(x, l):  # the power 2^l, which permutes the powers of zeta
    m = pow(2, l % KAPPA, P)
    return sum(1 << (i * m % P) for i in range(1, P) if x >> i & 1)


def inverse(x):
    r = ONE
    for l in range(1, KAPPA):
        r = mul(r, frobenius(x, l))
    return r


def xor(values):
    s = 0
    for v in values:
        s ^= v
    return s


def element():
    return rnd.getrandbits(KAPPA) << 1


def eq_table(z):
    t = [ONE]
    for x in z:
        h = [mul(v, x) for v in t]
        t = [u ^ v for u, v in zip(t, h)] + h
    return t


def fold(t, x):
    return [u ^ mul(x, u ^ v) for u, v in zip(t[::2], t[1::2])]


def restrict(t, prefix):
    for x in prefix:
        t = fold(t, x)
    return t


def value(t, z):
    return restrict(t, z)[0]


def dual_sum(theta, l):  # the sum over i of sigma^l(omega_i*) theta_i, where omega_i* = 1 + zeta^-i
    m = pow(2, l, P)
    return xor(t ^ rotate(t, -i * m) for i, t in enumerate(theta, 1))


# ---- the circuit: each side of a gate is a set of witness bits and a set of public bits, of which bit 0 is the
# constant ----


def random_circuit():
    inputs, gates, outputs = 64, [], PUBLIC - 1
    wires = inputs
    for _ in range((1 << GATE_VARS) - outputs):
        side = lambda: (set(rnd.sample(range(wires), 3)), {0} if rnd.random() < 0.5 else set())
        gates.append((side(), side(), ({wires}, set())))
        wires += 1
    for i in range(outputs):  # 1 * (two wires + public bit) = 0
        gates.append(((set(), {0}), ({wires - 1 - i, wires - 40 - i}, {1 + i}), (set(), set())))
    assert wires <= KAPPA << WORD_VARS
    return inputs, gates


def run_circuit(circuit):
    inputs, gates = circuit
    w = [rnd.getrandbits(1) for _ in range(KAPPA << WORD_VARS)]
    x = [1]
    for a, b, c in gates:
        side = lambda s: (sum(w[i] for i in s[0]) + (0 in s[1])) & 1
        if c[0]:
            w[min(c[0])] = side(a) & side(b)
        else:
            x.append(side(b))
    return x, [sum(w[KAPPA * u + i] << (i + 1) for i in range(KAPPA)) for u in range(1 << WORD_VARS)]


def block(circuit):
    x, f = [], []
    for m in range(1 << COPY_VARS):
        xm, fm = run_circuit(circuit) if m < USED else ([0] * PUBLIC, [0] * (1 << WORD_VARS))
        x.append(xm)
        f += fm
    return x, f


def gate_tables(circuit, x, f):
    t = [[], [], []]
    for m, xm in enumerate(x):
        words = f[m << WORD_VARS : (m + 1) << WORD_VARS]
        for gate in circuit[1]:
            for table, (private, public) in zip(t, gate):
                table.append(
                    (sum(words[i // KAPPA] >> (i % KAPPA + 1) & 1 for i in private) + sum(xm[i] for i in public)) & 1
                )
    return t


def weights(circuit, s, eta):  # theta on the witness bits of one copy, and the weights of its public bits
    e, theta, public = eq_table(s[:GATE_VARS]), [0] * (KAPPA << WORD_VARS), [0] * PUBLIC
    for tau, c in enumerate((ONE, eta, mul(eta, eta))):
        for gate, v in zip(circuit[1], e):
            v = mul(v, c)
            for i in gate[tau][0]:
                theta[i] ^= v
            for i in gate[tau][1]:
                public[i] ^= v
    return theta, public


def phis(lam):
    out = []
    for l in range(KAPPA):
        p = ONE
        for b in range(SKEW):
            if l >> b & 1:
                p = mul(p, frobenius(lam[b], -(l >> (b + 1) << (b + 1))))
        out.append(p)
    return out


class Transcript:
    def __init__(self, root, shape, x, tamper=None):
        self.h, self.messages, self.tamper = hashlib.shake_256(repr(("chal", root, shape, x)).encode()), [], tamper

    def send(self, v):
        if len(self.messages) == self.tamper:
            v ^= 2
        self.messages.append(v)
        self.h.update(b"m" + v.to_bytes(19, "little"))
        return v

    def challenge(self):
        self.h.update(b"c")
        return (int.from_bytes(self.h.digest(19), "little") & (1 << KAPPA) - 1) << 1


def prove(circuit, x, f, root, shape, tamper=None):
    tr = Transcript(root, shape, x, tamper)
    r = [tr.challenge() for _ in range(NU)]
    t, s = [[ONE if b else 0 for b in table] for table in gate_tables(circuit, x, f)], []
    for i in range(NU):
        e, (a, b, c) = eq_table(r[i + 1 :]), t
        tr.send(
            xor(
                mul(v, mul(a[2 * w], b[2 * w + 1]) ^ mul(a[2 * w + 1], b[2 * w]) ^ c[2 * w] ^ c[2 * w + 1])
                for w, v in enumerate(e)
            )
        )
        tr.send(xor(mul(v, mul(a[2 * w] ^ a[2 * w + 1], b[2 * w] ^ b[2 * w + 1])) for w, v in enumerate(e)))
        s.append(tr.challenge())
        t = [fold(table, s[-1]) for table in t]
    tr.send(t[0][0]), tr.send(t[1][0])
    theta, _ = weights(circuit, s, tr.challenge())
    copies = eq_table(s[GATE_VARS:])
    conj = [
        [frobenius(dual_sum(theta[KAPPA * u : KAPPA * (u + 1)], l), -l) for u in range(1 << WORD_VARS)]
        for l in range(KAPPA)
    ]
    omega = [[mul(frobenius(e, -l), w) for e in copies for w in conj[l]] for l in range(KAPPA)]
    u = [xor(map(mul, o, f)) for o in omega] + [0] * ((1 << SKEW) - KAPPA)
    lam = []
    for b in range(SKEW):
        tr.send(xor(frobenius(v, j << (b + 1)) for j, v in enumerate(u[1::2])))
        lam.append(tr.challenge())
        u = [v0 ^ mul(frobenius(lam[b], -(j << (b + 1))), v1) for j, (v0, v1) in enumerate(zip(u[::2], u[1::2]))]
    phi = phis(lam)
    w = [xor(mul(p, o[i]) for p, o in zip(phi, omega)) for i in range(1 << A)]
    for i in range(A):
        tr.send(xor(map(mul, w[::2], f[::2])))
        tr.send(xor(mul(w[j] ^ w[j + 1], f[j] ^ f[j + 1]) for j in range(0, len(f), 2)))
        q = tr.challenge()
        w, f = fold(w, q), fold(f, q)
    tr.send(f[0])
    return tr.messages


def verify(circuit, x, messages, root, shape):
    """Returns q0, and the two sides of the last check without y0: the weight and the claimed sum."""
    # an element is sent as its 148 bits
    assert len(messages) == 2 * NU + 2 * A + 11 and all(0 <= v <= FULL and not v & 1 for v in messages)
    tr, it = Transcript(root, shape, x), iter(messages)
    take = lambda: tr.send(next(it))
    r, s, claim = [tr.challenge() for _ in range(NU)], [], 0
    for i in range(NU):
        g1, g2 = take(), take()
        s.append(tr.challenge())
        claim ^= mul(r[i] ^ s[i], g1) ^ mul(r[i] ^ mul(s[i], s[i]), g2)
    a1, a2 = take(), take()
    eta = tr.challenge()
    theta, public = weights(circuit, s, eta)
    claim = a1 ^ mul(eta, a2) ^ mul(mul(eta, eta), claim ^ mul(a1, a2))
    claim ^= xor(mul(e, xor(w for w, b in zip(public, xm) if b)) for e, xm in zip(eq_table(s[GATE_VARS:]), x))
    lam = []
    for b in range(SKEW):
        y = take()
        lam.append(tr.challenge())
        claim ^= frobenius(y, 1 << b) ^ mul(lam[b], y)
    q = []
    for i in range(A):
        g0, g2 = take(), take()
        q.append(tr.challenge())
        claim = g0 ^ mul(q[i], claim ^ g2) ^ mul(mul(q[i], q[i]), g2)
    coefficient = phis(lam)
    for l in range(KAPPA):
        for sm, qm in zip(s[GATE_VARS:], q[WORD_VARS:]):
            coefficient[l] = mul(coefficient[l], ONE ^ frobenius(sm, -l) ^ qm)
    # columns[k] collects bit k of every theta, so that the linear map is applied once to each zeta^k
    columns = [0] * KAPPA
    for u, e in enumerate(eq_table(q[:WORD_VARS])):
        for k in range(KAPPA):
            word = xor(
                ONE ^ rotate(ONE, -i) for i, t in enumerate(theta[KAPPA * u : KAPPA * (u + 1)], 1) if t >> (k + 1) & 1
            )
            columns[k] ^= mul(e, word)
    image = lambda k: xor(rotate(c, k * pow(2, -l, P)) for l, c in enumerate(coefficient))
    return q, xor(mul(c, image(k)) for k, c in enumerate(columns, 1)), claim


def walks(q, y, z, f, b, L, tamper=None):
    """Steps 5 and 6 with a server that follows the table f. Returns the walks whose table check fails, the end value and the number of elements sent.
    With tamper = (i, j), the server alters its message for walk j at coordinate i, and with i = A - L, entry j of the table.
    """
    y, sent = list(y), 0
    for i in range(0, A - L, b):
        t = restrict(f, z[:i])
        for j, qj in enumerate(q):
            e = eq_table(qj[i + b :])
            r = [xor(map(mul, t[v :: 1 << b], e)) for v in range(1 << b)]
            r[-1] ^= 2 * (tamper == (i, j))
            # the constant coefficient is not sent, and the validator fills it in
            shift = value(r, qj[i : i + b]) ^ y[j]
            y[j] = value(r, z[i : i + b]) ^ shift
            sent += (1 << b) - 1
    r = [v ^ 2 * (tamper == (A - L, j)) for j, v in enumerate(restrict(f, z[: A - L]))]
    failed = [f"table {j}" for j, (qj, yj) in enumerate(zip(q, y)) if value(r, qj[A - L :]) != yj]
    return failed, value(r, z[A - L :]), sent + (1 << L) - len(q)


def session(circuit, x, f, b=1, L=2, k=2, tamper=None, solve=False, known=None, guess=False, start=None, walk=None):
    """The server commits to f. With 'solve' it sends the y0 that passes the last check of the inner protocol. With 'known' it also runs the attack of
    Proposition 13 on that coordinate of z, or on a guess at it. 'tamper', 'start' and 'walk' alter one message. Returns the checks that fail.
    """
    z, root = [element() for _ in range(A)], rnd.getrandbits(288)
    shape = (
        P,
        WORD_VARS,
        GATE_VARS,
        COPY_VARS,
        L,
        k,
        b,
        [[sorted(s) for side in gate for s in side] for gate in circuit[1]],
    )
    decrypted = value(f, z)
    messages = prove(circuit, x, f, root, shape, tamper)
    q0, weight, claim = verify(circuit, x, messages, root, shape)
    y0, g = mul(claim, inverse(weight)) if solve else messages[-1], f
    if known is not None:
        zi = element() if guess else z[known]
        slope = mul(y0 ^ value(f, q0), inverse(q0[known] ^ zi))
        g = [v ^ mul(slope, zi ^ (ONE if w >> known & 1 else 0)) for w, v in enumerate(f)]
    q = [q0] + [[element() for _ in range(A)] for _ in range(k)]
    y = [y0] + [value(g, qj) ^ 2 * (start == j) for j, qj in enumerate(q[1:], 1)]
    failed, end, sent = walks(q, y, z, g, b, L, walk)
    failed = ["inner"] * (mul(weight, y0) != claim) + failed + ["mismatch"] * (end != decrypted)
    return failed, len(messages), sent + k


x, _ = element(), element()
trace = lambda v: xor(frobenius(v, l) for l in range(KAPPA))
assert mul(x, inverse(x)) == ONE and frobenius(x, 1) == mul(x, x)
assert all(trace(mul(x, ONE ^ rotate(ONE, -i))) == (ONE if x >> i & 1 else 0) for i in range(1, P))
circuit = random_circuit()
x, f = block(circuit)
print(
    f"{USED} of {1 << COPY_VARS} copies used, 2^{GATE_VARS} gates and 2^{WORD_VARS} elements in a copy; nu = {NU}, a = {A}"
)
for b, L in ((1, 2), (1, 3), (3, 2)):
    failed, inner, rest = session(circuit, x, f, b, L)
    assert not failed and inner == 2 * NU + 2 * A + 11 and rest == 2 + 3 * (A - L) // b * (2**b - 1) + 2**L - 3
    print(f"honest server, b = {b}, L = {L}: accepted; {inner} elements in the inner protocol and {rest} in the walks")
faults = {
    "a gate's output flipped": (x, f[:4] + [f[4] ^ 1 << 100] + f[5:]),
    "a public bit flipped": (x[:2] + [x[2][:5] + [1 - x[2][5]] + x[2][6:]] + x[3:], f),
    "an unused copy declared used": (x[:7] + [x[0]], f),
}
servers = (
    ("sends the true y0", {}, ["inner"]),
    ("solves for y0", {"solve": True}, ["table 0"]),
    ("guesses the first coordinate of z", {"solve": True, "known": 0, "guess": True}, ["mismatch"]),
    ("guesses the last coordinate of z", {"solve": True, "known": A - 1, "guess": True}, ["mismatch"]),
    ("knows the first coordinate of z", {"solve": True, "known": 0}, []),
    ("knows the last coordinate of z", {"solve": True, "known": A - 1}, []),
)
for name, (xf, ff) in faults.items():
    t = gate_tables(circuit, xf, ff)
    assert any(u & v != w for u, v, w in zip(*t))
    print(name)
    for what, how, expected in servers:
        failed = session(circuit, xf, ff, **how)[0]
        assert failed == expected
        print(f"  a server that {what}: " + (f"refused ({failed[0]})" if failed else "accepted"))
places = range(2 * NU + 2 * A + 10)
assert all(session(circuit, x, f, tamper=i, solve=True)[0] == ["table 0"] for i in places)
print(f"a valid block with one message before y0 altered, at each of {len(places)} places: refused (table 0)")
assert all(session(circuit, x, f, start=j)[0] == [f"table {j}"] for j in (1, 2))
assert all(session(circuit, x, f, walk=(i, j))[0] == [f"table {j}"] for i in range(A - 2) for j in range(3))
assert all(
    session(circuit, x, f, walk=(A - 2, j))[0] == ["table 0", "table 1", "table 2", "mismatch"] for j in range(4)
)
print(
    f"a valid block with a start value (2 places), a message of a walk ({3 * (A - 2)} places) or an entry of the table (4 places) altered: refused"
)
