"""A model of the accumulator with ring claims: five ways to create money, against the split fold and typing.

The field is prime, so that balance is one linear constraint. A proof shows its witness z in the clear.
Its verifier reads no matrix: it takes the value of a random combination of the constraints as a hint,
tests that the hint is zero, and leaves a claim on the table. A step's witness has one wire, fault,
which is nonzero if the step's code refuses its children, its fold or its list; the step's matrix asks
that the wire be zero. So a false statement leaves a false claim, and only the last check can find it.
"""

import hashlib, random

P, BITS = 2**61 - 1, 6
SIZE = 1 << BITS  # both tables have 4 ids of 2 rows and 8 columns
VAL, ABS, STEP, RING = range(4)


def H(*xs):
    return int.from_bytes(hashlib.blake2b(repr(xs).encode(), digest_size=16).digest(), "big") % P


def at(cid, row, col):
    return cid * 16 + row * 8 + col


random.seed(1)
M = [0] * SIZE  # the main table
for col, a in enumerate((1, 1, -1, -1, -1)):
    M[at(VAL, 0, col)] = a % P  # in1 + in2 - out1 - out2 - fee = 0
M[at(ABS, 0, 0)] = 1  # the wire "found among the spent nullifiers" is 0
M[at(STEP, 0, 0)] = 1  # fault = 0
M[at(RING, 0, 0)] = 1  # the ring proof's output is the hash of its txids
R = [0] * SIZE  # the ring table: sig = key * a + txid * b stands in for a signature
A_, B_ = random.randrange(P), random.randrange(P)
R[at(RING, 0, 1)], R[at(RING, 0, 2)], R[at(RING, 0, 3)] = A_, B_, P - 1


def dot(w, t):
    return sum(x * y for x, y in zip(w, t)) % P


def bind(t, y):
    return [(t[i] + y * (t[i + 1] - t[i])) % P for i in range(0, len(t), 2)]


def ext(t, p):
    for y in p:
        t = bind(t, y)
    return t[0]


def eq(p):
    w = [1]
    for y in reversed(p):
        w = [c for x in w for c in (x * (1 - y) % P, x * y % P)]
    return w


def weights(cid, r, z):
    w = [0] * SIZE
    for row in range(2):
        for col, x in enumerate(z):
            w[at(cid, row, col)] = pow(r, row, P) * x % P
    return w


class Obj:
    def __init__(s, cid, out, z, acc=None, kids=(), hints=(0,)):
        s.cid, s.out, s.z, s.kids, s.hints = cid, out, z, kids, hints
        s.acc = acc or ([0] * BITS, M[0], R[0])


def verify(o):
    """The verifier without matrices: returns (accepted, claims on M, claims on R)."""
    r = H("proof", o.cid, o.out, o.acc, o.z)
    w = weights(o.cid, r, o.z)
    if o.cid != RING:
        return o.hints == (0,), [(w, 0)], []
    rho = H("ring", r)  # a ring proof ends in one equation on its two hints
    return (o.hints[0] + rho * o.hints[1]) % P == 0, [(w, o.hints[0])], [(w, o.hints[1])]


def claims(kids):
    """Main claims come from ordinary children. The others are a ring proof's claims on M, and all claims on R."""
    ok, main, ring_m, ring_r = True, [], [], []
    for k in kids:
        a, m, r = verify(k)
        ok &= a
        if k.cid == RING:
            ring_m += m
            ring_r += r
        else:
            main += m + [(eq(k.acc[0]), k.acc[1])]
            ring_r.append((eq(k.acc[0]), k.acc[2]))
    return ok, main, ring_m, ring_r


def batch(cl, mu, first=0):
    w, c = [0] * SIZE, 0
    for i, (wi, vi) in enumerate(cl):
        f = pow(mu, first + i, P)
        w = [(x + f * y) % P for x, y in zip(w, wi)]
        c = (c + f * vi) % P
    return w, c


def message(pairs, c):
    """h(0) and h(2) of the true round polynomial plus defect * y, so that h(0) + h(1) = c."""
    h = [sum(dot(bind(w, y), bind(t, y)) for w, t in pairs) % P for y in (0, 1, 2)]
    d = (c - h[0] - h[1]) % P
    return h[0], (h[2] + 2 * d) % P


def update(msg, c, y):
    h0, h2 = msg
    h1, half = (c - h0) % P, (P + 1) // 2
    return (h0 * (y - 1) * (y - 2) * half - h1 * y * (y - 2) + h2 * y * (y - 1) * half) % P


def start(kids, split):
    """Returns the state and the sumchecks, each as [weights on M, weights on R, claimed sum]."""
    _, main, ring_m, ring_r = claims(kids)
    state = H("fold", [(k.cid, k.out, k.acc, k.z, k.hints) for k in kids])
    sums = []
    for on_m, on_r in [(main, []), (ring_m, ring_r)] if split else [(main + ring_m, ring_r)]:
        (w, c), (w2, c2) = batch(on_m, state), batch(on_r, state, len(on_m))
        sums.append([w, w2, (c + c2) % P])
    return state, sums


def fold_prove(kids, split, move):
    """A prover that carries any defect to the end. With move it puts the defect in the ring value, if it can."""
    state, sums = start(kids, split)
    m, r, msgs, p = M, R, [], []
    for _ in range(BITS):
        ms = [message([(w, m), (w2, r)], c) for w, w2, c in sums]
        state = H(state, ms)
        sums = [[bind(w, state), bind(w2, state), update(x, c, state)] for x, (w, w2, c) in zip(ms, sums)]
        m, r = bind(m, state), bind(r, state)
        msgs.append(ms)
        p.append(state)
    (w, w2, c), inv = sums[0], lambda x: pow(x, -1, P)
    if split:
        v = c * inv(w[0]) % P
    else:
        v = m[0] if move else (c - w2[0] * r[0]) * inv(w[0]) % P
    w, w2, c = sums[-1]
    return msgs, (p, v, (c - w[0] * v) * inv(w2[0]) % P)


def fold_verify(kids, msgs, acc, split):
    state, sums = start(kids, split)
    if len(msgs) != BITS or any(len(ms) != len(sums) for ms in msgs):
        return False
    p = []
    for ms in msgs:
        state = H(state, ms)
        sums = [[w, w2, update(x, c, state)] for x, (w, w2, c) in zip(ms, sums)]
        p.append(state)
    return p == acc[0] and all((ext(w, p) * acc[1] + ext(w2, p) * acc[2]) % P == c for w, w2, c in sums)


def chain(entries):
    y = 0
    for e in entries:
        y = H("list", y, e)
    return y


def step(kids, opened, entries, cfg, move=True):
    """Joins its children's entries. opened[i] is None if child i's output is one entry, else an opening of it."""
    split, typed = cfg
    msgs, acc = fold_prove(kids, split, move)
    ok, have = claims(kids)[0] and fold_verify(kids, msgs, acc, split), set()
    for k, op in zip(kids, opened):
        if k.cid == RING and typed:
            ok &= op is not None and k.out == H("batch", op)
            have |= {H("row", t) for t in op or ()}
        elif op is None:
            have.add(k.out)
        else:
            ok &= k.out == chain(op)
            have |= set(op)
    ok &= set(entries) <= have
    return Obj(STEP, chain(entries), [0 if ok else 1], acc, kids)


# The ledger. A payment is (txid, key, amounts, nullifier); validators compute its three entries.
SPENT = {H("nf", 0)}
val_entry = lambda pay: H("val", pay[0], pay[2])
abs_entry = lambda pay: H("abs", pay[0], pay[3])
row_entry = lambda pay: H("row", pay[0])
entries_of = lambda pays: [e for x in pays for e in (val_entry(x), abs_entry(x), row_entry(x))]
value = lambda pay: Obj(VAL, val_entry(pay), list(pay[2]))
absent = lambda pay: Obj(ABS, abs_entry(pay), [int(pay[3] in SPENT)])


def ring(pay, cfg, out=None, signed=True):
    """A ring proof for one signature. With out, a forged one: its main hint is true and its ring hint takes the error."""
    honest = H("batch", [pay[0]]) if cfg[1] else row_entry(pay)
    sig = (A_ * pay[1] + B_ * pay[0] + (0 if signed else 1)) % P
    o = Obj(RING, honest if out is None else out, [int(out is not None), pay[1], pay[0], sig], hints=(0, 0))
    if out is not None:
        r = H("proof", o.cid, o.out, o.acc, o.z)
        v = dot(weights(RING, r, o.z), M)
        o.hints = (v, -v * pow(H("ring", r), -1, P) % P)
    return o


def check(root, pays, evaluator):
    ok, main, _ = verify(root)
    ok &= root.cid == STEP and all(dot(w, M) == v for w, v in main) and root.out == chain(entries_of(pays))
    ok &= ext(M, root.acc[0]) == root.acc[1]
    return ok and (not evaluator or ext(R, root.acc[0]) == root.acc[2])


GOOD = (11, 7, (30, 12, 28, 12, 2), H("nf", 1))
OTHER = (12, 8, (5, 5, 4, 4, 2), H("nf", 2))
MINT = (13, 9, (30, 12, 28, 99, 2), H("nf", 3))  # pays out more than it brings in
TWICE = (14, 9, (30, 12, 28, 12, 2), H("nf", 0))  # spends a spent note


def stamp(pay, cfg, v=None, a=None, signed=True, move=True):
    kids = [v or value(pay), a or absent(pay), ring(pay, cfg, signed=signed)]
    return step(kids, [None, None, [pay[0]] if cfg[1] else None], entries_of([pay]), cfg, move)


def block(stamps, pays, cfg, opened=None):
    opened = opened or [entries_of([x]) for x in pays]
    return step(stamps, opened, entries_of(pays), cfg), pays


def rewrap(root, pays, cfg):
    """One more step, in which the prover can move a fault of the step below."""
    return block([root], pays, cfg, [entries_of(pays)])


def honest(cfg, signed=True):
    return block([stamp(GOOD, cfg, signed=signed), stamp(OTHER, cfg)], [GOOD, OTHER], cfg)


def false_balance(cfg):
    return block([stamp(MINT, cfg), stamp(OTHER, cfg)], [MINT, OTHER], cfg)


def invented_entry(cfg):
    """A merge lists entries that no child proved. The error rides in the main value for one step, then moves."""
    bad = step([stamp(OTHER, cfg)], [entries_of([OTHER])], entries_of([OTHER, MINT]), cfg)
    mid = step([bad], [entries_of([OTHER, MINT])], entries_of([OTHER, MINT]), cfg, move=False)
    return rewrap(mid, [OTHER, MINT], cfg)


def output_as_value(cfg):
    return block([stamp(MINT, cfg, v=ring(MINT, cfg, val_entry(MINT)))], [MINT], cfg)


def output_as_absence(cfg):
    return block([stamp(TWICE, cfg, a=ring(TWICE, cfg, abs_entry(TWICE)))], [TWICE], cfg)


def output_as_list(cfg):
    kids = [ring(MINT, cfg, chain(entries_of([MINT]))), stamp(OTHER, cfg)]
    return rewrap(*block(kids, [MINT, OTHER], cfg), cfg)


CONFIGS = {"neither": (False, False), "typing": (False, True), "split": (True, False), "both": (True, True)}
ATTACKS = (false_balance, invented_entry, output_as_value, output_as_absence, output_as_list)
for evaluator in (True, False):
    print("Ring evaluator", "on" if evaluator else "off", "(1 = the validator accepts)")
    print(f"  {'':18}", *(f"{n:>8}" for n in CONFIGS))
    rows = [("honest", honest), ("unsigned spend", lambda c: honest(c, False))] + [(f.__name__, f) for f in ATTACKS]
    for name, f in rows:
        print(f"  {name:18}", *(f"{int(check(*f(c), evaluator)):8}" for c in CONFIGS.values()))
    print(
        f"  {'attacks accepted':18}", *(f"{sum(check(*f(c), evaluator) for f in ATTACKS):8}" for c in CONFIGS.values())
    )

# A fold that leaves out messages or rounds is refused.
for split in (False, True):
    kids = [value(MINT)]
    state, p = start(kids, split)[0], []
    assert not fold_verify(kids, [], ([], 0, 0), split)
    for _ in range(BITS):
        state = H(state, [])
        p.append(state)
    assert not fold_verify(kids, [[]] * BITS, (p, 0, 0), split)
