"""Tools of the adversary and of the judge for plays on Graupel's lock, on the parties of _graupel.py.

The adversary's tools read messages, public values, and the records of corrupt parties. The evaluator is a public
function, so the adversary calls it for ciphertexts. Only Judge reads the dealer's secrets and honest states.
"""
from _graupel import *

HALF = 385  # a top digit moved by 385 moves the range by 16 or 17 of 32, so each refused cell is accepted


def lean(deal):
    """Keeps few cached ciphertexts, to spare memory."""
    deal.loaded.products.size, deal.loaded.ev.values.size, deal.loaded.ev.blocks.size = 4, 8, 8
    return deal


def digit(v, k):
    return v // P**k % P


def with_digits(v, **new):
    """v with the digits d0 to d3 that are named set to new values."""
    return sum(new.get("d%d" % k, digit(v, k)) % P * P**k for k in range(4))


def run_to_R3(co, parties, J, msg, heard=None):
    """R1 and R2 on true replies. Gives v for each live attempt. heard takes the list of openers and the messages of R2."""
    openers = co.after_R1(each(parties, "R1", co.request(J, b"", msg), b"", msg))
    sent = each(parties, "R2", openers)
    if heard is not None:
        heard.update(openers=openers, R2=sent)
    return co.after_R2(sent)


class Shadow(Party):
    """A corrupt party, or one that has fallen, set on a session from its stored record and the recorded messages."""

    def follow(self, task, cms, ops, reply, J, msg, openers):
        S, ev, tid = list(task[65:]), self.loaded.ev, Hash("task", task)
        pieces = b"".join(G("coin-piece", tid, i, o).read(64) for i, o in zip(S, split(ops, 48)))
        coin = G("coin", tid, bytes(S), cms, pieces).read(64)
        blocks = [ev.evaluate(G("block", coin, n).read(48)) for n in range(task[64])]
        bid = Hash("batch", Hash("session", tid, bytes(S), cms, coin), *[x["hash"] for x in blocks])
        mu = mldsa.mu_of(self.g["pk"], mldsa.format_message(msg, b""))
        view1 = Hash("opening-view", Hash("view-bodies", bid, bytes(S), reply), bytes(J), mu)
        body, att = split(reply[64 * len(S) * 7 * task[64]:], 2688), {}
        listed = {i: split(x, 48) for i, x in zip(S, split(openers, 48 * len(J)))}
        for n, j in enumerate(J):
            w = open_w(bid, j, S, unpack(body[j], W_MOD, 1536), {i: listed[i][n] for i in S})
            if picked := pick(self.g["pk"], mu, w):
                cv, hv = ev.ct_v(blocks[j // 7], j % 7, picked[3])
                att[j] = dict(tilde=picked[2], c=picked[3], cv=cv, hv=hv)
        view2 = Hash("view-openers", view1, bytes(J), bytes(S), openers)
        self.b = dict(S=S, bid=bid, block=blocks, att=att, ses=dict(view2=view2, live=list(att)), place=S.index(self.i))
        return self


def fraction(x, M):
    """M x / Q as floats, for integers x in [0, Q)."""
    return (np.asarray(x, dtype=object) * (M << 20) // Q).astype(np.float64) / 2**20


def view3_of(p, values):
    s = p.b["ses"]
    return Hash("view-values", s["view2"], bytes(s["live"]), values)


def parts(p, j, message):
    """The lock and the masked z of attempt j in a message of R3 of the session that p is set on."""
    count = lock_shape(len(p.b["S"]))[1] * len(p.b["S"])
    size = (11 * count + 7) // 8
    at = p.b["ses"]["live"].index(j) * (size + 4960)
    return unpack(message[at:at + size], LOCK_MOD, count), unpack(message[at + size:at + size + 4960], Z_MOD, 1280)


def joined(known):
    """One party whose share of a phase is the sum of those of the known parties."""
    p, S = copy.copy(known[0]), known[0].b["S"]
    weight = lambda k: np.array([k.build.weight(k.i, S) % m for m in QS[:6]]).reshape(6, 1, 1)
    ok = sum(p.R.mul(k.ok, weight(k)) for k in known) % MODS
    p.share = lambda ct: share_of(p.R, ok, 1, min(S) in [k.i for k in known], ct)
    return p


_SHARES = Memo(16)


def bare_lock(known, h, j, v, message):
    """The lock message of signer h, less its pads with the known parties, plus their shares. v holds all values of the
    reply. If all other signers are known, this is 2^11 times the lock, plus the noise and the string of h."""
    def shares():
        share, src = joined(known).lock_value(j, v[j])
        return fraction(share, LOCK_MOD), src

    first = known[0]
    name = (first.b["bid"], j, first.b["att"][j]["hv"], v[j], first.build.name, tuple(p.i for p in known))
    (total, src), view3 = _SHARES.get_or(name, shares), view3_of(first, Coordinator.values(v))
    y = parts(first, j, message)[0] + total
    for p in known:
        y += p.pad("pad-lock", view3, j, src, LOCK_MOD, len(y), [h])
    return y % LOCK_MOD


def bare_z(known, h, j, v, message, uk):
    """In the same way y of h plus c s1, centred, under a guess of the unlock string of h."""
    values, first = Coordinator.values(v), known[0]
    cz = first.ct_z(first.b["att"][j]["c"])
    hz = ct_hash(first.R, cz)
    z = (parts(first, j, message)[1] - uniform(G("mask-z", first.b["bid"], j, h, uk), Z_MOD, 1280)).astype(np.float64)
    for p in known:
        z += p.pad("pad-z", view3_of(p, values), j, hz, Z_MOD, 1280, [h]) + fraction(crt(p.share(cz)[:, :5]), Z_MOD)
    return centred(np.rint(z / 256).astype(np.int64), q).reshape(5, 256)


def bare_v(known, h, j, message):
    """v of attempt j, from the message of h in R2."""
    n = known[0].b["ses"]["live"].index(j)
    x = int(unpack(message[6 * n:6 * n + 6], V_MOD, 1)[0])
    for p in known:
        A = p.b["att"][j]
        x += int(p.pad("pad-v", p.b["ses"]["view2"], j, A["hv"], V_MOD, 1, [h])[0]) + int(crt(p.share(A["cv"])[:, 0, :1])[0]) * V_MOD // Q
    return (x % V_MOD + 128) // 256 % P4


def rows(bid, j, tilde, v, signers, n, build=EXACT, components=60):
    """The matrix B_n of attempt j at the report v, on the values of g_n."""
    return lock_rows(build.matrices(bid, j, tilde, v, signers)[n], components, lock_shape(signers)[1] * signers)


def term(B, g, n, delta):
    """2^11 times term n < 4 of the lock, or for n = 4 the term of a rejection."""
    M = P**(4 - n) if n < 4 else P
    return LOCK_MOD * ((B @ g) * (delta % M if n < 4 else 1) % M) / M


def ring_centred(x, M=LOCK_MOD):
    return (x + M / 2) % M - M / 2


def ternary(M, y):
    """Least squares, rounded to -1, 0 and 1."""
    M = M.astype(np.float64)
    return np.clip(np.rint(np.linalg.lstsq(M.T @ M, M.T @ y, rcond=None)[0]), -1, 1).astype(np.int64)


def likeness(x, g):
    """For a judge: the size of the correlation of a guess x with g. Chance gives about 0.03 for 960 values."""
    return abs(x @ g) / (np.linalg.norm(x) * np.linalg.norm(g))


def on_grid(B, y, keep=None):
    """y is near 2^11 (B g mod P) / P. Solves for g mod P on the values nearest to the grid. None unless g is ternary."""
    steps = y * P / LOCK_MOD
    order = np.argsort(np.abs(steps - np.rint(steps)), kind="stable")[:keep or B.shape[1] + 8]
    rank, agree, x = solve(B[order], np.rint(steps[order]).astype(np.int64), P)
    x = centred(x, P)
    return x if rank == B.shape[1] and agree and np.abs(x).max() <= 1 else None


def open_with(co, j, sent, v, report, known, rejected=False, build=EXACT):
    """The response that the coordinator reads from the sums, once it takes off the terms of the secrets that it knows."""
    lock, z = co.sums(j, sent)
    y, n = lock.astype(np.float64), len(co.S)
    for k, g in known.items():
        if k < 4 or rejected:
            y -= term(rows(co.bid, j, co.picked[j][2], report, n, k, build, len(g) // 16), g, k, v - report)
    return co.unmask(j, z, decode(np.rint(y).astype(np.int64) % LOCK_MOD, n))


def signature(co, j, z):
    """The last lines of Finish, on a response that the coordinator has read."""
    _, w1, tilde, c = co.picked[j]
    h = mldsa.high_bits((times_a(co.a_hat, z) - intt_q(ntt_q(c)[None] * ntt_q(co.t1 * 2**13) % q)) % q) != w1
    return mldsa.sig_encode(tilde, z, h.astype(np.int64)) if h.sum() <= 55 and np.abs(z).max() < 2**19 else None


class Judge:
    """Reads the secrets. look() is called before R3, while the parties hold their nonces."""

    def __init__(self, deal):
        self.s = deal.secret

    def look(self, parties, j):
        any_party = next(iter(parties.values()))
        a, c = any_party.b["block"][j // 7]["attempts"][j % 7], any_party.b["att"][j]["c"]
        v = block.v_of(a["Er"], c, block.u_of(a["x"], self.s["s"]), block.e_of(c), self.s["Gamma"])
        y = sum(p.b["att"][j]["y"] for p in parties.values()).reshape(5, 256)
        z = y + np.array([block.negmul(c, x) for x in self.s["s"][:5]])
        return dict(accepted=block.accepts(v, a["cell"]), z=z, v=v, cell=a["cell"])

    @staticmethod
    def same(co, j, seen, z):
        """Whether z is the true response of the attempt."""
        return not ((z - samplers.offset(co.picked[j][0]) - seen["z"]) % q).any()


def later_sessions(deal, parties, known, move, batches=2, label=b"later", build=EXACT):
    """New batches with no copy. The coordinator alone reports move(v) and strips the known terms. Gives the count of
    attempts that the true test rejects, and of those whose true response it read."""
    co, judge, rejected, read = Coordinator(deal.group), Judge(deal), 0, 0
    for n in range(batches):
        prepare(co, parties)
        v = run_to_R3(co, parties, range(7), label + bytes([n]))
        seen = {j: judge.look(parties, j) for j in v}
        report = {j: move(x) for j, x in v.items()}
        sent = each(parties, "R3", co.values(report))
        for j in v:
            if not seen[j]["accepted"]:
                tries = (open_with(co, j, sent, v[j], report[j], known, r, build) for r in (False, True))
                rejected, read = rejected + 1, read + any(judge.same(co, j, seen[j], z) for z in tries)
    return rejected, read


def top_moved(v):
    return with_digits(v, d3=digit(v, 3) + HALF)
