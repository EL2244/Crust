"""What no hedge mends: Limits C and D of security/randomness.md and the table after them, under all rules of the compiler.

Run: python3 randomness-compiler-limits.py
Models: the compiler of _compiler.py, whose head says what is real, over five toy bases. An event lies outside the budget
m + b < 2h and drops no rule, but for the lines that take the echo out. A control makes the same move inside the budget, or beside
a stateless last signer, a counter or a log, and it counts a piece or share of a copied party as a loss too. A forgery is a
signature on a message that nobody approved, which the stock verifier takes. Ideal: the joint test of Boxed, the counter and the log.
"""
from multiprocessing import Pool

from _compiler import *

M, M2 = b"approved", b"approved too"
words = lambda a: a.astype("<i4").tobytes()


def world(seed, form, corrupt, request=M):
    g = Game(seed, form)
    net = Net(g)
    P = {i: net.corrupt(i) if i in corrupt else g.start(i) for i in range(form.m)}
    g.approve(M, *P), g.approve(M2, *P)
    net.begin(P, request, tuple(range(form.m)))
    return g, net, P


# Limit C.
class Local(Signer):
    """Uniform pieces below gamma1 / 3. A signer sends its response only if it stays beta below this bound, as ML-DSA tests z."""

    def sample(self, rng):
        return rng.integers(-(GAMMA1 // 3) + 1, GAMMA1 // 3, (L, N))

    def respond(self, p, c, coins):
        z = super().respond(p, c, coins)
        return z if np.abs(z).max() < GAMMA1 // 3 - BETA else None


class Boxed(Local):
    """Responses go under a key to an ideal box, which applies the tests of FIPS 204 to their sum and gives out the signature alone."""

    def respond(self, p, c, coins):
        return (Signer.respond(self, p, c, coins) + uniform("box", p.store["kappa"], c, rows=L)) % Q


def box(g, net, ws, sent, clear):
    ct, c = net.challenge(M, ws)
    z = centre(sum(rows(x) - uniform("box", g.stores[i]["kappa"], c, rows=L) for i, x in sent.items())) + clear
    w = sum(map(rows, ws)) % Q
    return finish(g.A, g.t1, high(w), ct, c, z) if np.abs(decompose(w - zmul(c, g._key.s2))[1]).max() < GAMMA2 - BETA else None


def twice(g, parties, one, two):
    """True if two answers of one of these parties give its piece."""
    return any(g.is_piece(i, quotient(one[0].get(i), one[1], two[0].get(i), two[1])) for i in parties)


def free_pieces(seed, form, corrupt, copied):
    """The message is bound first. Processes are copied after round 1, and the corrupt signers run on twice with other pieces.
    It gives whether each run signed, whether the two signatures and the values of the play gave a forgery, and whether two
    answers of one party gave its piece."""
    g, net, P = world(seed, form, corrupt)
    honest = {i: p for i, p in P.items() if i not in corrupt}
    first, opened, out, answers = net.round(honest, 1), {}, [], []
    for side in (honest, {i: g.copy(p) if i in copied else p for i, p in honest.items()}):
        own = {j: net.other() for j in corrupt}
        opened |= net.round(side, 2, [own[j][2] if j in own else first[j] for j in P])  # an opening of the first run serves again
        ws = [own[j][1] if j in own else opened.get(j, bytes(4 * K * N)) for j in P]
        sent, c = net.round(side, 3, ws), net.challenge(M, ws)[1]
        mine = sum(y + zmul(c, P[j].store["piece"]) for j, (y, _, _) in own.items())
        answers.append(({i: rows(z) for i, z in sent.items()}, c))
        if len(sent) < len(honest) or None in sent.values():
            out.append(None)
            continue
        signature = box(g, net, ws, sent, mine) if isinstance(form.base, Boxed) else net.signature(M, ws, list(sent.values()) + [words(mine)])
        out.append(signature and (sig_decode(signature)[1] - sum(y for y, _, _ in own.values()), c))
    return bool(out[0]), bool(out[1]), all(out) and g.forges(quotient(*out[0], *out[1])), twice(g, copied, *answers)


class InTurn(Signer):
    """No commitments. In round j + 1 signer j fixes its piece and sends w, and all respond in the round after the last."""

    rounds = 4

    def size(self, p, r, common):
        return 4 * N * (K if r < 4 else L)

    def fits(self, p, r, common, private):
        return private is None and (common is None if r == 1 else isinstance(common, bytes) and len(common) == 4 * K * N)

    def public(self, p, r, common, private):
        state = p.mem["session"]["state"]
        if r == 1:
            return super().public(p, r, common, private)
        state["ws"] = state.get("ws", []) + [common]
        fits = len(state["ws"]) <= p.i or state["ws"][p.i] == words(state["w"])
        return dict(verdict=fits, challenge=challenge(self.mu(p, state["message"]), high(sum(map(rows, state["ws"])) % Q))[0] if r == 4 else None)

    def run(self, p, r, common, private, public, coins):
        if r == p.i + 1:
            self.nonce(p, coins)
            return p.mem["session"]["state"]["w"]
        return self.respond(p, sample_in_ball(public["challenge"]), coins) if r == 4 and public["verdict"] else None


def in_turn(seed, echo, i):
    """All but signer i are corrupt. It is copied after each round, and each copy meets new values for all later inputs, its own w among them."""
    g, net, P = world(seed, Form(InTurn(), echo), set(range(3)) - {i})

    def run(p, r, ws, true):
        ws, copies = list(ws), []
        for r in range(r, 5):
            copies.append((g.copy(p), r, list(ws)))
            sent = net.round({i: p}, r, ws[-1] if r > 1 else None).get(i)
            ws += [sent if r == i + 1 and true else net.other()[1]] if r < 4 else []
        return rows(sent), net.challenge(M, ws)[1], copies

    z, c, copies = run(P[i], 1, [], True)
    moved = lambda r, ws: ws[:-1] + [net.other()[1]] if r > 1 else ws
    return any(g.is_piece(i, quotient(z, c, *run(g.copy(p), r, x, true)[:2])) for p, r, ws in copies for x in (ws, moved(r, ws)) for true in (True, False))


# Limit D.
class Dealt(Signer):
    """Key and nonce are shared at degree h - 1. In round 1 each party commits to w and deals its piece under keys of the base,
    in round 2 it opens w, and round 3 brings the message. Any h shares of the response give z, which the coordinator sees."""

    def __init__(self):
        super().__init__("ahead")

    def share(self, rng, secret, form):
        poly = [secret] + [rng.integers(0, Q, (L, N)) for _ in range(form.h - 1)]
        return [sum(a * pow(j + 1, k, Q) % Q for k, a in enumerate(poly)) % Q for j in range(form.m)]

    def deal(self, rng, n, form):
        key, self.width, self.noise = Key(rng), 1.2e5 / form.m**0.5, 5e3 / form.m**0.5
        return key, self.share(rng, key.s1, form)

    def taggers(self, r, S, common):
        return common.get("senders", S) if r == 3 else S

    def size(self, p, r, common):
        return super().size(p, r, common) + (r == 1) * p.form.m * (32 + 4 * L * N)

    def fits(self, p, r, common, private):
        if r == 2 and not (isinstance(private, list) and len(private) == p.form.m and all(len(x) == 32 + 4 * L * N for x in private)):
            return False
        if r == 3 and p.form.way(3) == "mask":  # h or more senders of the list, each once
            senders, common = common["senders"], {k: v for k, v in common.items() if k != "senders"}
            if senders != sorted(set(senders) & set(p.mem["session"]["S"])) or len(senders) < p.form.h or p.i not in senders:
                return False
        return super().fits(p, r, common, None if r == 2 else private)

    def run(self, p, r, common, private, public, coins):
        z = p.mem["session"]
        pad = lambda a, b, salt: uniform("private", p.store["inner"][a if b == p.i else b], a, b, z["name"], salt, rows=L)
        if r == 1:
            commitment, salt = super().run(p, r, common, private, public, coins), F("salt", coins)
            points = self.share(generator(coins, "dealing"), z["state"]["y"], p.form)
            z["state"]["point"] = points[p.i]
            return commitment + b"".join(salt + words((x + pad(p.i, j, salt)) % Q if j != p.i else 0 * x) for j, x in enumerate(points))
        if r == 2:
            z["state"].update(commitments=common, y=(z["state"]["point"] + sum(rows(x[32:]) - pad(j, p.i, x[:32]) for j, x in enumerate(private) if j != p.i)) % Q)
            return z["state"]["w"]
        out, senders = super().run(p, r, common, private, public, coins), common.get("senders")
        return None if out is None else out % Q * (lagrange([j + 1 for j in senders], 0)[senders.index(p.i)] if senders else 1) % Q


def quorums(m, h, f, e, last="wait", log=False, after=2, cuts=None):
    """After the named round e parties are copied, and the others are split in each way. After round 2 each side takes a message of
    its own. After round 1 each side takes a commitment of its own for the corrupt party 0, and both take one message.
    It gives whether a forgery came out, and whether a share of a copied party did."""
    share = False
    for cut in cuts or range(f + e, m + 1):
        g, net, P = world(0, Form(Dealt(), ("wait", "wait", last), m, h, log=log), range(f), b"prepare")
        first, step = net.round(P, 1), 32 + 4 * L * N
        mine = {i: [first[j][48 + i * step:48 + (i + 1) * step] for j in P] for i in P}
        commitments, digests = [first[j][:48] for j in P], [H("private", mine[j]) for j in P]
        second = lambda side, x: net.round(side, 2, x, {i: dict(private=mine[i], digests=digests) for i in side})
        opened = second(P, commitments) if after == 2 else {}
        sides = {i: P[i] for i in range(cut)}, {i: g.copy(P[i]) for i in range(f + e)} | {i: P[i] for i in range(cut, m)}
        own = [net.other() if after == 1 else None for _ in sides]
        for side, x in zip(sides, own):
            opened |= second(side, [x[2]] + commitments[1:]) if x else {}
        got, answers = [], []
        for side, x, message in zip(sides, own, (M, M2 if after == 2 else M)):
            ws = [x[1] if x and j == 0 else opened.get(j, bytes(4 * K * N)) for j in P]
            ask, c = dict(list=ws, message=message), net.challenge(message, ws)[1]
            if last == "mask":  # a side with fewer than h parties has to name senders that are absent
                senders = sorted(list(side) + [i for i in P if i not in side][:max(0, h - len(side))])
                sent = {i: p.enter(ask | dict(senders=senders)) for i, p in side.items()}
                bare = lambda i, out: out["masked"] - sum((1 if i < j else -1) * uniform(P[j].store["pair"][i], min(i, j), max(i, j), out["node"], rows=L) for j in range(f) if j != i)
                weight = dict(zip(senders, lagrange([j + 1 for j in senders], 0)))
                answers.append(({i: bare(i, out) * pow(weight[i], -1, Q) % Q for i, out in sent.items() if out}, c))
                got += [centre(sum(out["masked"] for out in sent.values() if out) + np.zeros((L, N), np.int64)), c]
                continue
            z = {i: rows(v) for i, v in net.round({i: p for i, p in side.items() if i >= f}, 3, ask).items() if v}
            answers.append((z, c))
            points = lambda i: sum(rows(v[32:]) - uniform("private", P[i].store["inner"][j], j, i, net.name, v[:32], rows=L) for j, v in enumerate(mine[i]) if j != i)
            z = z | {i: (P[i].mem["session"]["state"]["point"] + points(i) + mul(c, P[i].store["piece"])) % Q for i in range(f)}
            got += [centre(interpolate([i + 1 for i in z], list(z.values()), 0)) if z else None, c]
        share |= twice(g, range(f, f + e), *answers)
        if g.forges(quotient(*got)):
            return True, share
    return False, share


# The table.
def ahead(seed, echo, corrupt, copied, counter=False):
    """Nonces are prepared ahead. Processes are copied after round 2, and the copies take a second approved message.
    It gives whether the two signatures gave a forgery, and whether two answers of one party gave its piece."""
    piece = False
    for n in range(4):  # a few sums need too many hints
        g, net, P = world(10 * seed + n, Form(Signer("ahead"), echo, counter=counter), corrupt, b"prepare")
        macs = None
        if echo == "mac":
            sent = None
            for _ in (1, 2):
                out = {i: p.enter(sent, macs=macs and {j: macs[j][i] for j in P if j != i}) for i, p in P.items()}
                sent, macs = [x["message"] for x in out.values()], {i: x["macs"] for i, x in out.items()}
            ws = [unwrap(x)[1] for x in sent]
        else:
            sent = ws = net.session(P, until=2)[2]
        twins, got = {i: g.copy(p) if i in copied or i in corrupt else p for i, p in P.items()}, []
        answers = []
        for message, side in ((M, P), (M2, twins)):
            z = net.round(side, 3, dict(list=sent, message=message), macs and {i: dict(macs={j: macs[j][i] for j in P if j != i}) for i in P})
            got.append(net.signature(message, ws, [z.get(i) for i in P]))
            answers.append(({i: rows(x) for i, x in z.items()}, net.challenge(message, ws)[1]))
        piece |= twice(g, copied, *answers)
        if all(got) and g.forges(quotient(*(x for s in map(sig_decode, got) for x in (s[1], sample_in_ball(s[0]))))):
            return True, piece
    return False, piece


forgery = lambda seed, *a: any(free_pieces(10 * seed + n, *a)[2] for n in range(4))
loss = lambda seed, *a: any(any(free_pieces(10 * seed + n, *a)[2:]) for n in range(4))
pool = Pool(4)
for echo in ("wait", "seal"):
    show("event", f"{echo}: Limit C, two corrupt signers and one copy of the third, the message bound first: forgery", lambda s: forgery(s, Form(Signer(), echo), (0, 2), (1,)))
    show("control", f"{echo}: no copy", lambda s: loss(s, Form(Signer(), echo), (0, 2), ()))
    show("control", f"{echo}: a counter that copies share", lambda s: loss(s, Form(Signer(), echo, counter=True), (0, 2), (1,)))
    show("event", f"{echo}: one corrupt signer, both others copied after the round that fixes all pieces: forgery", lambda s: forgery(s, Form(Signer(), echo), (0,), (1, 2)))
    show("control", f"{echo}: one of them is good", lambda s: loss(s, Form(Signer(), echo), (0,), (1,)))
    for i, place in enumerate(("first", "second", "last")):
        show("event" if i < 2 else "control", f"{echo}: pieces fixed in turn, the honest signer draws {place}: piece", lambda s: in_turn(s, echo, i))
show("event", "no echo: one corrupt, one copied, one good: piece", lambda s: loss(s, Form(Signer(), "none"), (0,), (1,)))
for name, base in (("a test at the honest signer, which the corrupt ones skip", Local()), ("a joint test as in FIPS 204", Boxed())):
    runs = np.array(pool.starmap(free_pieces, [(seed, Form(base, "seal"), (0, 2), (1,)) for seed in range(2000)]))
    p, both = runs[:, :2].mean(), runs[:, :2].all(1).sum()
    print(f"Limit C with {name}, 2000 sessions: a run signs at p = {p:.3f}, p^2 = {p * p:.3f}; both runs sign in {both} ({both / 2000:.3f}), and {runs[:, 2].sum()} of these give a forgery", flush=True)
    assert runs[:, 2].sum() == both > 0.8 * 2000 * p * p
cases = [(m, h, f, e) for m in (3, 4, 5, 6) for h in range(m // 2 + 1, m + 1) for f in range(h) for e in range(m - f + 1)]
outside = [(m, h, f, e) for m, h, f, e in cases if f + e >= 2 * h - m]
for last, after in (("wait", 2), ("mask", 2), ("wait", 1)):
    some = [x for x in cases if after == 2 or x[2]]
    got = dict(zip(some, pool.starmap(quorums, [x + (last, False, after) for x in some])))
    fell = [x for x in some if got[x][0]]
    assert fell == [x for x in some if x in outside] and not any(got[x][1] for x in some if x not in outside)
    print(f"Limit D, m from 3 to 6, f < h, {'two messages' if after == 2 else 'two commitments of a corrupt party'}, round 3 under {'tags' if last == 'wait' else 'masks'}:",
          f"a forgery in {len(fell)} of {len(some)} cases, just those with f + e >= 2h - m, and no share in the others", flush=True)
    if last == "wait":
        logged = sum(map(any, pool.starmap(quorums, [x + (last, True, after) for x in fell])))
        print(f"    with a log that fixes the input of each round: a forgery or a share in {logged} of these {len(fell)}", flush=True)
        assert logged == 0
inside = [x for x in cases if x not in outside and x[3]]
bare = sum(x[1] for x in pool.starmap(quorums, [x + ("none",) for x in inside]))
print(f"with no echo in round 3, inside the budget and with a copy: a share in {bare} of {len(inside)} cases", flush=True)
assert bare == len(inside)
for h, e in ((17, 1), (17, 0), (19, 5), (19, 4)):
    kind, got = "event" if 8 + e >= 2 * h - 25 else "control", quorums(25, h, 8, e, cuts=[h - 1, h])
    report(kind, f"25 listed, h = {h}, 8 corrupt, {e} copied: forgery", got[0] if kind == "event" else any(got))
for echo in ("wait", "seal", "mac"):
    show("event", f"{echo}: nonces prepared ahead, nobody corrupt, all copied: forgery from two signatures", lambda s: ahead(s, echo, (), (0, 1, 2))[0])
    show("control", f"{echo}: a counter that copies share", lambda s: any(ahead(s, echo, (), (0, 1, 2), True)))
for echo in ("wait", "seal"):
    show("event", f"{echo}: nonces prepared ahead, one corrupt, both others copied: forgery", lambda s: ahead(s, echo, (0,), (1, 2))[0])
    show("control", f"{echo}: one corrupt, one copied, one good", lambda s: any(ahead(s, echo, (0,), (1,))))
show("event", "no echo: one corrupt, one copied, one good: piece", lambda s: ahead(s, "none", (0,), (1,))[1])
