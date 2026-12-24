"""Plays for frazil_forms_inputs.py. A play reads messages and the state of corrupt parties, and the ideal part or an honest party only to judge or to wait for an event.
The plays on rows A2 and A5 to A7 start from a profile with the fault. A play that takes more, such as a second profile, a dealer of the adversary or pads of honest parties, says so where it stands."""
from _frazil_forms_sign import *

S0, s1, FOUR = (1, 2, 3), KEYS[0].s[:1280], dict(opts="4", sets=((1, 2, 3, 4), (2, 3, 4, 5)))
SPREAD = dict(opts="2", slots=(0, 7), how=dict(spread=True))


class Stock:
    """A world with its coordinator, and items that are made as they are needed."""

    def __init__(s, net, how=(), **more):
        s.W = World(net, Member, **more)
        s.c, s.how, s.n, s.three = Desk(s.W), dict(how), 0, s.W.C.form == 3

    def batch(s, a, k, coins, **more): return s.W.kid and s.c.batch((a, k * s.three or int(not a), coins), **dict(s.how, **more))

    def start(s, atts=None, n=1, S=S0, **more):
        """A list on these attempts, or on n new ones, with new kits and a new coin."""
        got = s.batch(0 if atts else n, len(atts) if atts else n, 1, **more)
        s.n += 1
        return got and s.c.start(b"m%d" % s.n, got[2][0], list(zip(atts or got[0], got[1] if s.three else [None] * 16)), S)

    def send(s, R, coin=None, **more): return R and s.c.step(R, len(R["pos"]), coin and coin(R), **more) and (not s.three or s.c.step(R, 0))

    def run(s, atts=None, n=1, S=S0, short=True, upto=1, **more):
        """Lists, sends all bodies and opens positions in order. Gives the run, or None."""
        R = s.start(atts, n, S, **more)
        if s.send(R):
            R["seen"] = [s.c.open(R, i, short) for i in range(upto)]
            return R

    def until(s, want, **more):
        for _ in range(40):
            R = s.run(**more)
            if not R or R["seen"] == want:
                return R
            s.c.close(R)

    def renew(s, *nonces, **more): return (lambda got: got and got[0])(s.batch(0, 1, 0, carry=nonces, **more))
    def x(s, a): return s.W.truth[s.c.rec[s.c.rec[a].get("carry", [a])[0] if a[2] >= s.c.rec[a]["counts"][0] else a]["lab"]]


# What a play has reached. Only these tests read the truth.
def is_key(v): return bool((centre(v % Q, Q) == s1).all())
def near(st, R, i=0): return R["z"].get(i) is not None and abs(R["z"][i] - st.W.C.d1 * st.x(R["pos"][i][0])["x"][:1280]).max() < 12 * st.W.C.d1
def released(st, R, i=0): return bool(R) and R["seen"][i] == 1 and near(st, R, i)
def left(st, R, z): return (z - st.W.C.d1 * st.x(R["pos"][0][0])["x"][:1280] - times(st.c.pick(R, 0)[3], s1)) / st.W.C.d1
def refused(st, R): return not st.x(R["pos"][0][0])["bits"][st.W.C.arc(st.W.C.walk(R["v"][0]))]
def some(n, once): return any(once() for _ in range(n))
bare = lambda st, R: R["z"][0] - st.c.pick(R, 0)[0]      # the response with no public part


def ghost(st, j):
    """A corrupt holder that is not named in a batch forms its points from its seeds and the replies. With no seed of the set-up they read as zero. The ideal batch gives these points here, and the public fields of a run and of an item are copied from an honest preparer."""
    W, p, end = st.W, st.W.p[j], st.c.end

    def joined(req, **k):
        run = dict(W.p[min(set(req["prep"]) - set(W.bad))].runs[req["rid"]])
        got = end(req, **k)
        for x in sum(got or [], []) if j not in req["prep"] else ():
            it = W.p[req["prep"][0]].items[x]
            p.items[x] = dict(it, **W.outputs(run).get(j, {}).get(x[1:], dict(bits=[0] * W.C.G)))
        return got
    st.c.end = joined


def two_sets(net, other=(1, 4, 5), first=S0, su=None, late=(), **more):
    """Two signer sets answer one attempt, which gives s1."""
    st = Stock(net, **more)
    st.c.strict = False
    if su:
        st.how["su"] = st.W.first
        [p.admitted.add(st.W.first) for p in st.W.p.values()]      # duty (S1) lets a caller admit a set-up of all holders
    if st.W.bad == (5,):
        ghost(st, 5)

    def once():
        R = st.until([1], S=first, short=False)
        how, st.how = st.how, dict(st.how, **dict(late))      # late names what the batch for the second list asks
        R2, st.how = R and st.run([R["pos"][0][0]], S=other, short=False), how
        return R2 and R2["seen"] == [1] and is_key(divide((R["core"][0][0] - R2["core"][0][0]) % Q, R["core"][0][1] - R2["core"][0][1]))
    return some(12, once)


def on_a_point(net, ring):
    """A lane or a slot lies at the point of a corrupt holder that does not prepare, and the key is stored."""
    W = World(net, Member, corrupt=(5,), **(dict(opts="2", slots=(0, 5)) if ring else dict(lanes=(5, 7))))
    key = W.kid and W.p[5].keys[W.kid]
    return key and (is_key(centre(key["ring"][1][:1280, 0], 2 ** W.C.n)) if ring else is_key(key["lanes"][0]))


def no_commit(net):
    """A key is stored, and no attempt gets all terms of Commit."""
    st = Stock(net, corrupt=(), roles="all")
    return st.W.kid and not any(st.batch(1, 1, 1) for _ in range(3)) and not net.refused


def lone_garbler(net):
    """Garblers are the parties that do not sign, here one cheater. Its accept seed opens a refused response."""
    st = Stock(net, N=4, row="2f", opts="1", roles="others", how=dict(S=(2, 3, 4)))

    def once():
        R = st.start(S=(2, 3, 4))
        if st.send(R):
            a, me = R["pos"][0][0], st.W.p[1]
            return st.c.open(R, 0, offer={1: me.rho(me.items[a], a, 1, 1, 1)}) == 1 and refused(st, R) and near(st, R)
    return some(12, once)


def other_arcs(net):
    """An honest run on row 2f, with the arcs of row 2, releases a response that the test refuses."""
    st = Stock(net, row="2f", corrupt=())
    return some(24, lambda: (lambda R: released(st, R) and refused(st, R))(st.run()))


def one_magnitude(net, told):
    """All places of a part share one magnitude, and the length of the response shows it."""
    st = Stock(net, **(dict(how=dict(circuit="shared")) if told else dict(circuit="shared")))
    st.W.p[1].quiet, seen, C = True, [], st.W.C
    for _ in range(10):
        R = st.until([1])
        if not R:
            return False
        honest = np.array([C.T1 - (1 in roles(st.W.pro, st.W.pro["prep"], None, i, C.T1)) for i in range(4)])[np.arange(1280) % 4]
        seen.append(round(sqrt(max(0, ((bare(st, R) ** 2 - honest * C.V1) / C.d1 ** 2).mean()))))
        if (abs(st.x(R["pos"][0][0])["x"][:1280]) != seen[-1]).any():
            return False
    return len(set(seen)) > 2


def paired(net):
    """Two slots read the same positions. The nonce drops out of differences of the response."""
    st = Stock(net, circuit="paired", **SPREAD)
    Rs = [st.until([1]) for _ in range(4)]
    gap = lambda z: np.concatenate([z[:256] - z[256:512], z[512:768] - z[768:1024]])
    return all(Rs) and np.concatenate([gap(bare(st, R)) for R in Rs]).var() < 2 * st.W.C.T1 * st.W.C.V1 + 2 * st.W.C.d1 ** 2


def past_cap(net, how):
    """More attempts get honest messages of Commit under one key than the cap of four allows. In "lists" the callers of the honest holders 4 and 5 hand them a second profile, with another list of preparers, and the cheater takes a copy of it."""
    three = dict(M=3, cap=4)
    st = Stock(net, **dict(restart=dict(cap=4), lists=dict(three, told={j: dict(prep=(1, 4, 5)) for j in (4, 5)}), sets=dict(three, opts="4", sets=((1, 2, 3), (1, 4, 5))), prep=dict(cap=4, corrupt=(5,)), renew=dict(cap=4, opts="F"))[how])
    W = st.W
    if how == "prep":      # each honest preparer joins four of five batches
        return all([st.batch(1, 1, 0, prep=P_) for P_ in ((1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5), W.pro["prep"])])
    got = st.batch(3, 1, 0)
    if not got or how == "renew":
        return got and st.renew(*got[0][:2])
    if how == "lists":
        W.kids[1], W.p[1].keys[W.kids[4]] = W.kids[4], dict(W.p[1].keys[W.kids[1]], pro=W.p[4].profile)
    [W.p[j].restart() for j in (2, 3, 4) if how == "restart"]
    return st.batch(3, 1, 0, **dict(restart={}, lists=dict(prep=(1, 4, 5)), sets=dict(su=how == "sets" and W.setup((1, 4, 5), admit=True)))[how])


def solve_mod(m, b, p):
    """x with m x = b modulo a small prime, or None if the rank is short."""
    w = np.concatenate([m, b], 1) % p
    for i in range(m.shape[1]):
        j = np.flatnonzero(w[i:, i])
        if not len(j):
            return None
        w[[i, i + j[0]]] = w[[i + j[0], i]]
        w[i] = w[i] * pow(int(w[i, i]), -1, p) % p
        col = w[:, i].copy()
        col[i] = 0
        w = (w - col[:, None] * w[i][None, :]) % p
    return w[:m.shape[1], m.shape[1]:]


def ranks(net):
    """Holders 2 to 5 take the ranks 1 to 4, beside the cheater 1. A response then shows c s1 modulo 5 in the lane 6 and modulo 6 in the lane 7."""
    st = Stock(net, opts="4", sets=((2, 3, 4, 5),))
    rows, sums, mine = [[], []], [[], []], st.W.p[1].keys[st.W.kid]["lanes"]
    for _ in range(3):
        R = st.until([1], S=(2, 3, 4), short=False)
        c = R["core"][0][1]
        for t, m in enumerate((5, 6)):
            y = (bare(st, R) + times_q(c, mine[t]) * pow(m, -1, Q)) % Q
            rows[t].append(rotations(c)[t::2])
            sums[t].append((-Q * np.rint(y * m / Q).astype(np.int64) % m)[t::2].reshape(5, 128).T)
    a, b = (solve_mod(np.concatenate(r), np.concatenate(x), p) for r, x, p in zip(rows, sums, (5, 3)))
    return a is not None and b is not None and is_key(centre((6 * a + 10 * b).T.ravel(), 15))


def known_seeds(net, how):
    """The adversary holds all seeds that the mask reads, and one response gives s1. In "degree" the holders have stored a set-up with f = 1 and their callers have admitted it,
    which needs a second profile with this f. In "dealt" the play reads all seeds of a further set-up, which stands for a dealer of the adversary."""
    st = Stock(net, **dict(family=dict(corrupt=(5,)), degree=dict(N=6, M=5, f=2, T=5, corrupt=(1, 2), opts="4", sets=((1, 2, 3, 4, 5),)), dealt=FOUR)[how])
    W = st.W
    su = st.how["su"] = W.su if how == "family" else W.setup(W.pro["sets"][0], 1, how == "degree")
    seeds = W.setups[su]["seeds"] if how == "dealt" else {U: k for j in W.bad for U, k in W.p[j].setups[su]["seeds"].items()}
    R = st.until([1], S=W.all[:W.pro["T"]])
    return R and is_key(divide((R["core"][0][0] - Seeds(seeds, None).src((st.c.rec[R["pos"][0][0]]["lab"], "mu"), 1280, Q)) % Q, R["core"][0][1]))


def short_set(net):
    """A batch names two signers, and lists with two and with three follow."""
    st = Stock(net, M=5, opts="1", how=dict(S=(1, 2)))
    return any(released(st, st.run(S=S)) for S in ((1, 2), S0) for _ in range(4))


def parts(net, alone):
    """What the replies for e_u show of u, in a batch that passes and signs."""
    st = Stock(net, **SPREAD)
    R = st.until([1])
    x, eu = st.x(R["pos"][0][0]), st.c.eu
    u = [KEYS[0].u(x["x"] * (x["where"] == t)) for t in (0, 1)]
    return released(st, R) and (len(eu) == 2 and ((eu[1] - u[1]) % 2 ** 17 == 0).all() if alone else ((eu[0] - sum(u)) % 2 == 0).all())


def wrong_slot(net, split=False, again=False, **more):
    """Commit reads places of the slot 7 at the slot 0. Beside the cheater 2 the nonce has the factor 0 there, so these places of a response are c s1, noise and a known value.
    With again set, this is a new attempt on the second nonce of a batch, in a request with no spread."""
    st = Stock(net, corrupt=(2,), **dict(SPREAD, **more))
    C, R = st.W.C, None
    for _ in range(20):
        R = st.run(st.renew(st.batch(2, 1, 0)[0][1], spread=False), short=False) if again else st.run(short=False, **(dict(tell={4: dict(spread=False)}) if split else {}))
        if not R or R["seen"] == [1]:
            break
    if not R:
        return False
    a = R["pos"][0][0]
    own = gmul(st.W.p[2].items[a]["x1"] * C.k1 % 2 ** C.n, gw((7,), 0, 2, C.n), C.n)[:, 0]
    return centre(bare(st, R) - np.rint(Q * own / 2 ** C.n).astype(np.int64), Q)[st.x(a)["where"][:1280] == 1].var() < C.T1 * C.V1 + 1.3 * C.d1 ** 2


def short_pads(net):
    """Pads over K lack four bits. On a false D the body of the signer 3, which is no keeper, opens, and its term for the cheater shows the verdict bit at the index that was told."""
    st, right = Stock(net), []
    c, me, top = st.c, st.W.p[1], lambda v: v >> 252
    for _ in range(16):
        R = st.start()
        c.step(R, 1)
        D, k = (R["D"][0] + PP // 40) % PP, me.items[R["pos"][0][1]]
        c.step(R, 0, [D]), c.open(R, 0)
        at3, j = Seeds(me.at(k).seeds, 3), st.W.C.first(D)
        term = lambda b: kmul(lagrange(3, S0, 0), at3.ksrc((k["lab"], "s", 1, 0), 1) ^ kmul(kmul(lagrange(1, (0, 1), 0, 3), k["bits"][j]) ^ kmul(lagrange(0, (0, 1), 0, 3), b), at3.ksrc((k["lab"], "s", 1, 1), 1)))
        fit = [b for b in (0, 1) if top(term(b)) == top(R["opened"][0][3][0][0])]
        right += [b for b in fit if len(fit) == 1 and b == st.W.truth[k["lab"]]["bits"][j]]
    return len(right) > 11 and len(set(right)) == 2


def short_covers(net):
    """Covers of rows lack four bits. With no cheater, the rows of a garbler show all verdict bits of the kit up to a flip."""
    st, right = Stock(net, row="2f", corrupt=()), 0
    for a in st.batch(4, 1, 0)[0]:
        for g in st.c.garblers(a):
            top, bits = [st.c.held[a]["rows"][i, g] >> 252 for i in range(st.W.C.G)], st.x(a)["bits"]
            right += len(set(bits)) == 2 and [int(x != top[0]) for x in top] == [b ^ bits[0] for b in bits]
    return right > 3


def other_set(net, kit):
    """Under option (1) a coin or a kit of one signer set serves a list of another, which shares only the cheater."""
    st = Stock(net, M=5, opts="1")
    c, C, S2 = st.c, st.W.C, (1, 4, 5)
    theta = lambda R: C.theta(st.x(R["pos"][0][0])["x"], times(c.pick(R, 0)[3], KEYS[0].s))

    def once():
        (a, k, x), (a2, k2, x2) = (sum(c.batch((1, 1, 1), S=S), []) for S in (S0, S2))
        R, R2 = c.start(b"a", x, [(a, k)], S0), c.start(b"b", x2 if kit else x, [(a2, k if kit else k2)], S2)
        if not kit:
            return st.send(R2) and c.open(R2, 0) == 1 and near(st, R2) and R2["true"] == R["true"]
        return R2 and c.step(R, 1) and c.step(R2, 1) and abs((((R["D"][0] - R2["D"][0]) % PP / PP + (theta(R) - theta(R2)) / C.L + .5) % 1 - .5) * C.L) < 2.0 ** -30
    return some(8, once)


def coins(net, how, row="3", opts="5", other=None):
    """A response on a coin that the coordinator picked, or that was known before the list.
    With other set, the old coin opened under another key on this set-up, or on another set-up that has the same seeds.
    In "again" the coin is picked and the keys of chains are those of an earlier list. In "new signer" the old coin serves a list with the signer 4, whose key was not summed before."""
    st = Stock(net, row=row, **(dict(FOUR, opts="45") if other == "set-up" else dict(opts=opts)))
    W, c, me, old = st.W, st.c, st.W.p[1], how in ("old", "told", "again", "new signer") and st.run()
    if other == "key":
        W.kid = W.key()
    if other == "set-up":
        su = st.how["su"] = W.setup(W.pro["sets"][0], admit=True)
        [x.setups[su].update(seeds=x.setups[W.su]["seeds"]) for x in [W] + [W.p[j] for j in W.pro["sets"][0]]]
    move = dict(spare=lambda k, n: [k[0] + (n % 256 << 256), k[1] + (n // 256 << 256)], both=lambda k, n: [k[0] ^ n, k[1] ^ n]).get(how, lambda k, n: [k[0] ^ n + 1, k[1]])
    grind = lambda R: next(k for n in range(1, 2 ** 16) for k in [move(R["true"], n)] if (c.pick(dict(R, kappa=k), 0) or [0, 0, b"\xff"])[2][0] < 16)

    def once():
        R = st.start(S=(1, 2, 4) if how == "new signer" else S0)
        if not st.send(R, (lambda R: old["true"]) if old and how != "again" else grind, **(dict(d1=old["d1"]) if how == "told" else {})):
            return False
        L, gap = me.lists[R["coin"]], R["kappa"][0] ^ R["true"][0]
        own = lambda l, t, o: me.kk(L, L["xi"][l][t], o, True)      # the sum of the pieces that the cheater holds
        xi = {l: dict(blind=x ^ R["xi"][1] ^ own(1, 0, 1), lone=me.kk(L, L["xi"][l][0], l, True, me.lone(L, l)), wire=kmul(x ^ own(l, 0, l) ^ kmul(gap, own(l, 1, None)), kinv(1 ^ gap)) ^ own(l, 0, l)).get(how, x) for l, x in R["xi"].items()}
        if how == "new signer":      # a guess from the piece that the keys of all owners share if they read one position
            xi = {2: old["xi"][2], 4: old["xi"][2] ^ own(2, 0, 2) ^ own(4, 0, 4)}
        c.chains(R, {**(old["xi"] if old and how != "new signer" else xi), 1: me.kk(L, L["xi"][1][0], 1, True, me.lone(L, 1))})
        return c.open(R, 0) == 1 and near(st, R) and R["kappa"] != R["true"]
    return some(10, once)


def thrice(net, how, row="3"):
    """One false coin is told in three lists. With no d1 in the label the three sums for an owner are xi + <lambda, kappa - kappa*> on one xi and one lambda, with known gaps. They fix xi. No cheater takes part."""
    st = Stock(net, row=row, corrupt=(), **(dict(FOUR, opts="45") if how == "set-up" else dict(opts="5")))
    W, c, S = st.W, st.c, (1, 2, 4) if how == "new signer" else S0
    old = how != "picked" and st.run()
    if how == "key":
        W.kid = W.key()
    if how == "set-up":
        st.how["su"] = W.setup(W.pro["sets"][0], admit=True)
    grind = lambda R: next(k for n in range(1, 2 ** 16) for k in [[R["true"][0] ^ n, R["true"][1]]] if (c.pick(dict(R, kappa=k), 0) or [0, 0, b"\xff"])[2][0] < 16)
    det = lambda m: ksum(kmul(m[0][a], kmul(m[1][b], m[2][3 - a - b])) for a in range(3) for b in range(3) if a != b)

    def once():
        Rs = [st.start(S=S)]
        k = old["true"] if old else grind(Rs[0])
        if not st.send(Rs[0], lambda _: k):
            return False
        for _ in range(4):      # a list closes if Pick finds nothing
            X = len(Rs) < 3 and st.start(S=S)
            Rs += [X] if st.send(X, lambda _: k) else []
        gaps = [[X["true"][i] ^ k[i] for i in (0, 1)] for X in Rs]
        if len(Rs) < 3:
            return False
        c.chains(Rs[0], {l: kmul(det([[X["xi"][l]] + g for X, g in zip(Rs, gaps)]), kinv(det([[1] + g for g in gaps]))) for l in S})
        return c.open(Rs[0], 0) == 1 and near(st, Rs[0]) and k != Rs[0]["true"]
    return some(10, once)


def split_coin(net, granted):
    """Two false replies on one d1, picked so that the hidden pieces of the blinds drop out of the sum of both honest terms. The play works if the keys of both honest chains show.
    With granted set, the sum of the two pads between the honest signers is taken off, as if their digests were equal. This is more than the coordinator can do."""
    st = Stock(net, row="2f", opts="5")
    W, c, me = st.W, st.c, st.W.p[1]
    hid = {j: weight((1,), j, 0, 0) for j in (2, 3)}      # the weight of the seed that the cheater lacks

    def once():
        R = st.start()
        L, t, total = me.lists[R["coin"]], int.from_bytes(W.rng.bytes(32), "little"), defaultdict(int)
        for j, other in ((2, 3), (3, 2)):
            reply = [R["true"][0] ^ kmul(t, kmul(lagrange(other, S0, 0), hid[other])), R["true"][1]]
            got = W.p[j].more(coin=R["coin"], reply=reply, count=1)
            if not got:
                return False
            at, lab, d = Seeds(me.at(L).seeds, j), view(W, L["su"], L["kid"], R["d1"], reply), H(R["d1"], reply, 1, [c.pick(dict(R, kappa=reply), 0)[2]])
            gap = [at.ksrc((L["lab"], i)) ^ kmul(hid[j], R["true"][i] ^ me.kk(L, (L["lab"], i), None, True)) ^ reply[i] for i in (0, 1)]
            for l in (2, 3):
                x = places(W, lab, l)
                known = kmul(lagrange(j, S0, 0), at.ksrc(x[0], l) ^ kmul(at.ksrc(x[1]), gap[0]) ^ kmul(at.ksrc(x[2]), gap[1]))
                total[l] ^= got["xi"][l] ^ known ^ me.pad(L, (j,), ("xi", d, 0, l)) ^ (W.p[j].pad(L, (other,), ("xi", d, 0, l)) if granted else 0) ^ (me.kk(L, x[0], l, True) if l == j else 0)
        return all(total[l] == W.p[l].kk(L, W.p[l].lists[R["coin"]]["xi"][l][0], l, True) for l in (2, 3))
    return some(6, once)


def masked_twice(net, mixed):
    """Under option (4) the cheater 5 is no holder of the set-up of a kit. The kit is masked in two lists that share only 5, and the point of the mask that 5 lacks has the weight 1 in both.
    With mixed set, attempt and coin of each list lie on a set-up that holds its signers, and the two sums show the difference of two log-ratios.
    If not, all items lie on the set-up of the kit, which lies on the run of all five holders. The two sums then fix an integer sum on Gamma, in three tries of four or more."""
    st = Stock(net, corrupt=(5,), opts="4", sets=((1, 2, 3, 4), (1, 2, 3, 5), (1, 3, 4, 5)))
    W, c, C = st.W, st.c, st.W.C
    ghost(st, 5)
    su = [W.setup(x, admit=True) for x in W.pro["sets"][2:0:-1]] if mixed else [W.su, W.su]
    [W.p[j].setups[W.su].update(pair=W.p[j].setups[W.first]["pair"]) for j in W.pro["sets"][0] if not mixed]
    theta = lambda R: C.theta(st.x(R["pos"][0][0])["x"], times(c.pick(R, 0)[3], KEYS[0].s))
    off, sums = lambda v: abs((v + .5) % 1 - .5), np.arange(-2 ** 21, 2 ** 21)

    def once():
        k = c.batch((0, 1, 0), su=W.su)[1][0]
        (a, x), (a2, x2) = (sum(c.batch((1, 0, 1), su=s), []) for s in su)
        R, R2 = c.start(b"a", x, [(a, k)], (1, 4, 5)), c.start(b"b", x2, [(a2, k)], (2, 3, 5))
        if not (R and R2 and c.step(R, 1) and c.step(R2, 1)):
            return False
        d = (R["D"][0] - R2["D"][0]) % PP
        if mixed:
            return off(d / PP + (theta(R) - theta(R2)) / C.L) * C.L < 2.0 ** -30
        t = 12 * 2 ** C.n      # this factor takes the scaled pieces of u off, up to their rounding: their weights are 5/1 to 5/4
        return sums[off(t * d % PP / PP - sums * (t * C.g % PP / PP)).argmin()] == (c.pick(R, 0)[4] - c.pick(R2, 0)[4]) @ KEYS[0].gam != 0
    return sum(bool(once()) for _ in range(4)) > 2


def one_run(net):
    """Two set-ups on one run of pair keys. The terms of an honest signer in two lists lose their pads. The judge reads these pads at the signer."""
    st = Stock(net, **FOUR)
    W, p = st.W, st.W.p[2]
    su, got = W.setup(W.pro["sets"][0], admit=True), []
    [W.p[j].setups[su].update(pair=W.p[j].setups[W.su]["pair"]) for j in W.pro["sets"][0]]
    for x in (W.su, su):
        L = p.lists[st.start(su=x)["coin"]]
        got.append(p.pad(L, (2, 3), ("coin", L["d1"], 0, 0)))
    return got[0] == got[1]


def averaged(net, pads):
    """Thirty-two commitments on one nonce take the noise off a response."""
    st = Stock(net, opts="F")
    c, me = st.c, st.W.p[1]
    me.quiet = True

    def once():
        a = st.batch(1, 1, 0)[0]
        atts = a + [st.renew(*a)[0] for _ in range(32)]
        R = st.run(atts[-1:])
        if not released(st, R):
            return False
        if not pads:
            return left(st, R, bare(st, R) + sum(centre(c.held[x]["e"] - c.held[atts[-1]]["e"], Q) for x in atts) / len(atts)).std() < 0.5
        at = slice(2, None, 4)      # the panel (1, 3, 4): a term is the noise less L mu(j), and L mu(j) is 4 mu - 6 mu(1) at 3, and 4 mu(1) - 3 mu at 4
        mix = lambda x: 3 * c.held[x]["sent"][3]["x1"][at] + 4 * c.held[x]["sent"][4]["x1"][at] - 2 * me.vec(me.items[x], (me.items[x]["lab"], "mu"), 1280, Q)[at]
        return (left(st, R, bare(st, R))[at] - sum(centre(mix(atts[-1]) - mix(x), Q) for x in atts) / len(atts) * 7 / 25 / st.W.C.d1).std() < 0.5
    return some(5, once)


def same_commitment(net):
    """The coordinator lists a nonce, reads the challenge from the coin, and renews the nonce until the hash of the challenge suits it. The response then fits the first commitment, by public values."""
    st = Stock(net, opts="F")
    c, K = st.c, KEYS[0]

    def once():
        a = st.batch(1, 1, 0)[0]
        first = c.held[a[0]]["w"]
        c.close(st.start(a))
        for _ in range(64):
            R = st.start(st.renew(*a))
            pick = c.pick(R, 0)
            if pick and pick[2][0] < 16:
                opened = st.send(R) and c.open(R, 0) == 1 and near(st, R)
                return opened and abs(centre(K.A.times(bare(st, R)) - times_q(pick[3], K.t) - first * Q // 2 ** 14, Q)).max() < 40 * st.W.C.d2
            c.close(R)
    return some(6, once)


def two_tests(net, how):
    """One nonce is tested twice: a response comes from a nonce with another response, or whose verdict has shown."""
    st = Stock(net, opts="F")
    c = st.c

    def once():
        if how in ("closed", "open", "kept", "behind"):
            R = st.until([1], n=2) if how == "behind" else st.run()
            a = R["pos"][how == "behind"][0]
            c.show(R, 0) if how == "behind" else how != "open" and c.close(R)
            again = st.renew(a)
            return again and released(st, st.run(again)) and (how != "behind" or c.open(R, 1) == 1 and near(st, R, 1))
        a = st.batch(1, 1, 0)[0]
        if how == "side":
            reqs = [c.ask((0, 1, 0), carry=tuple(a)) for _ in range(2)]
            both = [(lambda got: got and got[0])(r and c.end(r)) for r in reqs]
        elif how == "failed":
            both = [c.end(c.ask((0, 1, 0), carry=tuple(a)), fail=True) or a, st.renew(*a)]
        else:
            both = [a, st.renew(*a)] if how == "old" else [[x] for x in st.renew(*a, *a) or [None]]
        return all(x and x[0] and released(st, st.run(x)) for x in both)
    return some(12, once)
