"""The late-binding form of Pingo, as parties that take messages and make the tests of Tables A and B (proofs/pingo-adaptive.md).

Run: python3 late_pingo_inputs.py   (about four minutes)

Keys, nonces, veils, masks, the relation, the folding and locks have their true sizes. The KEM, the identity keys and the engine are ideal, SHAKE256 stands for all
hashes, and floats for the integer programs. Tests with no name always run, and each named rule is dropped in turn, some of the base among them. A fall hands the state of a signer to
the coordinator. In plays all coins lie 800 units inside the window.
"""
import sys

from _adaptive import slack
from _inputs_kit import controls
from _late_pingo_lead import *
from _shared_lack import CHANCE, high, low, totals

STOCK, RAMP5, COVER, WIDE, FIVE, bad, signed = ("stock", 5, 5, 3), ("ramp", 5, 7, 5), ("covering", 7, 10, 7), ("ramp", 9, 13, 7), (1, 2, 3, 4, 5), [], []
NINE, named = (1, 2, 4, 5, 7, 8, 10, 12, 13), []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def lead_of(net, line, corrupt=(), **more):
    net.coin = 800
    return Lead(net, made(line), FIVE, corrupt, **more)


def honest(line, S, count, again=False, **change):
    def run(net):
        key, done, v = made(line, **change), 0, Verifier(net, "v")
        v.take(description=key[0], kid=H("id", key[2]), record=key[2], certificate=key[3])
        for _ in range(count):
            lead = Lead(net, key, S, again=again)
            sig = lead.pool(12, 5) and lead.sign()
            done += bool(sig and v.verify(signature=sig, pair=PAIR) and not v.verify(signature=sig, pair=OTHER))
        signed.append(done)
        return done == count and not net.refused
    return run


# Table A
def whole(out): return sum({u: p for r in out[1] for u, p in zip(*r.drawn)}.values())
def spoiled(net, out): return bool(out) and Verifier(net, "v").take(description=out[0], kid=out[1][0].kid, record=out[2], certificate=out[3]) and (image(out[1][0].A, whole(out)) != unpack(out[2][-4416:], 23)).mean() > 0.9


def solved(net):
    """No party is corrupt. Each open image of a covering is solved for its piece, and the sum signs."""
    out = born(net, COVER, opening="open")
    if not out:
        return False
    lead, at, key = Lead(net, (out[0], None, *out[2:])), {}, np.zeros(N1 + N2, np.int64)
    first = [image(lead.A, np.eye(1, N1 + N2, 256 * j, dtype=np.int64)[0]).reshape(6, 256) for j in range(5)]
    A = np.array([np.concatenate([-p[:, 256 - e:], p[:, :256 - e]], axis=1).ravel() % Q for p in first for e in range(256)]).T
    for u, c in lead.pieces():
        at[c] = at.get(c, -1) + 1
        img, on = out[1][0].images[c - 1][at[c]], np.flatnonzero((places(10, 7) == mask_of(u)).any(axis=1))
        one, rows = on[on < N1], np.setdiff1d(np.arange(N2), on[on >= N1] - N1)[:(on < N1).sum()]
        m = np.column_stack([A[np.ix_(rows, one)], img[rows]])
        for e in range(len(one)):
            r = e + np.flatnonzero(m[e:, e])[0]
            m[[e, r]] = m[[r, e]]
            m[e] = m[e] * pow(int(m[e, e]), -1, Q) % Q
            m = np.where(np.arange(len(m))[:, None] == e, m, (m - m[:, e:e + 1] * m[e]) % Q)
        key[one] += ml.centred(m[:, -1])
    key[N1:] = ml.centred((lead.t - image(lead.A, key)) % Q)
    return abs(key).max() < 100 and lead.signs(key)


def bare(line, corrupt, h):
    """The image of the pieces that an honest party carries shows. The cheaters try the opened value, also less their masks, the image of the carried pieces that they hold, and t less the others that they hold."""
    def play(net):
        d, runs, rec, _ = born(net, line, corrupt)
        one, held = runs[corrupt[0] - 1], {u: p for c in corrupt for u, p in zip(*runs[c - 1].drawn)}
        seen, known = one.images[h - 1][0], sum(runs[c - 1].mask(h, c) for c in corrupt)
        own, rest = (image(one.A, sum([held[u] for u, c in one.pieces() if u in held and (c == h) == x], np.zeros(N1 + N2, np.int64)) % Q) for x in (True, False))
        return runs[h - 1].bare.any() and any((x % Q == runs[h - 1].bare).all() for x in (seen, seen - known, own, unpack(rec[-4416:], 23) - rest))
    return play


def lack(d):
    """The lack per attempt in the static proof, where the rows keep about 2^-74."""
    (_, _, f, _, a, _, _, b), top = (ROWS[d["line"]][i] for i in (0, 1, 3, 2, 4, 5, 6, 7)), d["level"] / 100
    return max(high(u, top) + low(v, top, d["chain"]) for u, v in totals(a, f, b / 10**4, margin(b / 10**4)))


def paired(line, level, chain, run=True):
    def play(net):
        if run:
            out = born(net, line, (1, 3), level=level, chain=chain)
            return bool(out) and lack(out[0]) > 2.0**-65
        d = describe(line, [enrol(net) for _ in range(line[2])], level=level, chain=chain)
        return Run(net, 1, dict(public=d["keys"][0])).one(description=d) is not None and lack(d) > 2.0**-65
    return play


# Table B: the set, the list and the approval
def repeated(net):
    """S names party 5 three times, so that 4 and 5 hold all set seeds. Party 1 alone approves, and the cheaters take lock and masks off its response."""
    net.coin, key, S = 800, made(STOCK), (1, 4, 5, 5, 5)
    lead = Lead(net, key, (1, 4, 5), (4, 5))
    lead.S, (one, four, five) = S, lead.who.values()
    each = lambda f: (lambda got: [got[i] for i in S])({i: f(p) for i, p in lead.who.items()})
    strings = each(lambda p: p.join(kid=lead.kid, S=S, count=1, size=4))
    if None in strings:
        return False
    lead.pid, entries = each(lambda p: p.start(strings=strings))[0], each(lambda p: p.roots())
    points = each(lambda p: p.toss(entries=entries))
    each(lambda p: p.ready(coefficients=through([(1, points[0]), (2, points[1]), (5, points[4])])))
    one.echo(tags=[lead.who[l].tag(one.tr, l, 1) for l in S[1:]])
    four.at, five.at, lead.sizes, lead.turns, lead.tr, lead.coins = "ready", "ready", one.sizes, one.turns, one.tr, one.coins
    lead.approve(PAIR), lead.commits(0)
    ct, reply = lead.ct(0, PAIR), each(lambda p: lead.ask(0, p.i, PAIR))[0][1]
    sd = [lead.strip(0, 1, reply, ct, lambda j: lead.who[j].gate(ct, j, 1)), four.last["sd"], five.last["sd"]]
    scores = [p.score(block=0, strings=sd) for p in (one, four, five)]
    k = next(k for k, x in enumerate(one.last["pick"]) if x)
    four.last["o"][k] = (window(lead.d)[0] + 100 - lead.coins[0, k] - scores[0][k] - scores[2][k]) % 2**13
    (offset, w1, ctilde, c), listed = one.last["pick"][k], [p.last["o"][k] for p in (one, four, five)]
    proofs = [p.prove(block=0, k=k, scores=listed) for p in (one, four, five)]
    sent, vw = one.answer(block=0, k=k, ctilde=ctilde, scores=listed, proofs=proofs), H("view", ct, k, ctilde, listed, proofs)
    xi = sp.lock_key(View(S, 2, {U: five.sigma([p for r, p in enumerate(S, 1) if r not in U]) for U in combinations(range(2, 6), 2)}, {}), 1, vw)
    z = unpack(sent[1], 23) - lead.lock(vw, 1, int(xi)) - sum(vec("mask", p.view.pair[1], vw) - p.last["y"][k][:N1] - ml.times(c, p.part[1, 4, 5]["share"]) for p in (four, five))
    sig = st.combine(PS, lead.A, lead.t1, w1, ctilde, c, (offset + z) % Q)
    return sig and ml.stock_verify(PS, lead.pk, *PAIR, sig)


def other_kappa(line, j):
    """All are shown a list in which the masked kappa of j is lower by a public number. After Score j falls and proves on the listed kappa."""
    def play(net):
        lead = lead_of(net, line)
        lead.begin(1, 24)
        cut, (masked, tops) = round(0.9 * lead.bound / 7), lead.entries[j - 1]
        lead.entries[j - 1] = [masked[0] - obj([cut] + [0] * 127)], tops
        points = lead.tossed(FIVE, lead.entries)
        if None in [y for _, y in points]:
            return False
        tags, lead.tr = lead.shown(FIVE, lead.entries, through(points[:3])), lead.trs[1]
        [lead.echoed(i, tags) for i in FIVE], lead.scored(0)
        p, new = lead.fall(j), {}
        p.part[lead.turns[0]]["kappa"][0] -= cut
        for k in lead.good(0):
            p.last["kc"][k] = sp.ring(obj(p.part[lead.turns[0]]["kappa"]), p.last["pick"][k][3])
            new[k] = forced(p, k, round(4096 * p.last["radii"][k][p.last["shell"][k]]))
        return listed(lead, p, new) > slack(ROWS[line][7] / 10**4)
    return play


def unapproved(net):
    lead = lead_of(net, STOCK)
    lead.pool(4, 2), lead.approve(OTHER)
    sig = lead.sign()
    return sig and ml.stock_verify(PS, lead.pk, *PAIR, sig)


# Table B: veils
def near(cells, img): return (abs(ml.centred((8184 * cells - img) % Q)) <= 8184).mean() > 0.99


def cells_show(line, told=None, **more):
    def play(net):
        lead = lead_of(net, line, told=told and made(line)[0] | told)
        return lead.pool(1, 2, **more) and lead.scored(0) and all(near(lead.got[0]["cells"][i][0], lead.who[i].last["image"][0]) for i in lead.turns[0])
    return play


def differences(kind):
    """The cells of one signer in two attempts differ as the images of its nonces do."""
    def play(net):
        seen = []
        for _ in range(1 + (kind == "pid")):
            lead = lead_of(net, RAMP5)
            for b in range(1 + (kind == "b")):
                if not (b or lead.pool(2, 2)) or not lead.scored(b):
                    return False
                seen += [(lead.got[b]["cells"][1][k], lead.who[1].last["image"][k]) for k in range(1 + (kind == "k"))]
        return near(seen[0][0] - seen[1][0], seen[0][1] - seen[1][1])
    return play


def stalls(net):
    """Blocks whose turn is 4, 5, 1, with signer 1 on another build."""
    lead = lead_of(net, STOCK, second=(1,))
    return lead.pool(19, 1) and not lead.sign((3, 8, 13, 18)) and not net.refused


# Table B: gates
def split(how, **more):
    """Signers 3 and 5 bind another message. All five score, and the total shows."""
    def play(net):
        lead, pairs = lead_of(net, RAMP5), {3: OTHER, 5: OTHER}
        if not (lead.pool(1, 3, **more) and lead.commits(0)):
            return False
        x = lead.got[0]
        if how == "supplied":
            x["gates"] = {(j, i): net.rng.bytes(32) for i in (1, 2, 3) for j in FIVE}
            x["replies"] = {i: lead.ask(0, i, pairs.get(i, PAIR), gates={j: x["gates"][j, i] for j in FIVE}) for i in (1, 2, 3)}
        if how == "again":
            x["replies"] = {i: lead.ask(0, i, pairs.get(i, PAIR)) for i in FIVE}
            again = {i: lead.ask(0, i, PAIR if i in pairs else OTHER) for i in FIVE}
            x["gates"] = {(j, i): g for j in FIVE if again[j] for i, g in again[j][0].items() if (i in pairs) != (j in pairs)}
        if not lead.scored(0, pairs):
            return False
        true = lambda k: (net.engines[lead.pid]["E"][0, k] + sum(p.last["n"][k] for p in lead.who.values())) % 2**13
        both = [k for k in range(3) if all(p.last["pick"][k] for p in lead.who.values())]
        return len({p.last["ct"] for p in lead.who.values()}) == 2 and both and all((lead.coins[0, k] + sum(x["scores"][k])) % 2**13 == true(k) for k in both)
    return play


def opened(net):
    """On the stock row keeper 2 binds another message. The replies of keepers 1 and 3 open their digests cm on the gates that were sent."""
    lead = lead_of(net, STOCK)
    lead.pool(1, 1), lead.scored(0, {2: OTHER})
    return len({p.state[0]["ct"] for p in lead.who.values()}) == 2 and all(lead.got[0]["sd"][i] for i in (1, 3))


def reflected(net):
    """Keeper 3 binds another message. The gate that keeper 1 sends toward 3 stands for the gate from 3."""
    lead = lead_of(net, RAMP5)
    lead.pool(1, 1), lead.commits(0)
    got = {i: lead.ask(0, i, OTHER if i == 3 else PAIR) for i in FIVE}
    return lead.strip(0, 1, got[1][1], lead.ct(0, PAIR), lambda j: got[1][0][3] if j == 3 else got[j][0][1]) is not None


# Table B: the echo
def copied(how, corrupt=()):
    """Signer 5 is led ahead on the list of true entries, with a false toss, and opens a leaf. Shifted copies go to its place in another list, which the others toss. Then it falls, and a block is released on the copies."""
    def play(net):
        lead, K = lead_of(net, RAMP5, corrupt), 3
        lead.begin(1, K)
        tags = lead.shown([5], lead.entries, lead.false(lead.tossed([5], lead.entries)))
        five = lead.who[5]
        tags = {"own": {(l, 5): tags[5, l] for l in FIVE[:4]}, "one": {(l, 5): lead.who[4].tag(lead.trs[5], 4, 5) for l in FIVE[:4] if corrupt}}.get(how, {})
        for _ in range({"skip": 0, "tries": 50}.get(how, 1)):
            lead.echoed(5, tags)
        got = lead.alone(5)
        if not got:
            return False
        (k, proof), own = got, lead.entries[4]
        shift, salts = [1000 * e + 1 for e in range(K)], [net.rng.bytes(32) for _ in range(K)]
        copies = [proof["v"][:LEAF] + obj([0] * 257 + [e] + [0] * 16) for e in shift]
        leaves = [lead.leaf(0, e, 5, salts[e], copies[e]) for e in range(K)]
        entries = lead.entries[:4] + [(own[0], [H("node", lead.pid, 0, 5, leaves)])]
        tags = lead.shown(FIVE[:4], entries, through(lead.tossed(FIVE[:4], entries)[:3]))
        x, lead.tr = lead.fall(5).last, lead.trs[1]
        five.tr, five.at, five.tops, five.kappas = lead.tr, "ready", lead.who[1].tops, lead.who[1].kappas
        five.state[0] = dict(at="rooted", hat=[x["hat"][k]] * K, a=[x["a"][k]] * K, u=[x["u"][k] + e for e in shift], radii=[x["radii"][k]] * K, salt=salts, leaves=leaves)
        tags |= {(5, l): five.tag(lead.tr, 5, l) for l in FIVE[:4]}
        return all([lead.echoed(i, tags) for i in FIVE[:4]]) and lead.scored(0) and lead.call(0, lead.good(0)[0])[0] and entries[4][1] != own[1]
    return play


def false_toss(how):
    """Signer 5 proves under a false toss of the true list. The others hold the true polynomial, or all are shown one through the points of 4 and 5."""
    def play(net):
        lead = lead_of(net, RAMP5)
        lead.begin(1, 3)
        points = lead.tossed(FIVE, lead.entries)
        true, false = through(points[:3]), lead.false(points[4:] if how == "one" else points[3:])
        tags = lead.shown(FIVE[:4], lead.entries, true if how == "one" else false) | lead.shown([5], lead.entries, false)
        return lead.echoed(5, tags) and lead.alone(5) and lead.trs[5] != lead.turned(lead.entries, true) and not lead.who[5].corrupt
    return play


def few(net):
    """One block at 9 of 13 with seven active. A false polynomial passes through the points of the four honest active signers, and the idle ones are never asked."""
    net.coin, S = 800, tuple(range(1, 10))
    lead = Lead(net, made(WIDE, level=155, chain=14), S, (1, 2, 3))
    lead.begin(1, 3)
    points = lead.tossed(S[:7], lead.entries)
    tags = lead.shown(S[:7], lead.entries, lead.false(points[3:]))
    return lead.echoed(7, tags) and lead.alone(7) and lead.trs[7] != lead.turned(lead.entries, through(points[:5]))


# Table B: radii
def forced(p, k, radius):
    x, kc = p.last, p.last["kc"][k].astype(float)
    return round((-np.append(kc, (p.bound**2 - kc @ kc)**0.5) / UNIT @ (twist(p.tr, 0, k, p.i)[1] @ x["a"][k]) / NORM * radius / 4096 - (p.bound / UNIT)**2 / 2) / STEP)


def listed(lead, p, new):
    """The fallen signer p lists the new score that lies highest above its own. Gives the move if the locks open, and else 0."""
    k = max(new, key=lambda k: new[k] - p.last["n"][k])
    move = new[k] - p.last["n"][k]
    p.last["n"][k], p.last["o"][k] = new[k], (p.last["o"][k] + move) % 2**13
    lead.got[0]["scores"][k][lead.turns[0].index(p.i)] = p.last["o"][k]
    return move * lead.call(0, k)[0]


def moved(long=0, by=None, **cheat):
    """Signer 3 falls after Score and lists another score, and the locks open. With long it is corrupt from the start and has radii that are too long in its leaves."""
    def play(net):
        lead = lead_of(net, STOCK, (3,) if long else ())
        lead.who[3].long = long
        lead.pool(1, 24), lead.scored(0)
        p = lead.fall(3)
        new = {k: p.last["n"][k] + by if by else forced(p, k, cheat.get("radius", round(4096 * p.last["radii"][k][0]))) for k in lead.good(0)}
        p.cheat = cheat
        return listed(lead, p, new) > (0 if by else slack(0.106))
    return play


def radii_show(net):
    lead = lead_of(net, STOCK)
    lead.pool(1, 2), lead.scored(0)
    k = lead.good(0)[0]
    true = np.array([round(4096 * r) for r in lead.who[1].last["radii"][k]])
    lead.call(0, k)
    return (np.diff(lead.got[0]["proofs"][0]["v"][RADII] + ap.CENTRES) == np.diff(true)).all()


def timed(stop):
    """A state reads the stream of step 3 again. The counts of step 3 show loop by loop, and those of step 5 as one sum. A blind guess names the shell in one attempt of four."""
    def play(net):
        lead = lead_of(net, STOCK, second=(1,) * stop, again=True)
        lead.pool(1, 60), lead.who[1].commit(block=0)
        seen = {x[1:4]: x[4] for x in net.clock if x[0] == 1}
        guess = lambda a, n: 0 if n == sum(a) else list(np.cumsum(a)).index(n) if stop else max(range(16), key=lambda l: (a[l] == n, CHANCE[l]))
        hits = sum(guess(seen[3, 0, k], sum(seen[5, 0, k])) == l for k, l in enumerate(lead.who[1].last["shell"]))
        named.append(hits)
        return hits > 33
    return play


# controls among the honest runs
def completes(net):
    """Signer 3 binds another message and nothing opens. It falls, the content of the others completes, and they sign."""
    lead = lead_of(net, STOCK)
    lead.pool(1, 3), lead.commits(0)
    lead.scored(0, {3: OTHER})
    shut, x = set(lead.got[0]["sd"].values()) == {None}, lead.got[0]
    p = lead.fall(3)
    p.state[0] = p.last | dict(at="committed")
    x["replies"][3] = lead.ask(0, 3, PAIR)
    return shut and lead.scored(0) and lead.call(0, lead.good(0)[0])[0]


def led_alone(net):
    """A signer that is no keeper proves alone under the true toss. No keeper of the block then opens."""
    lead = lead_of(net, RAMP5)
    lead.pool(1, 3)
    proof, sent = lead.alone(5), {i: lead.who[i].commit(block=0) for i in FIVE[:4]}
    lead.got[0] = dict(digests=[c for c, _ in sent.values()] + [lead.who[5].last["cm"]], total=bytes(1920 * 3))
    got = {i: lead.ask(0, i, OTHER) for i in FIVE[:4]}
    return proof and all(lead.strip(0, i, got[i][1], lead.ct(0, OTHER), lambda j: got.get(j, ({}, 0))[0].get(i, bytes(32))) is None for i in (1, 2, 3))


def lies(net):
    lead = lead_of(net, RAMP5, (2, 4))
    lead.who[2].lie = 40
    return lead.pool(1, 2) and lead.scored(0) and not lead.call(0, lead.good(0)[0])[0]


def shifted(opening): return lambda net: bool(spoiled(net, born(net, STOCK, (1,), net.rng.integers(Q, size=N2), opening=opening))) == (opening == "masked")


TABLE = (("opening", "masked sums on a covering; open images give the key to an outsider", [solved]),
         ("masks", "masks on stock pieces and planes; the image of an honest party's pieces shows", [bare(STOCK, (1,), 3), bare(("Fano plane", 5, 7, 3), (3,), 2)]),
         ("masks with no piece", "masks at a party with no piece; if the others keep theirs, honest parties certify a spoiled key", [lambda net: spoiled(net, born(net, STOCK)), lambda net: spoiled(net, born(net, ("affine plane", 5, 9, 3)))]),
         ("own line", "the pair of the own line; the raised pair of another gives a lack above 2^-65", [paired(STOCK, 108, 12)]),
         ("did", "the record names the description; outside the model, with another description in each store, cells show", [cells_show(RAMP5, dict(version=PLAIN))]),
         ("distinct", "T distinct signers; a forgery on one honest approval", [repeated]),
         ("own entry", "the own entry at the toss; a score moves by more than s", [other_kappa(STOCK, 3), other_kappa(RAMP5, 5)]),
         ("approved pair", "context and message of the approval; a forgery", [unapproved]),
         ("form", "no form in a request; cells show", [cells_show(STOCK, form=PLAIN)]),
         ("form", "the same; a split total shows", [split("plain", form=PLAIN)]),
         ("veils", "veils; cells show", [cells_show(STOCK), cells_show(RAMP5)]),
         ("veil k", "the attempt in a veil; a difference of images shows", [differences("k")]),
         ("veil b", "the block in a veil; the same", [differences("b")]),
         ("veil pid", "the pool in a veil; the same", [differences("pid")]),
         ("veil sign", "signs by place; under two builds nothing signs", [stalls]),
         ("veil set", "veils among active signers; the same", [stalls]),
         ("gates from all", "gates from all; a split total shows", [split("plain")]),
         ("gates formed", "no gate comes in; the same", [split("supplied")]),
         ("gates once", "gates in the act of binding; the same", [split("again")]),
         ("gates from all", "gates from all; on the gates of idle signers alone two keepers open on split contents", [opened]),
         ("gate ends", "both ends in order in a gate; a keeper opens before the completion", [reflected]),
         ("tags", "the test of the tags; a release on shifted copies", [copied("any")]),
         ("echo ends", "both ends in order in a tag; the same", [copied("own")]),
         ("by place", "tags by place; the same", [copied("one", (4,))]),
         ("waits", "no step of a block at a pool that waits; the same", [copied("skip")]),
         ("echo tr", "tr in a tag; a proof under a false toss", [false_toss("one")]),
         ("test before tags", "tags after the test; the same", [false_toss("all")]),
         ("tags of idle signers", "tags from idle signers too; the same", [few]),
         ("leaf radii", "radii in the leaf; a score moves by more than s", [moved(radius=0, list=True)]),
         ("lower end", "the lower end in (R3); the same", [moved(shell=0)]),
         ("R11", "(R11); the same", [moved(radius=0)]),
         ("own weight", "a weight of its own for (R11); the same", [moved(radius=0, cancel=1)]),
         ("radius masks", "a mask for each radius; differences of radii show", [radii_show]),
         ("all loops", "all sixteen loops at each read; the counts show the shell", [timed(0), timed(1)]))
IDLE = (("one pair", "level and chain as one pair", [paired(WIDE, 155, 13, False), paired(WIDE, 154, 14, False)]),
        ("echo closes", "the end of the pool at a false tag", [copied("tries")]),
        ("radii in first call", "the radii in the first call under fold", [moved(radius=0, list=True)]),
        ("radius lengths", "the lengths of masked radii", [moved(2**70, radius=0), moved(2**70, radius=0, list=True)]))
HONEST = (honest(STOCK, FIVE, 6), honest(STOCK, FIVE, 3, opening="open"), honest(RAMP5, (1, 2, 4, 5, 7), 6, True), honest(("ramp", 5, 5, 3), FIVE, 3, level=108),
          honest(("four sets", 5, 5, 3), FIVE, 3), honest(("Fano plane", 5, 7, 3), (1, 2, 4, 6, 7), 3), honest(("Fano plane", 5, 7, 3), (1, 2, 4, 6, 7), 3, opening="open"),
          honest(("affine plane", 5, 9, 3), (2, 3, 5, 8, 9), 3, True), honest(("ramp", 7, 10, 4), (1, 3, 4, 6, 7, 8, 10), 3), honest(COVER, (1, 2, 4, 5, 7, 9, 10), 3),
          honest(("affine plane", 5, 9, 3), (2, 3, 5, 8, 9), 3, opening="open"), honest(("ramp", 5, 7, 3), (2, 3, 4, 6, 7), 3), honest(("ramp", 5, 9, 3), (1, 3, 5, 7, 9), 3),
          honest(("ramp", 7, 10, 7), (1, 2, 3, 5, 6, 8, 9), 3), honest(WIDE, NINE, 1, level=155, chain=14), honest(("ramp", 9, 13, 9), NINE, 1), honest(("covering", 9, 13, 9), NINE, 1, level=287),
          completes, led_alone, lies, moved(by=1), shifted("masked"), shifted("open"))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    print("signatures that a stock verifier accepted: %d" % sum(signed))
    print("shells named in 60 attempts: %d and %d under the rule, %d if only the loop of the shell runs again, %d if the loops stop after it" % tuple(named))
    print("log2 of the lack: %.1f under the pair of another line, %.1f and %.1f under mixed pairs" % tuple(np.log2(lack(dict(line=x, level=y, chain=z))) for x, y, z in ((STOCK, 108, 12), (WIDE, 155, 13), (WIDE, 154, 14))))
    sys.exit(1 if bad else 0)
