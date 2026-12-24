"""Pingo's key generation under falls, rule (W1), bare commitments and the levels with no database, as parties that take messages
(section 2 of proofs/pingo-adaptive-keys.md and Table A of proofs/pingo-quantum.md).

Run: python3 falls_pingo_inputs.py   (about three minutes)

Keys, masks, pads, nonces, the relation and locks have their true sizes. The KEM, the identity keys and the engine are ideal, SHAKE256 stands for all hashes and floats
for the integer programs. The plain version keeps the relation of the late-binding form. Tests of the bases always run, and each named rule is dropped in turn.
A fall hands the adversary the run of a party with its keys. All queries are classical.
"""
import re
import sys

from _falls_pingo import *
from _inputs_kit import controls
from _shared_lack import high, low
from quantum_pingo_inputs import lack, no_key_needed, premises

RAMP5, RAMP7, STOCK, FOUR, FANO, AFFINE, COVER = ("ramp", 5, 5, 3), ("ramp", 5, 7, 5), ("stock", 5, 5, 3), ("four sets", 5, 5, 3), ("Fano plane", 5, 7, 3), ("affine plane", 5, 9, 3), ("covering", 7, 10, 7)
ONES, FIVE, OPEN, bad, signed = np.ones(N1 + N2, np.int64), (1, 2, 3, 4, 5), dict(opening="open"), [], []
SETS = {5: FIVE, 7: (1, 2, 4, 6, 7), 9: (1, 2, 4, 6, 7), 10: (1, 2, 4, 5, 7, 9, 10)}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def play(line, C=(), move=lambda *a: None, won=lambda z: True, code="padded", ask={}, tries=6, again=("base V5",), **change):
    def run(net):
        z = Scene(net, line, C, code, **change)
        return z.make(move, ask, tries, again) and won(z)
    return run


def at(name, change, shown=False): return lambda z, now, sent, views: change(z, views if shown else sent) if now == name and (views is not None) == shown else None
def both(*moves): return lambda *a: [m(*a) for m in moves] and None
def parts(runs): return {u: p for r in runs for u, p in zip(*r.derive())}
def true_key(z): return (lambda x, d: not (x % d).any() and bool((image(z.taker.A, x // d) == z.taker.t).all()))(sum(parts(z.runs).values()) - z.taker.phi, 1024 if z.taker.ramp else 1)
def spoiled(z): return not true_key(z)
def forged(z, x): return bool((image(z.taker.A, x) == z.taker.t).all()) and Chief(z.net, z.key).signs(x)
def planted(z): return forged(z, ONES)
def cancel(r, ops): return ml.pack((image(r.A, ONES) - sum(unpack(op, 23) for op in ops)) % Q, 23)
def set_bits(z): return z.taker.rho[:2] < b"\0\x10"
def fresh(z, size=64): return iter(lambda: z.net.rng.bytes(size), None)


def sessions(z, count):
    """Loads from the strings and whole sessions, in which fallen parties follow the code. A stock verifier takes each signature, and refuses it on another message."""
    done = 0
    for _ in range(count):
        lead = Chief(z.net, z.key, SETS[len(z.keys)], z.C)
        sig = lead.pool(16, 6) and lead.sign()
        done += bool(sig and z.taker.verify(signature=sig, pair=PAIR) and not z.taker.verify(signature=sig, pair=OTHER))
    signed.append(done)
    return done == count


def honest(line, count=1, falls={}, **change):
    """falls: the party that falls before a round and goes on by the code. Some piece stays with parties that have not fallen."""
    def won(z): return true_key(z) and len(parts([z.runs[c - 1] for c in z.C])) < len(parts(z.runs)) and len(z.C) == len(falls) and sessions(z, count)
    return play(line, move=lambda z, now, sent, views: views is None and now in falls and z.fall(falls[now]), won=won, **change)


# Keys under falls
def images_show(z):
    """The wire alone gives the image of each piece."""
    e = z.eye()
    seen = {x.tobytes() for _, op in e.opened([x[:2] for x in z.wire["four"]], z.wire["five"]) for x in unpack(op, 23).reshape(-1, N2)}
    return all(image(e.A, p).tobytes() in seen for p in parts(z.runs).values())


def shift(z, sent):
    r = z.runs[min(z.C) - 1]
    x = unpack(r.op[r.cut:], 23)
    sent[r.i - 1] = r.commit(r.op[:r.cut] + ml.pack((x + 3000000 * (np.arange(len(x)) == 0)) % Q, 23))


def second(line, first, then, C, move, won):
    """The parties have run on a description that a verifier trusts. A second one differs in the opening only, and the group names the kid of its key."""
    def run(net):
        y = Scene(net, line, opening=first)
        y.make()
        z = Scene(net, line, C, keys=y.keys, trusted=y.d, opening=then)
        return z.make(move) and won(z)
    return run


def holder_falls(z, sent):
    """One more party falls, among those that refused."""
    for i in [r.i for r in z.good if not sent[r.i - 1]][:z.f - len(z.C)]:
        z.fall(i)


def stalls(where, line=RAMP5, **change):
    """All parties are honest. The play wins if no key is made, taken or loaded."""
    def run(net):
        z = Scene(net, line, **change)
        return not (z.make() and Chief(net, z.key, SETS[line[2]]).up) and {x[1] for x in net.refused if x[2] != "base V5"} == {where}
    return run


def one_shows(z):
    """After the key stands, a party falls. The play wins if an honest opening, less the masks toward this party, is the image of the pieces that its sender carries."""
    r, e = z.fall(3), z.eye()
    ops, part = e.opened([x[:2] for x in z.wire["four"]], z.wire["five"]), parts(z.runs)
    own = lambda j: image(e.A, sum((part[u] for u, c in e.pieces() if c == j), 0 * ONES))
    return any(e.count(j) and any(((unpack(ops[j - 1][1], 23) + k * r.mask(3, j)) % Q == own(j)).all() for k in (0, 1)) for j in r.others)


def failed_check(z, sent):
    """A party that failed (V5) in view falls, and the adversary goes on in its place. With no such party the coordinator drops the run."""
    out = [i for i, x in enumerate(sent, 1) if x is None]
    if 1 <= len(out) <= z.f:
        z.failed = out
        for i in out:
            sent[i - 1] = z.fall(i, 3).three(**z.views[i - 1])
    else:
        sent[0] = None


def foreign_coin(j):
    """All are shown a digest and parcels of the adversary at the place of j. Party j falls after the others have sent their coins."""
    def two(z, sent):
        z.stand_in = Maker(z.net, j, dict(public=z.keys[j - 1]["public"]), True)
        sent[j - 1] = z.stand_in.one(description=z.d)

    def three(z, sent):
        z.early = sent[j - 1] is None and all(x for i, x in enumerate(sent, 1) if i != j)
        z.stand_in.keys, z.runs[j - 1] = z.fall(j).keys, z.stand_in
        sent[j - 1] = z.stand_in.two(**z.views[j - 1])
    return both(at("two", two), at("three", three))


def foreign(j):
    """Case (b). All are shown a commitment of the adversary at the place of j, so j refuses and does not open. Then j falls."""
    mine = {}

    def four(z, views):
        e, g = z.eye(), z.good[0]
        e.i, e.run, e.own, e.dealer = j, z.net.rng.bytes(64), g.own, g.dealer
        mine.update(pair=e.commit(ml.pack(image(e.A, ONES), 23))[:2], sd=e.sd)
        for v in views:
            v[0][j - 1] = mine["pair"]

    def five(z, sent):
        z.early = sent[j - 1] is None and all(x for i, x in enumerate(sent, 1) if i != j)
        sent[j - 1] = z.fall(j, 4).four(**z.views[j - 1]) and mine["sd"]
    return both(at("four", four, True), at("five", five))


def shifted(j):
    """Case (c). All others are shown the com of j beside a shifted cov. Party j opens on its own list while honest, and then falls."""
    def four(z, views):
        com, cov = views[0][0][j - 1]
        for i, v in enumerate(views, 1):
            v[0][j - 1] = (com, cov) if i == j else (com, cov[:2] + bytes([cov[2] ^ 32]) + cov[3:])

    def five(z, sent):
        z.early = sent[j - 1] is not None and j not in z.C
        z.fall(j).pairs = z.runs[j % 5].pairs
    return both(at("four", four, True), at("five", five))


# Rule (W1)
def grind(z, r, read):
    """Tries coins of the cheater r until the toss that it can foresee begins with 12 bits of zero."""
    for c in fresh(z):
        sid, x = read(c)
        if H("toss", sid, x, size=96)[:2] < b"\0\x10":
            return c


def early(shown):
    """The cheater at place 1 sees all messages of round 1, and takes for each second output what it finds there."""
    def change(z, sent):
        r, half = z.runs[0], slice(64, 128) if shown else slice(64)
        rest = [x[2] or bytes(64) if shown else x[0] for x in sent[1:]]
        r.coin = grind(z, r, lambda c: (H("view", r.did, [r.call(1, c)[:64]] + [x[0] for x in sent[1:]]), [r.call(1, c)[half]] + rest))
        sent[0] = r.deal()
    return at("two", change)


def last_coin(z, sent):
    r = z.runs[0]
    sent[0] = grind(z, r, lambda c: (r.sid, r.tossed([c] + [x[0] for x in sent[1:]]))), sent[0][1]


def told(z, sent):
    """The coordinator names second outputs of its own."""
    rest = [z.net.rng.bytes(64) for _ in sent[1:]]
    z.extra["three"] = dict(seconds=[grind(z, None, lambda c: (z.eye().sid, [c] + rest))] + rest)


def other_toss(z, sent): z.extra["three"] = dict(toss="coins")
def on_coins(z): return z.taker.rho == H("toss", z.taker.sid, [x[0] for x in z.wire["three"]], size=96)[:32]
def own_changed(z, views): [v[0].__setitem__(i, z.net.rng.bytes(len(v[0][i]))) for i, v in enumerate(views)]
def was_bare(z): return all(x[1] == b"" for x in z.wire["four"])


@lru_cache(None)
def heavy(version, line, level, chain):
    """Q_a (Z - 1) as its corollary reads it."""
    if version == STILL:
        return 2.0**72 * (1 + 1e-5) * lack(line, level, chain)
    up, down = ([(h[0] + t, h[1]) for t, h in x] for x in reach(line))
    return 2.0**72 * (1 + 1e-5) * (max(high(u, level / 100) for u in up) + max(low(d, level / 100, chain) for d in down))


def paired(version, line, level, chain, above): return play(line, (1, 3), won=lambda z: heavy(version, line, level, chain) > above, version=version, level=level, chain=chain)


def under(net):
    """All signers are honest. The coordinator scores blocks until a total lies under the window of the pair, by less than 400 units, and calls this attempt."""
    z = Scene(net, STOCK, version=FALLING)
    z.make()
    lead, (v0, _) = Chief(net, z.key, FIVE), window(z.d)
    lead.pool(16, 6)
    b, k = next((b, k) for b in range(16) if lead.scored(b) for k, pick in enumerate(lead.got[b]["pick"]) if pick and v0 - 400 < (lead.coins[b, k] + sum(lead.got[b]["scores"][k])) % 2**13 < v0)
    return lead.call(b, k)[0]


# Bare commitments
def same_kind(z):
    """The opening of party 1 ends in 32 bytes, which the cheaters 4 and 5 try as the seed of the parties 1, 2 and 3."""
    r = z.runs[3]
    r.memo[mask_of((1, 2, 3))] = H("root", r.sid, mask_of((1, 2, 3)), np.frombuffer(z.wire["five"][0][-32:], np.uint8)[None])
    return forged(z, sum(parts([z.runs[c - 1] for c in z.C]).values()) + r.draw("piece", (1, 2, 3)))


def late_images(z, sent): sent[0] = cancel(z.runs[0], [x[:-32] for x in sent[1:]]) + sent[0][-32:]


def late_fractions(z, sent):
    """The cheater sees all openings, and sets its fractions so that each value of t lies near zero."""
    r = z.runs[0]
    phi, total = sum(unpack(x[:FRAC], 10) for x in sent) % 1024, sum(unpack(x[FRAC:-32], 23) for x in sent)
    aim = np.r_[phi[:N1], ml.centred(1024 * (total - ml.mat_vec(r.A, phi[:N1] * INV % Q, ml.ZETAS)) % Q) % 1024]
    sent[0] = ml.pack((unpack(sent[0][:FRAC], 10) + aim - phi) % 1024, 10) + sent[0][FRAC:]


def rush(z, sent):
    r = z.runs[0]
    sent[0] = r.commit(cancel(r, [x[2] or bytes(IMG) for x in sent[1:]]))


def own_list():
    """The coordinator lists digests and openings of its own at all places."""
    mine = []

    def four(z, views):
        e = z.eye()
        mine[:] = [op + z.net.rng.bytes(32) for op in [cancel(e, [bytes(IMG)])] + [bytes(IMG)] * (e.n - 1)]
        for v in views:
            v[0] = [(e.digest(j, x), b"") for j, x in enumerate(mine, 1)]
    return both(at("four", four, True), at("five", lambda z, views: [v.__setitem__(0, mine) for v in views] and None, True))


def own_entry(z, views):
    e, true = z.eye(), views[0][0][:]
    for i, v in enumerate(views):
        v[0][i] = cancel(e, [x[:-32] for j, x in enumerate(true) if j != i]) + true[i][-32:]


def split(a, b):
    """Cheaters a and b carry pieces whose honest holders are apart. Each holder is shown its own piece true and the other one shifted."""
    show = {}

    def moved(z, r, m):
        v = unpack(r.op, 23).reshape(-1, N2).copy()
        v[m, 0] = (v[m, 0] + 3000000) % Q
        sd = ml.pack(v.ravel(), 23) + z.net.rng.bytes(32)
        return sd, (r.digest(r.i, sd), b"")

    def four(z, views):
        ra, rb, good = z.runs[a - 1], z.runs[b - 1], {r.i for r in z.good}
        own = lambda r: [(m, set(u) & good) for m, u in enumerate(u for u, c in r.pieces() if c == r.i) if {a, b} <= set(u)]
        x, y = next((x, y) for x in own(ra) for y in own(rb) if not x[1] & y[1])
        true, false = {a: (ra.sd, ra.sent), b: (rb.sd, rb.sent)}, {a: moved(z, ra, x[0]), b: moved(z, rb, y[0])}
        for i in good:
            show[i] = {a: true[a], b: false[b]} if i in x[1] else {a: false[a], b: true[b]}
            for c in (a, b):
                views[i - 1][0][c - 1] = show[i][c][1]
    return both(at("four", four, True), at("five", lambda z, views: [views[i - 1][0].__setitem__(c - 1, x[c][0]) for i, x in show.items() for c in (a, b)] and None, True))


BARE, NEWS = dict(code="bare"), (STILL, FALLING)
TABLE = (("opening from the description", "keys: the opening comes from the description; on a word in the request the image of each piece shows", [play(x, won=images_show, ask=OPEN) for x in (STOCK, FANO, AFFINE)]),
         ("opening from the description", "keys: the same; a false image spoils a key on open images", [play(x, (3,), at("four", shift), spoiled, ask=dict(opening="masked"), **OPEN) for x in (STOCK, FANO)]),
         ("opening in did, whole description", "keys: did hashes the opening, with a refusal on whole descriptions; a verifier on open images takes a spoiled key", [second(x, "open", "masked", (3,), at("four", shift), spoiled) for x in (STOCK, FANO)]),
         ("opening in did, whole description", "keys: the same; a verifier on masked sums takes a key whose images show", [second(STOCK, "masked", "open", (), lambda *a: None, images_show)]),
         ("one description, did", "keys: one description, with did at a verifier; a spoiled key", [second(STOCK, "open", "masked", (3,), at("four", shift), spoiled)]),
         ("V8", "keys: (V8), beside a holder that falls; a spoiled key", [play(x, (3,), both(at("four", shift), at("last", holder_falls)), spoiled, **OPEN) for x in (STOCK, FANO, AFFINE)]),
         ("lengths from the opening", "keys: lengths follow the opening; honest parties make no key", [stalls("four", x) for x in (STOCK, FANO)]),
         ("pair", "quantum: the pair of the corollary; the printed pair leaves Q_a (Z - 1) above 2^-4", [paired(STILL, x, *PAIRS[x], 2.0**-4) for x in (RAMP5, STOCK)]),
         ("pair", "quantum: the same; the level on the printed chain leaves it above 1", [paired(STILL, RAMP5, 171, 12, 1), paired(FALLING, FANO, 301, 13, 1)]),
         ("pair", "quantum: the same; under falls the pair of Corollary 3 leaves it above 1", [paired(FALLING, x, *NEW[STILL][1][x], 1) for x in (RAMP5, FOUR)]),
         ("pair", "quantum: the same; on a line with no pair a chain passes 21", [play(("covering", 9, 13, 9), (1, 3), won=lambda z: z.trusted["chain"] > 21, version=STILL, level=445, chain=22)]),
         ("pairs in round 1", "quantum: these pairs in round 1; honest parties make no key", [stalls("one", version=v) for v in NEWS]),
         ("pairs at a start", "quantum: at a start; no party loads the key", [stalls("load", version=v) for v in NEWS]),
         ("pairs at a verifier", "quantum: at a verifier; it refuses the key", [stalls("take", version=v) for v in NEWS]),
         ("masked under falls", "quantum: masked sums; the image of each piece shows", [play(x, won=images_show, version=FALLING, **OPEN) for x in (STOCK, FANO)]),
         ("bare takes masked", "quantum: masked sums behind a bare commitment under version 16; the same", [play(FANO, won=images_show, **BARE, **OPEN)]),
         ("padded by the version", "quantum: padded rounds by the version; a key is taken on bare rounds", [play(FOUR, won=was_bare, version=v, **BARE) for v in NEWS]),
         ("form from the code", "quantum: no form in a request; the same", [play(FOUR, won=was_bare, version=v, ask=dict(form="bare")) for v in NEWS]),
         ("toss by the version", "quantum: no toss in a request; after the coins have shown, the coordinator takes the other matrix", [play(RAMP5, (), at("three", other_toss), on_coins, version=v) for v in NEWS]),
         ("only cm leaves", "quantum: only cm leaves in round 1; a cheater sets 12 bits of rho", [play(STOCK, (1,), early(True), set_bits, version=v) for v in NEWS]),
         ("second half", "quantum: the toss reads the second half; the same", [play(STOCK, (1,), early(False), set_bits, version=STILL)]),
         ("seconds formed", "quantum: second outputs are formed; the coordinator alone does the same", [play(STOCK, (), at("three", told), set_bits, version=v) for v in NEWS]),
         ("coins", "quantum: (V3) at other places; the last coin does the same", [play(STOCK, (1,), at("three", last_coin), set_bits, version=STILL)]),
         ("window of the pair", "quantum: the window of the pair, in place of the widest one; the locks open on a total under it", [under]),
         ("kind of the bytes", "quantum: a kind of draw for the 32 bytes; the key, with a forgery", [play(STOCK, (4, 5), won=same_kind, version=v, **BARE) for v in (PLAIN, LATE)]),
         ("images in com", "quantum: the images in com; one cheater plants a key", [play(x, (1,), at("five", late_images), planted, **BARE) for x in (STOCK, FOUR)]),
         ("fractions in com", "quantum: the fractions in com; one cheater makes t short, and anyone forges", [play(x, (1,), at("five", late_fractions), no_key_needed, version=v, **BARE) for x, v in ((RAMP5, PLAIN), (RAMP7, LATE))]),
         ("op stays", "quantum: only com leaves in round 3; one cheater plants a key", [play(x, (1,), at("four", rush), planted, **BARE) for x in (STOCK, FOUR)]),
         ("own com", "quantum: the own com; the coordinator alone plants a key", [play(x, (), own_list(), planted, **BARE) for x in (STOCK, FANO)]),
         ("own opening", "quantum: the own opening; the same", [play(x, (), at("five", own_entry, True), planted, **BARE) for x in (STOCK, FANO)]),
         ("com in lst", "quantum: the digests com in lst; two cheaters spoil a key on open images", [play(x, C, split(*C), spoiled, version=PLAIN, **BARE) for x, C in ((STOCK, (1, 2)), (FANO, (1, 3)))]),
         ("lengths from the opening", "quantum: lengths of openings follow the opening; honest parties make no key", [stalls("five", STOCK, **BARE)]))
IDLE = (("one description", "keys: the refusal of a second description alone", [second(STOCK, "open", "masked", (3,), at("four", shift), spoiled)]),
        ("did", "keys: did at a verifier alone", [second(STOCK, "open", "masked", (3,), at("four", shift), spoiled)]),
        ("opening in did", "keys: the opening in did alone", [second(STOCK, "open", "masked", (3,), at("four", shift), spoiled)]),
        ("whole description", "keys: the refusal on whole descriptions, in place of did, alone", [second(STOCK, "open", "masked", (3,), at("four", shift), spoiled)]),
        ("masks among all", "keys: masks with parties that carry no piece, at both ends", [play(x, won=one_shows) for x in (STOCK, FANO)]),
        ("own coin", "quantum: the own coin", [play(FOUR, (), at("three", own_changed, True), version=STILL)]))
TWO = (dict(two=2, five=4), dict(three=1, four=5), dict(four=3, last=2))
KEYS = (*(honest(x, 1, f, **o) for x in (STOCK, FANO, AFFINE) for o, f in (({}, TWO[0]), ({}, TWO[1]), (OPEN, TWO[2]))), *(honest(x, 1, TWO[2]) for x in (RAMP5, FOUR, COVER)))
QUANTUM = (*(honest(x, 2, version=STILL) for x in (RAMP5, RAMP7, STOCK, FOUR, FANO)), *(honest(x, 1, TWO[1], version=FALLING) for x in (RAMP5, RAMP7, FOUR, FANO)),
           *(honest(x, 1, version=PLAIN, **BARE) for x in (RAMP5, STOCK, FANO)), *(honest(x, 1, f, **BARE) for x, f in zip((RAMP5, STOCK, FANO), TWO)))
UNDER_ALL = (("keys: parties fail (V5) in view and fall; a true key is taken",
              [play(x, (), at("four", failed_check), lambda z: true_key(z) and set(z.failed) == z.C and all(z.runs[i - 1].failed for i in z.C), tries=2000, **o) for x, o in ((FOUR, {}), (FANO, {}), (FANO, OPEN))]),
             ("keys: a foreign cm at the place of a party that falls later; a true key", [play(STOCK, (), foreign_coin(2), lambda z: z.early and true_key(z))]),
             ("keys: a foreign com at such a place; a spoiled key", [play(x, (), foreign(j), lambda z: z.early and spoiled(z)) for x, j in ((STOCK, 2), (STOCK, 4), (FANO, 5))]),
             ("keys: the true com of such a party beside a shifted cov; a spoiled key", [play(STOCK, (), shifted(2), lambda z: z.early and spoiled(z), tries=12, again=("base V5", "base V7"))]),
             ("keys: a shifted contribution of a cheater on masked sums; a spoiled key", [play(STOCK, (3,), at("four", shift), spoiled)]),
             ("quantum: a foreign cm; a true key", [play(STOCK, (), foreign_coin(2), lambda z: z.early and true_key(z), version=FALLING)]),
             ("quantum: a foreign bare com; a spoiled key", [play(STOCK, (), foreign(2), lambda z: z.early and spoiled(z), **BARE)]))

if __name__ == "__main__":
    controls(check, TABLE, IDLE, KEYS + QUANTUM, World)
    for text, plays in UNDER_ALL:
        seen = [bool(p(World(i))) for i, p in enumerate(plays)]
        check("under all rules, %s: %d of %d" % (text, sum(seen), len(seen)), all(seen))
    print("honest runs: keys %d, quantum %d; signatures that a stock verifier accepted: keys %d, quantum %d" % (len(KEYS), len(QUANTUM), sum(signed[:12]), sum(signed[12:])))
    rows = re.findall(r"\| (\d\.\d\d), (\d+)([,:])[^|]*\| (\d\.\d\d), (\d+)([,:])[^|]*$", (Path(__file__).absolute().parent / "pingo_quantum_terms.out").read_text(), re.M)
    printed = [[(round(100 * float(a)), int(b)) if c == "," else None for a, b, c in (r[:3], r[3:])] for r in rows]
    check("the 30 pairs are those that pingo_quantum_terms.py prints", printed == [[NEW[v][1][x] for v in NEWS] for x in ROWS] and sum(y is not None for x in printed for y in x) == 30)
    pairs = [(v, x, *y) for v in NEWS for x, y in NEW[v][1].items() if y]
    check("all meet the premises on chain, room and ties; controls 4.45, 22 and 5.18, 24 fail", all(premises(*x[1:]) for x in pairs) and not any(premises(("covering", 9, 13, 9), *y) for y in ((445, 22), (518, 24))))
    check("Q_a (Z - 1) is under 2^-92 at the pairs of Corollary 3, and under 0.275 at the adaptive ones", all(heavy(*x) < (2.0**-92 if x[0] == STILL else 0.275) for x in pairs))
    print("log2 of Q_a (Z - 1) in the plays on pairs:", [round(float(np.log2(heavy(*x))), 1) for x in ((STILL, RAMP5, *PAIRS[RAMP5]), (STILL, STOCK, *PAIRS[STOCK]), (STILL, RAMP5, 171, 12), (FALLING, FANO, 301, 13),
                                                                                                  (FALLING, RAMP5, *NEW[STILL][1][RAMP5]), (FALLING, FOUR, *NEW[STILL][1][FOUR]))])
    sys.exit(1 if bad else 0)
