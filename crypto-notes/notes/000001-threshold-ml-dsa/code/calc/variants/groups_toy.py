"""Nilas on groups at 17 signers with 8 corrupt: 44 groups of 4 sign for a stock ML-DSA-65 verifier, and attacks
run with a rule dropped and with it in place. Run: python3 groups_toy.py   (about three minutes)

Real: the ring, the matrix, packing, chains, locks and the ledger on the row for 44 groups, vouches, and the verifier of messages.
Ideal: pair keys are dealt, draws are rounded normals, SHAKE256 stands for cSHAKE256, and messages are Python values.
The adversary is the coordinator and the application, and reads the runs and disks of the eight parties in C (of those in FEW, for the label wrap). Reads of other runs are marked as the judge's.
"""
from copy import copy
from types import SimpleNamespace as Seen

from _groups import *

FAM = FAMILY44
bits = np.array([sum(1 << i for i in g) for g in FAM])
clean = lambda c, b=bits: np.flatnonzero(b & sum(1 << i for i in c) == 0)
print("groups:", len(FAM), "| each 8 of 17 miss one:", all(len(clean(c)) for c in combinations(range(17), 8)), "| most groups of a party:", max(sum(i in g for g in FAM) for i in range(17)))
WIT = next(x for x in combinations(range(17), 9) if not len(clean(x)))
print("witnesses:", *WIT)
row = Row(17, 8, 4, FAM, WIT, 28.6, 947.2, 1024, 65535, 14800, 48606)
ids = [mldsa.MLDSA65PrivateKey.generate() for _ in range(25)]
pairs = lambda tag: [{l: G("pair", tag, min(i, l), max(i, l), n=32) for l in range(17)} for i in range(17)]
keys = pairs("first")


def new_key(name, drop=(), cheat=None, row=row, keys=keys):
    """The runs of an honest key generation, and what the coordinator has seen of it."""
    runs = [Run(row, i, keys[i], ids[i], G("fresh", name, i), drop) for i in range(17)]
    inv = [r.invite() for r in runs]
    us, led = [x[0] for x in inv], {g: x for _, d, _ in inv for g, x in d.items()}
    dgs = [led[g][0] for g in range(len(row.fam))]
    got = [r.commit_key(b"terms", us, dgs, {g: led[g][1].get(r.i) for g in r.own}) for r in runs]
    total = row.unpack([b for _, b in got], 6, Q)
    total = cheat(total) if cheat else total
    opened = [r.open([c for c, _ in got], total) for r in runs]
    kid = G("key", b"terms", *us, *dgs)
    links = unseal(row, kid, 0, [x for _, x in opened], drop)
    vouch = [r.finish([o for o, _ in opened], links) for r in runs]
    pk = runs[C[0]].pk
    assert certified(row, ids, list(range(17)), kid + pk + b"terms", {x: vouch[x] for x in WIT})
    return runs, Seen(name=name, us=us, led=led, links=links, kid=kid, pk=pk, ends=[x[2] for x in inv])


def challenge_of(pk, kid, j, msg, total, links):  # from public values
    mu = message_rep(pk, msg)
    return row.pick(kid, j, G("view", kid, j, mu, total.tobytes()), links, total, mu)[3]


def session(runs, key, j, msg):
    total = row.unpack([r.commit(j) for r in runs], 6, row.W)
    links = unseal(row, key.kid, j, [r.reveal(j, total, msg) for r in runs], runs[0].drop)
    shares = [r.answer(j, links) for r in runs]
    return Seen(sig=combine(row, runs[C[0]], j, msg, total, links, shares), shares=shares, total=total, links=links, c=challenge_of(key.pk, key.kid, j, msg, total, links))


def forge(pk, s1, msg=b"forged"):  # anyone who holds a short first part of the key signs alone, on a message that nobody approved
    t1, mu = (np.frombuffer(pk[32:], np.uint8)[:, None] >> np.arange(8) & 1).reshape(-1, 10) @ (1 << np.arange(10)), message_rep(pk, msg)
    for k in range(40):
        y = rng(G("y", k)).integers(-200000, 200000, (5, 256))
        w1 = high_bits(intt(mat(row.A, ntt(y))))
        c = sample_in_ball(ct := challenge(mu, w1))
        sig = finish_signature(row, t1.reshape(6, 256), y + times(c, s1), w1, ct, c)
        if sig and verifies(pk, msg, sig):
            return True
    return False


def tries(f):
    try:
        return f()
    except AssertionError as e:
        return f"refused ({e})"


divide = lambda d, c: centre(intt(ntt(d) * np.array([pow(int(x), -1, Q) for x in ntt(c)]) % Q))
held = lambda runs, who: {g: sd for i in who for g, sd in runs[i].sd.items()}  # the seeds in these runs
first_part = lambda seeds, kid, drop=(), row=row: sum(row.piece(sd, kid, g, 0, drop)[:5] for g, sd in seeds.items())
unwrap = lambda key, K, i, g, drop=(): next(xor(w, row.wrap(K[l if i == row.lead(g) else row.lead(g)], row.lead(g), l, key.us[row.lead(g)], g, drop)) for l, w in key.led[g][1].items() if i in (l, row.lead(g)))
plain = lambda g: [p for p in FAM[g] if p not in WIT and p != row.lead(g)]
C = next(c for c in combinations(range(17), 8) if len(clean(c)) == 1 and plain(clean(c)[0]) and set(range(17)) - set(c) - set(WIT) - set(FAM[clean(c)[0]]))
star = int(clean(C)[0])
X, MEMBER = next(i for i in FAM[star] if i in WIT), plain(star)[0]
OUTSIDER = min(set(range(17)) - set(C) - set(WIT) - set(FAM[star]))
print("corrupt:", *C, "| the group that they miss:", *FAM[star], "| its witness", X, "and its member", MEMBER, "| an honest party in no clean group:", OUTSIDER)
mine = row.draw(G("mine"), 4)
MY_PK = pk_encode(row.rho, power2round(row.image(mine))[0])

(runs, key), good, n = new_key("life"), 0, 0
while (runs[0].ledger.max() <= row.B - 450) and n < 120:
    n += 1
    s = session(runs, key, n, b"message %d" % n)
    good += bool(s.sig and verifies(key.pk, b"message %d" % n, s.sig))
sent = 24 * 16 * 10 // 8 + s.shares[0].size * 16 // 8 + 8 * 32 + 64
print(f"sessions {n}, accepted by the stock verifier {good}, largest ledger sum {runs[0].ledger.max():.0f} of {row.B}, bytes of a witness per session {sent}")
row.memo.clear()


def cover(short):  # a row with no clean group: the family lacks the one group that C misses
    r = copy(row)
    if short:
        r.fam, r.E, r.memo = FAM[:star] + FAM[star + 1:], {m: e[:star] + e[star + 1:] for m, e in row.E.items()}, {}
    rs, key = new_key("cover", row=r)
    return forge(key.pk, first_part(held(rs, C), key.kid, row=r))


def certify(places, drop):  # the corrupt place 24 signs for all positions of witnesses
    stmt = b"k" * 64 + MY_PK + b"terms"
    return certified(row, ids, places, stmt, {x: ids[24].sign(bytes(places) + stmt, b"groups/vouch") for x in WIT}, drop) and forge(MY_PK, mine[:5])


repeat = lambda drop: certify([24 if p in WIT else p for p in range(17)], drop)
longer = lambda drop: certify([24 if p in WIT else sum(x not in WIT for x in range(p)) for p in range(25)], drop)


def twice(drop):  # one number is revealed and answered for two messages
    rs, key = new_key("twice", drop)
    a, b = session(rs, key, 1, b"one"), session(rs, key, 1, b"two")
    return forge(key.pk, divide(centre(row.unpack(a.shares, 5, row.P) - row.unpack(b.shares, 5, row.P), row.P), a.c - b.c))


def rogue(drop):  # the coordinator replaces the sum by the image of a secret of its own
    return forge(new_key("rogue", drop, lambda total: row.image(mine))[1].pk, mine[:5])


def split(drop, how):  # the members of the clean group are shown two messages for one number
    rs, key = new_key("split", drop)
    total = row.unpack([r.commit(1) for r in rs], 6, row.W)
    links = unseal(row, key.kid, 1, [r.reveal(1, total, b"two" if r.i == X and how != "again" else b"one") for r in rs], drop)
    if how == "again":  # the links are open, and one member is asked to bind the number again
        rs[MEMBER].reveal(1, total, b"two")
    if how == "later":  # an honest round on number 2 opens its links, and a link gives the one before it
        total2 = row.unpack([r.commit(2) for r in rs], 6, row.W)
        links = [G("link", w, 2, v) for w, v in zip(WIT, unseal(row, key.kid, 2, [r.reveal(2, total2, b"next") for r in rs]))]
    for i in FAM[star]:
        rs[i].answer(1, [] if how == "bare" else links)
    return len({rs[i].c.tobytes() for i in FAM[star]}) > 1  # the judge


def early(drop):  # the coordinator names the challenge before anyone approves
    rs, key = new_key("early", drop)
    total, guess = row.unpack([r.commit(1) for r in rs], 6, row.W), []
    for x in WIT:
        link = rs[x].link[-1] if x in C else key.ends[x] or G("guess")
        for j in range(row.L, 1, -1):
            link = G("link", x, j, link)
        guess.append(link)
    c = challenge_of(key.pk, key.kid, 1, b"m", total, guess)
    session(rs, key, 1, b"m")
    return all((c == rs[i].c).all() for i in FAM[star])  # the judge


TWINS = [(g, h, l) for g in range(len(FAM)) for h in range(len(FAM)) if g != h and row.lead(g) == row.lead(h) for l in set(FAM[g]) & set(FAM[h]) - {row.lead(g)}]


def spread(known, step):
    """From group g to group h of the same leader, along a common member l."""
    while more := {h: x for g, h, l in TWINS if g in known and h not in known and (x := step(known[g], g, h, l))}:
        known = known | more
    return known


FEW = next(c for k in range(1, 9) for c in combinations(range(17), k) if len(spread({g: 1 for g, x in enumerate(FAM) if set(x) & set(c)}, lambda *a: 1)) == len(FAM))


def wraps(drop):  # two wraps under one pad give the xor of two seeds, and the listed dg tests the result
    rs, key = new_key("wraps", drop)
    step = lambda sd, g, h, l: (x := xor(sd, key.led[g][1][l], key.led[h][1][l])) * (G("seed-id", key.us[row.lead(h)], h, x, n=32) == key.led[h][0])
    seeds = spread(held(rs, FEW), step)
    return f"{len(seeds)} seeds, forgery {forge(key.pk, first_part(seeds, key.kid))}"


def invited_again(key, l, fresh, drop):
    """Place l runs a new key generation on old anchors, wraps and links. The coordinator aims the sum at its own key."""
    n = Run(row, l, keys[l], ids[l], fresh, drop)
    u, led, _ = n.invite()
    now = Seen(us=[u if p == l else x for p, x in enumerate(key.us)], led=key.led | led)
    dgs = [now.led[g][0] for g in range(len(FAM))]
    now.kid, now.seeds = G("key", b"terms", *now.us, *dgs), {g: unwrap(now, keys[c], c, g) for c in C for g, x in enumerate(FAM) if c in x and l in x}
    cm, body = n.commit_key(b"terms", now.us, dgs, {g: now.led[g][1].get(l) for g in n.own})
    ops = [G("op", p, n=48) for p in range(17)]
    cms, pads = map(list, zip(*[row.pad(now.kid, p, op) for p, op in enumerate(ops)]))
    cms[l], pads[l] = cm, (body - sum(row.pack(g, l, row.image(row.piece(sd, now.kid, g, 0, drop)), Q) for g, sd in now.seeds.items())) % Q
    total = (row.image(mine) + row.unpack(pads, 6, Q)) % Q
    ops[l] = n.open(cms, total)[0]
    now.vouch, pads[l] = n.finish(ops, key.links), row.pad(now.kid, l, ops[l])[1]
    now.pk = pk_encode(row.rho, power2round((total - row.unpack(pads, 6, Q)) % Q)[0])
    return n, now


def false_key(drop, l):  # eight corrupt vouches and that of one honest party, on a key that no other honest party ran
    now = invited_again(new_key("false", drop)[1], l, G("fresh", "again"), drop)[1]
    stmt = now.kid + now.pk + b"terms"
    passed = certified(row, ids, list(range(17)), stmt, {c: ids[c].sign(bytes(range(17)) + stmt, b"groups/vouch") for c in C} | {l: now.vouch}, drop)
    return f"its Finish passes, certificate {passed}, forgery {passed and forge(now.pk, mine[:5])}"


def piece_from(eqs):
    """The piece s from shares Pack(d s) mod P for known d, solved modulo the prime factors of P."""
    m = np.concatenate([row.pack(star, MEMBER, np.array([turn(d, k) for k in range(256)]), row.P).reshape(256, 64) for d, _ in eqs], 1)
    rhs, out, mod = np.concatenate([x.reshape(5, 64) for _, x in eqs], 1), 0, 1
    for p in (3, 5, 17, 257):
        try:
            out, mod = out + mod * ((rhs % p @ inverse(m, p) - out) * pow(mod, -1, p) % p), mod * p
        except IndexError:  # singular modulo this prime
            pass
    return centre(out, mod)


def returns(how, drop=()):
    """A member of the clean group answers number 1, and then four more challenges on it in other runs or states."""
    rs, key = new_key("returns", drop)
    key.seeds, saved, eqs = held(rs, C), copy(rs[MEMBER]), []
    first = session(rs, key, 1, b"one")
    rest = lambda k, c: sum(row.pack(g, MEMBER, row.piece(sd, k.kid, g, 1, drop)[:5] + times(c, row.piece(sd, k.kid, g, 0, drop)[:5]), row.P) for g, sd in k.seeds.items() if MEMBER in FAM[g])
    for k in range(4):
        if how in ("restored", "live"):
            n, now = copy(saved) if how == "restored" else rs[MEMBER], key
        else:
            n, now = invited_again(key, MEMBER, G("fresh", key.name, MEMBER) if how == "repeated" else G("fresh", "again", k), drop)
        n.reveal(1, first.total, b"again %d" % k)
        second, c = n.answer(1, first.links), challenge_of(now.pk, now.kid, 1, b"again %d" % k, first.total, first.links)
        eqs.append((first.c - c, (first.shares[MEMBER] - rest(key, first.c) - second + rest(now, c)) % row.P))
    exact = sum(bool((x == row.pack(star, MEMBER, times(d, rs[MEMBER].s[star][:5]), row.P)).all()) for d, x in eqs)  # the judge
    return f"exact {exact} of 4, forgery {forge(key.pk, first_part(key.seeds, key.kid, drop) + piece_from(eqs))}"


def disk(name, now):  # the pair keys of a member of the clean group, as first dealt, and the stored wraps
    rs, key = new_key(name, keys=now)
    return forge(key.pk, first_part(held(rs, C) | {star: unwrap(key, keys[MEMBER], MEMBER, star)}, key.kid))


def faults(drop):  # 1,280 repeats of Commit, each with a fault that loses one coefficient of the hidden nonce
    rs, key = new_key("faults", drop)
    true, y, a, near = row.dec(rs[MEMBER].commit(1)), np.zeros(1280, np.int64), intt(row.A), np.arange(-6000, 6001)
    for k in range(1280):
        d, u = true - row.dec(rs[MEMBER].commit(1, (star, k))), row.pack(star, MEMBER, turn(a[:, k // 256], k % 256), Q)
        y[k] = near[np.abs(centre(d[0, :6] - near[:, None] * u[0, :6])).max(1).argmin()]
    s = session(rs, key, 1, b"one")
    known = y.reshape(5, 256) + sum(row.piece(sd, key.kid, g, 1, drop)[:5] for g, sd in held(rs, C).items())
    return forge(key.pk, divide(centre(row.unpack(s.shares, 5, row.P), row.P) - known, s.c))


def show(text, play, *drop):
    print(f"{text}:", tries(lambda: play(drop)), "|", tries(lambda: play(())))
    row.memo.clear()


print("attack: rule dropped | rule kept")
print("the family lacks one group, and eight parties forge from their seeds:", cover(True), "|", cover(False))
show("distinct places, one place at all positions of witnesses certifies its own key, and signs under it", repeat, "distinct")
show("exact length, the same in a list of 25 entries with 17 distinct places", longer, "length")
show("last < j in Reveal and j > j0 in Links, two responses on one number give key and forgery", twice, "once", "rise")
show("last < j alone, the same move", twice, "once")
show("last < j alone, one member binds again, two challenges on one nonce", lambda d: split(d, "again"), "once")
show("j > j0 alone, the same two moves", lambda d: (tries(lambda: twice(d)), tries(lambda: split(d, "again"))), "rise")
show("pads on key shares, a false sum cancels the key shares, forgery", rogue, "pads")
show("the test of links, split views, two challenges on one nonce", lambda d: split(d, "split"), "links")
show("one link for each witness, the same with no links sent", lambda d: split(d, "bare"), "count")
show("a Reveal drops the earlier request, the same with links from the next number", lambda d: split(d, "later"), "burn")
show("kid in the label piece, four replays to new runs of a member give equations in its piece", lambda d: returns("replayed", d), "kid")
show("links leave only at Open and Reveal, the challenge is known before any approval", early, "hidden")
show("the pad on a link alone, the same move", early, "lock")
show("the pad on a link alone, split views, two challenges on one nonce", lambda d: split(d, "split"), "lock")
show(f"wrap names the group, the {len(FEW)} parties {' '.join(map(str, FEW))} (no smaller set serves)", wraps, "wrap")
show("vouches of witnesses only, an honest party in no clean group finishes a false key", lambda d: false_key(d, OUTSIDER), "witness")
show("the same at a member of the clean group", lambda d: false_key(d, MEMBER), "witness")
print("outside the model: move | control")
print("a member is restored four times to a state before its Reveal:", returns("restored"), "| not restored:", tries(lambda: returns("live")))
print("its source repeats at four Invites:", returns("repeated"), "| fresh sources:", returns("replayed"))
print("its disk is read, forgery under two keys on these pair keys:", disk("past", keys), disk("future", keys), "| on renewed pair keys:", disk("renewed", pairs("second")))
show("faults in repeats of Commit give the nonce, and one response key and forgery (the rule: one computation for each number)", faults, "cache")
