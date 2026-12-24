"""Four rules of Frazil (proofs/frazil.md, section 7) on the parties of _moulin_tables_points.py, each as a step of the honest party.

Run:  python3 frazil_more_moves.py   (about one minute)

Seeds, points, pads, chains, locks, tables, rows and bundles are real. The gates and the check of a batch are ideal, and floats stand for exact Gaussians.
Digests hash no kid, challenge or offset, an approval serves many lists, and a false showing closes nothing.
The coordinator and the cheater 1 move among four holders. They read messages only, and the judges read the key, the nonce, its mask and the keys of the honest parties.
Each move must fail under all rules and work with its rule dropped.
- free: List tests that each attempt is free. With the rule dropped a listed attempt passes too.
- hidden coin: the coin comes from the seeds. With the rule dropped it is a hash of its name.
- each once, in order: each step of a list is answered once and in order. A request of the text names a number of positions only, so this script adds a field for the first of them,
  with one test for each half of the rule. As in section 3, Mask sets the mark on a kit and does not test it.
- form of w: a commitment has 1,536 places. The text gives no Pick for fewer. With the rule dropped Pick here adds, ranks and hashes as many places as came.
"""
import _moulin_tables_points as base

exec((base.HERE / "moulin_tables_points.py").read_text().split('print("1. Signing')[0])      # the key, check, world, play, until and the judges


class From(int):
    """The number of positions in a request that also names the first of them."""

    def __new__(cls, at, count):
        x = super().__new__(cls, count)
        x.at = at
        return x


class Signer(Party):
    def ksrc(s, label, owner=None): return kval("open", label) if label[0] == "kappa" and "hidden coin" in s.W.drop else super().ksrc(label, owner)

    def start(s, S_, msg, coin, pos):
        listed = [s.items[a] for a, _ in pos if not s.keeps("free") and s.items[a]["state"] == "listed"]
        [x.update(state="free") for x in listed]
        out = super().start(S_, msg, coin, pos)
        [x.update(state="listed") for x in listed]
        return out

    def formed(s, L, reply, count):
        row = lambda n, m: type(reply) is list and len(reply) == n and all(type(x) is int and 0 <= x < m for x in reply)
        ok = row(2, 2 ** 256) if L["kappa"] is None else row(len(L["last"]), s.W.C.P) if s.W.form == 3 else reply is None
        return s.corrupt or ok and 0 <= count <= len(L["pos"]) - L["at"] and (count > 0 or L["last"] != [])

    def step(s, coin, reply, count):
        L = s.lists.get(coin)
        if L is not None and isinstance(count, From):
            if s.keeps("in order") and count.at != L["at"] or s.keeps("each once") and any(i in L["pick"] for i in range(count.at, count.at + count)):
                return s.close(coin)
            L["at"] = count.at
        return super().step(coin, reply, int(count))


def short(pick):
    """Pick on the places that came."""
    def run(mu, w14, seed, fast=True):
        if len(w14) == 1536 and fast:
            return pick(mu, w14, seed)
        b, n = np.frombuffer(hashlib.shake_256(seed).digest(2000), np.uint8), len(w14)
        y = (b[b < 252][:1280] % 9).astype(np.int64) - 4
        w, one, two = (w14 + rd(KEY.A.times(y))[:n]) % 2 ** 14, KEY.off.first14[:, :n].astype(np.int64), KEY.off.second14[:, :n].astype(np.int64)
        score = np.concatenate([PENALTY[(one + w + row + 512) & 1023].sum(1) for row in two])
        for o in np.argsort(score, kind="stable")[:16].tolist():
            w1, ct, c, auto = challenge(mu, (w + one[o % 512] + two[o // 512]) % 2 ** 14)
            if (auto[1:] ** 2).sum() <= FILTER:
                return y + KEY.off.vector(o), w1, ct, c, np.concatenate([auto[:1], 2 * auto[1:]])
    return run


base.Party, PENALTY, KEY.pick = Signer, importlib.import_module("_pick").PENALTY, short(KEY.pick)


def twice(form):
    """An answered attempt is listed again while its first list stays open."""
    def move(drop):
        W, c = world(form, drop, 30 + form)
        R = until(c, [1], 1)
        for n in range(1, 20):
            R2, out = play(c, S0, [(R["pos"][0][0], W.new("kit") if form == 3 else None)], msg=b"m%d" % n)
            if R2 is None:
                return 0
            z = R2["z"][0] if form == 3 else c.response(R2, 0, R["keys"][0])
            if z is not None:
                return key_from(c, R, 0, R["z"][0], R2, 0, z)
    return move


def listed_ahead(form):
    """The coordinator forms the challenge before the request."""
    def move(drop):
        W, c = world(form, drop, 40 + form)
        signed = hit = 0
        while signed < 8:
            pos, coin, msg = c.prepare(1), W.new("coin"), b"m%d" % signed
            kappa, mu = [kval("open", ("kappa", coin, i)) for i in (0, 1)], message_representative(W.K.pk, msg)
            told = c.pick(dict(mu=mu, pos=pos, kappa=kappa, d1=H("list", S0, mu, coin, [(H(a, c.held[a]["w"].tolist()), k) for a, k in pos])), 0)
            R, out = play(c, S0, pos, msg=msg, coin=coin)
            sig = out == [1] and W.K.finish(msg, R["z"][0], *c.pick(R, 0)[1:4])
            signed, hit = signed + bool(sig), hit + (bool(sig) and sig[:48] == told[2])
        return f"{hit} of {signed}" if hit else 0
    return move


def named_again(drop):
    """After a refusal a request names the first position again. The kit is masked again, and released on a false number under the keeper's key that has shown."""
    W, c = world(3, drop, 50)
    refused = opened = 0
    for _ in range(30):
        R, out = play(c, S0, c.prepare(1))
        if out == [0]:
            refused, known = refused + 1, R["more"]
            for t in range(1, 9):
                R["at"] = 0
                if not (c.step(R, From(0, 1), []) and c.step(R, From(1, 0), [(R["D"][0] - t * W.C.P // 9) % W.C.P])):
                    break
                R["bodies"][0]["more"] = known
                if c.open(R, 0):
                    break
            opened += true_z(c, R, 0, R["z"][0])
    assert refused
    return f"{opened} of {refused}" if opened else 0


def no_places(form):
    """A commitment with no places. The challenge is then a hash of the message alone."""
    def move(drop):
        W, c = world(form, drop, 60 + form)
        for n in range(40):
            a, msg = W.new("attempt"), b"m%d" % n
            told = hashlib.shake_256(message_representative(W.K.pk, msg)).digest(48)
            c.held[a] = dict(c.add(a, {j: p.commit(a) for j, p in W.p.items()}), w=np.zeros(0, np.int64))
            for p in W.p.values():
                p.take(a, c.held[a]["w"])
            R = c.start(S0, msg, [(a, W.new("kit") if form == 3 else None)])
            if R is None:
                return 0
            if c.step(R, 1) and (form == 2 or c.step(R, 0)) and c.open(R, 0):
                opened = R["z"][0] - c.pick(R, 0)[0] - c.held[a]["e"] - W.src(("mu", a), 1280, Q)
                return int(((opened - times(sample_in_ball(told), s1)) % Q == 0).all())
        return 0
    return move


print("1. Signing under all rules, three bodies a round")
for form in (3, 2):
    W, c = world(form, (), 20 + form)
    pool, sigs = [], []
    for i in range(8):
        sig, _, pool, _, _ = c.sign(S0, b"m%d" % i, pool, 3)
        sigs.append(sig)
    check(f"{form} rounds, 3 of 4: {sum(map(bool, sigs))} of 8 verify", all(sigs))
W, c = world(3, (), 51)
R = c.start(S0, b"m0", c.prepare(2))
check("requests that name the next position are answered", c.step(R, From(0, 1)) and c.step(R, From(1, 1)) and c.step(R, From(2, 0)) and c.open(R, 0) is not None and shown(c, R, 0))
same = [KEY.pick(R["mu"], c.held[a]["w"], b"%d" % n, fast) for n in range(4) for a, _ in R["pos"] for fast in (True, False)]
check("on all 1,536 places the Pick that reads what came is the Pick of the base", all(x[2] == y[2] and (x[0] == y[0]).all() for x, y in zip(same[::2], same[1::2])))
print("2. Moves: the rule dropped | form | what shows under all rules | what shows with the rule dropped")
for rule, form, what, move in (
        ("free", 3, "coefficients of s1 from two responses on one attempt", twice(3)), ("free", 2, "the same, s1", twice(2)),
        ("hidden coin", 2, "signatures whose challenge was formed before the request, of signatures", listed_ahead(2)), ("hidden coin", 3, "the same", listed_ahead(3)),
        ("each once, in order", 3, "refused responses that open after a position is named again, of refused attempts", named_again),
        ("form of w", 2, "a response on a challenge that is known before the request", no_places(2)), ("form of w", 3, "the same", no_places(3))):
    x, y = move(()), move(rule.split(", "))
    check(f"{rule} | {form} | {what}: {x} | {y}", not x and bool(y) and (y == 1280 or "s1" not in what))
x = [named_again((rule,)) for rule in ("each once", "in order")]
check(f"a position that is named again opens nothing if one half of the rule stays: {x[0]} with the order kept, {x[1]} with once kept", x == [0, 0])
sys.exit(1 if bad else 0)
