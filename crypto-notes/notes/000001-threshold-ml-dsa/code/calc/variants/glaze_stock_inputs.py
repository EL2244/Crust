"""Glaze on stock pieces as messages, with the tests of Table S of proofs/glaze.md.

Run: python3 glaze_stock_inputs.py   (under a minute)
A dealer, holders and their stores. The pool and the proofs are ideal, and blocks take the steps of _glaze_inputs.py with T - 1 proofs.
Moves on the key run at full size, at 3 of 3. In the other moves, at 3 of 3 and 3 of 4, values are linear forms and kappa is a hash of the rest and B, so they show a release and no leak from it.
No row for these pieces stands in proofs/glaze.md, so the rows are inputs of this script and no theorem covers them: widths, B and level at 5 of 5, and a wider row at 8 of 8.
Moves on the key take the widths of 5 of 5, with B = 0.2 or 0.21 and level 866.
"""
import sys

from _glaze_inputs import *

ROWS.clear()
for T, N, name in ((3, 3, 0), (3, 4, 0)):
    ROWS[T, N] = dict(form="stock", name=name, T=T, N=N, f=T - 1, n=2, K=2, level=866, B=0.2, dev=(107500, 21750), grid=1, size=0)
# The tests of blocks have their plays in glaze_ramp_inputs.py.
BASE = set("approved, approved key, approved set, one content, one proof, one answer, first window, pairs, own pair, link sum, window, replies, verifiers, order, roots, places, proof, label pool, label content, label attempt, label list, memory only, listed pair, own bytes, one store each, programs named".split(", "))
BUILD = list(ROWS.values()) + [ROWS[3, 3] | dict(name=1, B=0.21)]


class Dealer(Party):
    must, build = Signer.must, BUILD

    @step("row", "seed", "eta?", "pieces?")
    def deal(s, row, seed, eta=4, pieces=()):
        """Row and seed come from its caller. It gives one entry for each private link, and the public key."""
        n, a = s.net, s.net.alg
        s.need(row_at_the_deal=row in s.build)
        key, real = n.F(seed, "deal", row if s.keeps("row in stream") else (row["T"], row["N"])), isinstance(a, Vectors)
        src = {U: n.F(key, "piece", U if s.keeps("own place") else 0, size=64) for U in holders(row)}
        piece = {U: a.stock(x) if real else n.stream(x, 1, "piece") for U, x in src.items()}
        if not s.keeps("eta"):
            piece = {U: np.clip(x, -eta, eta) for U, x in piece.items()}
        if not s.keeps("no import"):
            piece |= dict(pieces)
        real or n.pieces.update({src[U]: x[0] for U, x in piece.items()})
        n.tell(*(x for U, x in src.items() if not set(U) <= n.good))      # the cheaters get each piece that one of them holds
        A = n.F(key, "rho")
        t = a.image(A, sum(piece.values())) if real else n.stream(key, 1, "image")
        out = {}
        for i in range(1, row["N"] + 1):
            share = {S: a.split([(len(set(U) & set(S)), x) for U, x in piece.items() if i in U], [], row) for S in sets(row, i)}
            kappa = {S: a.check(x[1], row) for S, x in share.items()}
            s.must(None not in kappa.values())
            n.checked.update({(H(A, n.enc(t)), i, S): (kappa[S], n.enc(x)) for S, x in share.items()})
            out[i] = dict(row=row, A=A, t=t, share={S: x[0] for S, x in share.items()}, rest={S: x[1] for S, x in share.items()}, kappa=kappa,
                          pair={j: n.F(key, "pair", min(i, j), max(i, j)) for j in range(1, row["N"] + 1) if j != i})
        return out


class Holder(Pooler):
    build = BUILD

    @step("row", "A", "t", "share", "kappa", "pair", "rest?")
    def take(s, **entry):
        s.need(all_numbers=entry["row"] in s.build)
        s.corrupt and s.net.show(entry)
        entry["kid"], entry["tested"] = H(entry["A"], s.net.enc(entry["t"])), (entry["row"]["dev"], entry["row"]["B"])      # the numbers of the key check stay with the entry
        s.keys[entry["kid"]] = entry
        return entry["kid"]

    def common(s, key, G): return key["pair"][sum(G) - s.name]

    def public(s, key):
        a = s.net.alg
        total = np.concatenate([np.zeros(2816, np.int64), key["t"]]) if isinstance(a, Vectors) else key["t"]
        return a.public(key["A"], total, key["row"]) | dict(row=key["row"])

    @step("kind", "kid", "S", "B", "level?")
    def admit(s, kind, kid, S, B, **copy):
        s.must(kid in s.keys and S in s.keys[kid]["kappa"])
        key, a = s.keys[kid], s.net.alg
        if s.forms("build at List"):      # the row of the key names a row of the build
            own = [x for x in s.build if all(x[k] == key["row"][k] for k in ("form", "name", "T", "N"))]
            s.must(own)
            key = key | dict(row=(own + [key["row"]])[0])
        row = key["row"] if s.forms("numbers") else key["row"] | copy
        s.need(kept_numbers=(row["dev"], row["B"]) == key["tested"])      # the clause of (V1) on the row that tested the key
        rest = key["share"][S] / a.scale(row) if isinstance(a, Vectors) else key["share"][S]
        rest = rest if s.keeps("rest") else key["rest"][S]
        s.must(any(key["kappa"][S]), any(s.net.enc(rest)))      # section 5 of specs/glaze.md refuses a zero kappa or rest
        name = s.fresh()
        s.runs[name] = dict(key=key, row=row, S=S, B=B, K=row["K"], count=B * row["K"], at="pool", others=[j for j in S if j != s.name], entry=dict(share=key["share"][S], rest=rest, kappa=key["kappa"][S]))
        return name


class Ideal(Pool):
    def make(L):
        """The built pool as one ideal step: true coins, one list, one toss and true links."""
        n, row = L.net, L.K.row
        L.run = L.K.ask(L.S, "admit", lambda j: dict(kind="pool", kid=L.K.kid, S=L.S, B=L.B) | L.task)
        rs, rid = {j: L.p[j].runs[L.run[j]] for j in L.S}, n.rng.bytes(32)
        count = L.B * row["K"]
        E = [exponential(n.rng.choice([1, -1], row["n"] + 2), row["n"], far(row)) for _ in range(count)]
        n.true.update({(rid, k): e for k, e in enumerate(E)})
        num = n.rng.integers(0, P, (len(L.S), count, 1 + LINK))
        num[0, :, 0] += E - num[:, :, 0].sum(0)
        for x, (j, r) in zip(num, rs.items()):
            r.update(rid=rid, th=rid, nonce=rid, coin=np.array([n.hidden(int(v), L.p[j].corrupt) for v in x.flat], object).reshape(x.shape))
        entries = {j: L.p[j].leaves(r) for j, r in rs.items()}
        for j, r in rs.items():
            r["list"], r["at"] = entries, "blocks"
            L.p[j].toss(r, {i: y["secret"] for i, y in rs.items()})
            r["links"] = [[int(num[:, k, 1 + t].sum() + r["lam"][t] * E[k]) % P for t in range(LINK)] for k in range(count)]
        return L


def dealt(net, row, C, seed=None, build=None, dealer=None, **copy):
    """build and dealer give the one row of a second build at the holders and at the dealer."""
    K, D = Group(net, row, C, Holder), Dealer(net, 0)
    for p in K.p.values() if build else ():
        p.build, K.row = [build], build
    D.build = [dealer] if dealer else BUILD
    out = D.deal(row=row, seed=seed or net.rng.bytes(32), **copy)
    if out is None:
        raise Stop
    K.kid = set(K.ask(K.p, "take", lambda j: out[j]).values()).pop()
    return K


def signing(K, tries=12, judge=won, **a):
    for _ in range(tries):
        list(Ideal(K, range(1, K.row["T"] + 1), **a).make().sign(b"m"))
        if judge(K.net):
            return True


def unchecked(net):
    """True if an honest holder answered on a row at whose B the dealer did not check its share."""
    return any(net.alg.check(r["entry"]["rest"], r["row"]) != r["entry"]["kappa"] for _, r, *_ in net.answers)


def play(body, *a, sizes=((3, 3), (3, 4))):
    def run(net, size):
        try:
            return body(net, ROWS[size], (2, 3), *a)
        except Stop:
            return False
        finally:
            net.met -= BASE
    return [lambda net, x=x: run(net, x) for x in sizes]


def hidden(K):
    """The image of the hidden piece at N = T, from the entries of the cheaters."""
    a, e = K.net.alg, [K.p[c].keys[K.kid] for c in K.C]
    return e[0]["A"], (e[0]["t"] - sum(a.image(x["A"], x["share"][1, 2, 3]) for x in e)) % a.q, e[0]["share"][1, 2, 3]


def found(net, row, C, how):
    """Full size. Gives True if the cheaters compute a short vector with the image of the hidden piece."""
    a = net.alg = Vectors(net)
    seed, old, rho = net.rng.bytes(32), a.stock(net.rng.bytes(64)), net.rng.bytes(32)
    A, t, guess = hidden(dealt(net, row, C, seed, **dict(eta=dict(eta=0), brought=dict(pieces={(1,): old})).get(how, {})))
    if how == "eta":
        guess = 0 * guess
    if how == "rows":      # the dealer's source repeats, and party 1 is corrupt in the second deal
        K = dealt(net, BUILD[2], (1, 2), seed)
        guess = K.p[1].keys[K.kid]["share"][1, 2, 3]
    if how == "brought":      # the piece is also a stock key under the matrix of rho, whose whole image is known
        D, b = a.ml.expand_a(a.ps, A) - a.ml.expand_a(a.ps, rho), np.stack([a.ml.ntt(x, a.ml.ZETAS) for x in ((t - a.image(rho, old)) % a.q).reshape(6, 256)])
        M = np.concatenate([D[:5], b[:5, None]], 1).astype(object) % a.q
        for c in range(5):
            M[c] = M[c] * np.array([pow(int(x), -1, a.q) for x in M[c, c]], object) % a.q
            for r in set(range(5)) - {c}:
                M[r] = (M[r] - M[r, c] * M[c]) % a.q
        s1 = a.ml.centred(np.concatenate([a.ml.intt(x.astype(np.int64), a.ml.ZETAS) for x in M[:, 5]]))
        guess = np.concatenate([s1, a.ml.centred(t - a.image(A, np.concatenate([s1, np.zeros(1536, np.int64)])))])
    return abs(guess).max() <= 4 and (a.image(A, guess) == t).all()


def written(net, row, C, field, to=1):
    """The store of the honest holder is damaged, which no cheater can do. A field takes a false value, or zero."""
    K = dealt(net, row, C)
    store = wire(K.p[1].save())
    store["keys"][K.kid][field] = dict.fromkeys(store["keys"][K.kid][field], bytes([to]) * 32 if field == "kappa" else np.array([Lin(to)], object))
    K.p[1].restart(), K.p[1].load(store)
    return signing(K)


def outside(net):
    """True if an honest holder answered on a sum of scores outside the window of the row in ROWS, which the first build holds."""
    return any(not inside(ROWS[r["row"]["T"], r["row"]["N"]], sum(map(net.val, x["asked"].values()))) for _, r, x, *_ in net.answers)


OTHER = dict(B=(dict(B=0.06), unchecked), level=(dict(level=0), outside))      # a changed number, and the judge of a release under it


def rebuilt(net, row, C, number):
    """The stores load under a later build with another B or level."""
    K, (patch, judge) = dealt(net, row, C), OTHER[number]
    K.row = row | patch
    for p in K.p.values():
        store, p.patch, p.build = p.save(), patch, [K.row]
        p.restart(), p.load(store)
    return signing(K, judge=judge)


def second(net, row, C, where, number="B"):
    """A second build with another B or level at the holders, or with another B at dealer and holders, whose caller names the first B. Or one with another level at the dealer."""
    if where == "dealer":
        return signing(dealt(net, row | dict(level=0), C, dealer=row | dict(level=0)), judge=outside)
    patch, judge = OTHER[number]
    return signing(dealt(net, row, C, build=row | patch, dealer=row | patch if where == "both" else None), judge=judge)


def asked(net, row, C):
    """The request for a pool names a lower level, and the coordinator calls attempts by it."""
    K = dealt(net, row, C)
    K.row = row | dict(level=0)
    return signing(K, judge=outside, task=dict(level=0))


def honest(net, row, C):
    K = dealt(net, row, C)
    for p in K.p.values():
        store = p.save()
        p.restart(), p.load(store)
    return not signing(K, 6) and not unchecked(net) and not outside(net) and len(net.answers) >= 2 and not net.refused


one = dict(sizes=((3, 3),) * 2)
TABLE = (("own place", "bytes of its own for each piece: the key shows", play(found, "place", **one)),
         ("row in stream", "the row in the stream of the deal, under a repeated seed: the same", play(found, "rows", **one)),
         ("eta", "the range from the format, where the caller names 0: the same", play(found, "eta", **one)),
         ("no import", "no piece from outside, where the caller brings an earlier key: the same, by linear algebra", play(found, "brought", **one)),
         ("numbers", "no number from a request, against a lower level: a release outside the window of the row", play(asked)),
         ("all numbers, build at List", "all numbers of the row are compared, and List takes them from the build, where the dealer runs a second build with a lower level: a release outside the window of the holders' row", play(second, "dealer")),
         ("all numbers", "all numbers of the row are compared, where holders run a second build with a lower level: a release outside the window of the dealt row", play(second, "holders", "level")),
         ("row again", "the row at a load, under a later build with a lower level: the same", play(rebuilt, "level")),
         ("all numbers, kept numbers", "all numbers are compared, and List tests the kept numbers of the key check, where holders run a second build with another B: a release under another B than that of the key check", play(second, "holders")),
         ("row again, kept numbers", "the row at a load, and the kept numbers, under a later build with another B: the same", play(rebuilt, "B")),
         ("row at the deal, all numbers, kept numbers", "a row of the build at the dealer, all numbers at the holders and the kept numbers, where the caller names the B of no row: the same", play(second, "both")),
         ("tag", "the tag of the store, on a damaged store: a release on a false kappa or share", play(written, "kappa") + play(written, "share")),
         ("tag, rest", "the tag, and the rest from the share, on a damaged store: a release on a false rest", play(written, "rest")))
IDLE = (("rest", "the rest from the share", play(written, "rest")), ("row at the deal", "the row at the dealer", play(second, "both")), ("build at List", "the numbers from the build at List", play(second, "dealer")),
        ("kept numbers", "the kept numbers at List", play(second, "holders") + play(rebuilt, "B") + play(second, "both")),
        ("tag, rest", "the tag and the rest from the share, where kappa or the rest turns to zero", play(written, "kappa", 0) + play(written, "rest", 0)),
        ("tag", "the tag, where the share turns to zero and the rest with it", play(written, "share", 0)))

if __name__ == "__main__":
    held = []
    def check(text, ok): held.append(bool(ok)); print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, play(honest), World)
    one_kept = [bool(p(World(i, set(rules.split(", ")) - {k}))) for rules, _, plays in TABLE if ", " in rules for k in rules.split(", ") for i, p in enumerate(plays)]
    check("the plays of rows with several rules, while one of them is kept: %d of %d" % (sum(one_kept), len(one_kept)), not any(one_kept))
    net = World(5, real=True)
    a = net.alg
    for dev, B, text, want in (((115000, 20500), 0.089, "the row for Gaussian pieces", lambda x: x == 0), ((115000, 23500), 0.1122, "the wider row", lambda x: x >= 390)):
        good = sum(a.check(a.stock(net.rng.bytes(64)).astype(float), dict(T=8, dev=dev, B=B)) is not None for _ in range(400))
        check("stock pieces that pass the key check at 8 of 8 on %s: %d of 400" % (text, good), want(good))
    late = [a.check(x / a.scale(r), r | dict(B=0.06)) for r in list(ROWS.values()) for p in dealt(World(6, real=True), r, ()).p.values() for key in p.keys.values() for x in key["share"].values()]
    check("shares at 3 of 3 and 3 of 4 that pass the key check at the B of the second build: %d of %d" % (sum(x is not None for x in late), len(late)), not any(late))
    row = ROWS[5, 5] = dict(form="stock", name=0, T=5, N=5, f=4, n=12, K=8, level=2394, B=0.0943, dev=(107500, 21750), grid=1, size=0)
    BUILD.append(row)
    K, count = dealt(net, row, ()), dict(calls=0, signed=0, verified=0, forged=0, short=0)
    key = K.p[1].public(K.p[1].keys[K.kid])
    while count["signed"] < 8:
        L, msg = Ideal(K, range(1, 6)).make(), net.rng.bytes(8)
        for b, k, z in L.sign(msg):
            c = L.p[1].runs[L.run[1]]["blocks"][b]["c"][k]      # the pick is public
            sig = a.combine(key, c, list(z.values()))
            count["calls"] += 1
            count["short"] += bool(a.combine(key, c, list(z.values())[1:]))
            if sig:
                count["signed"] += 1
                count["verified"] += a.ml.stock_verify(a.ps, key["pk"], b"", msg, sig)
                count["forged"] += a.ml.stock_verify(a.ps, key["pk"], b"", msg + b"x", sig)
    check("full size at 5 of 5: %s" % count, count["verified"] == count["signed"] and count["forged"] == count["short"] == 0 and not net.refused)
    sys.exit(0 if all(held) else 1)
