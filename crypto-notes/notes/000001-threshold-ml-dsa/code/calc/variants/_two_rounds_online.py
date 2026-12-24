"""Honest runs and plays on the rounds for two_rounds_inputs.py (proofs/moulin-two-rounds.md, the rules of the protocol and those on the store).

Rows with three plays take the kinds in turn: plain at 3 of 3, with helpers at 2 of 3, and any 3 of 4. Delta is the key of an honest speaker.
For any T of N, where labels are new in each listing, a play on Delta ends at two true values v on one attempt, but for one_label, which ends at Delta from two attempts of one list.
"""
import itertools

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import intt, ntt
from _two_rounds_lead import *

COUNT = dict(batches=0, lists=0, opened=0, freed=0, accepted=0, verified=0)
KINDS = dict(p=("plain", 3, 3), h=("helped", 2, 3), a=("any", 3, 4))
inv = lambda x, m: pow(int(x), -1, m)
fresh = lambda W, *shape: W.rng.integers(0, P, shape)


def honest(kind, T, N, size, K=8, S=None, early=True, void=(), thin=False, **form):
    def run(W):
        W.start(kind, T, N, (), early, void, **form)
        W.thin, C = thin, W.prepare(K, who=W.who, S=S)
        left, sets, again = list(C.get("live", ())), itertools.cycle(itertools.combinations(W.who, T)), set()
        COUNT["batches"] += C["ready"]
        while left and C["free"]:
            L = W.two(W.one(C, tuple(left[:size]), S=next(sets) if kind == "any" else None))
            if not L:
                return False
            end, listed, left = W.run(L), left[:size], left[size:]
            seen = {x["a"] for x in L["chain"][:len(L.get("bits", ()))]}
            COUNT["lists"], COUNT["opened"], COUNT["freed"] = COUNT["lists"] + 1, COUNT["opened"] + len(seen), COUNT["freed"] + len(again & seen)
            if end:
                COUNT["accepted"], COUNT["verified"] = COUNT["accepted"] + 1, COUNT["verified"] + bool(end["sig"])
                rest = listed[listed.index(end["a"]) + 1:]
                left, again = rest + left, again | set(rest)
                if None in W.free(L, end["a"], end["seed"]) or not end["true"] or end["raw"] and not end["sig"]:
                    return False
        return C["ready"] and not W.refused and not W.rejected() and not W.twice()
    return run


def same_bytes(W):
    """A signer that is no speaker answers a repeat with the same bytes."""
    C = ready(W, "p", 2)
    L = W.one(C, (0, 1))
    return all(np.array_equal(x, y) for x, y in zip(*(W.two(L, to=[3])["bodies"][3] for _ in range(2))))


def ready(W, kind, K=8, **how):
    W.start(*KINDS[kind], **how)
    return W.prepare(K)


def shows(W, C, found):
    """True if the found lanes are those of honest party 1 at five or more primes."""
    D = W.p[1].batches.get(C["bid"], {}).get("D")
    return D is not None and sum(x is not None and np.array_equal(x, y) for x, y in zip(found, D)) > 4


def ratio(x, y, d): return [(x[i] - y[i]) * inv(d, p) % p if d % p else None for i, p in enumerate(PS)]


def broken(W, C):
    if W.kind == "any":
        return W.twice()
    return any(shows(W, C, ratio(l[1], k[1], v - u)) for x in W.seen.values() for (v, l), (u, k) in itertools.combinations(x.values(), 2))


def second_body(W, kind, how):
    """A second body on one attempt."""
    C = ready(W, kind, 8 if how == "repeat" else 2)
    if how == "repeat":
        for a in range(7):
            L = W.two(W.one(C, (a, a)))
            end = W.run(L)
            if end:
                W.free(L, a, end["seed"]), W.sign(C, (a,))
                break
        return broken(W, C)
    [p.save() for p in W.p.values() if how == "restart"]
    W.sign(C, (0,))
    [p.restart() for p in W.p.values() if how == "restart"]
    W.sign(C, (2 if how == "alias" else 0,))
    return broken(W, C)


def phase(W, kind):
    """The opening of v in six rounds, on an attempt that a list has opened. With helpers the helper is the corrupt party."""
    C = ready(W, kind, 2, bad=(3,) if kind == "h" else (2,))
    W.sign(C, (0,))
    m = W.approve()
    got = {j: W.p[j].other(bid=C["bid"], a=0, m=m) for j in C["holders"]}
    if None not in got.values():
        W.note(C, dict(a=0, pick=pick(KEY.mu(m), rd(C["w"][0]), KEY.offsets)), int(at([0], {j: [x["v"]] for j, x in got.items()}, P)[0][0]))
    return W.twice()


def freed(W, kind, how):
    """A reclaim frees an attempt whose body has opened."""
    C = ready(W, kind)
    for a in (0, 2, 4, 6):
        L = W.two(W.one(C, (a, a + 1)))
        end = W.run(L)
        if how in ("all", "again") and L["bits"][0] == 1:
            W.free(L, a, end["seed"])
            if how == "again":
                W.sign(C, (a + 1,)), W.free(L, a, end["seed"])
            W.sign(C, (a + (how == "again"),))
            break
        if how in ("other", "reject", "unmarked") and L["bits"][0] == 0:
            if how != "unmarked":
                W.free(L, a, L["seeds"][0] if how == "reject" else {g: fresh(W, 2) for g in L["Sp"]})
            W.sign(C, (a + 1,))
            break
    return broken(W, C)


def one_label(W, kind):
    """Two attempts of one list open, and their labels are subtracted."""
    C = ready(W, kind)
    for a in (0, 2, 4, 6):
        L = W.two(W.one(C, (a, a + 1)))
        W.run(L)
        if len(L["bits"]) == 2:
            (v, x), = W.seen[C["bid"], a].values()
            (u, y), = W.seen[C["bid"], a + 1].values()
            return shows(W, C, ratio(x[1], y[1], v - u))


def relisted(W, kind):
    """A dead attempt opens at a later listing. Its label, table and seeds are tried on the locked body of the first one."""
    C = ready(W, kind)
    for a in (0, 2, 4, 6):
        L = W.two(W.one(C, (a, a + 1)))
        end = W.run(L)
        if L["bits"][0] == 1:
            W.free(L, a, end["seed"])
            N = W.two(W.one(C, (a + 1,)))
            W.run(N)
            for seed in (end["seed"], N["seeds"][0]):
                W.read(L, 1, {g: H("chain", L["dg2"], b"", W.state(C, g)["coins_used"][L["coin"]]["own"][a]["s0"] if g in W.bad else seed[g]) for g in L["Sp"]})
            return W.twice()


def replayed(W, kind):
    """The honest speaker restarts, its source repeats, and the coordinator sends it the recorded replies."""
    W.start(*KINDS[kind])
    h, tape, log = W.p[1], [], []
    draw = h.fresh
    h.fresh = lambda: tape.append(draw()) or tape[-1]
    for name in "task begin deal take coin fit summed refuse link linked commit hand enter gamma check opened keys rows ready".split():
        setattr(h, name, lambda f=getattr(h, name), **msg: log.append((f, msg)) or f(**msg))
    C = W.prepare(2)
    W.sign(C, (0,)), h.restart()
    h.fresh = iter(tape).__next__
    if all(f(**msg) for f, msg in log):
        W.sign(C, (0,))
    return broken(W, C)


def internal(m, sig):
    """The stock verifier on mu, which takes strings of any first byte."""
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(KEY.pk).verify_mu(sig, KEY.mu(m))
        return True
    except InvalidSignature:
        return False


def forge(W, kind, how):
    """A signature that no standing approval covers."""
    C, m, every = ready(W, kind, 2 if how == "restart" else 5), b"\0\0never approved", tuple(range(5))
    if how == "restart":
        W.approve(m), [W.p[j].save() or W.p[j].restart() for j in W.good]
        C = W.prepare(5)
    if how == "name":
        W.approve(m, b"another sharing")
    if how == "set":
        W.approve(m, named=(1, 2, 4))
    if how == "retired":
        W.approve(m), [p.retire() for p in W.p.values()]
    if how == "file":
        m = W.approve(b"\xff" + W.rng.bytes(64))
        end = W.sign(C, every, m)
        return bool(end and end["raw"] and internal(m, end["raw"]))
    end = W.sign(C, every, W.approve(), mu=KEY.mu(m)) if how == "mu" else W.sign(C, every, m)
    return bool(end and end["raw"] and KEY.verifies(m, end["raw"]))


def spoiled(W, kind):
    C = ready(W, kind, 6)
    W.p[2].evil["z"] = 1
    L = W.two(W.one(C, tuple(range(6))))
    end = W.run(L)
    return bool(end and end["sig"] and not KEY.verifies(L["m"], end["sig"]))


def power(a, n):
    out = np.array([1, 0, 0, 0, 0])
    for bit in bin(n)[2:]:
        out = fmul(out, out)
        out = fmul(out, a) if bit == "1" else out
    return out


def named(W, kind, how):
    """Challenges are named before round 1, on a coin that the coordinator draws or has seen. A true response follows under one of them."""
    C, rest = ready(W, kind, 7), tuple(range(1, 7))
    L = W.one(C, (0,))
    key = fmul(L["mac"][1][:5], power(L["kappa"][0, :5], P**5 - 2)) if how == "kept" else None
    W.run(W.two(L))
    m, coin = W.approve(), L["kappa"] if how == "used" else fresh(W, len(L["kappa"]), 15)
    aim = {x["a"]: x["pick"][2] for x in view(W, C, b"", rest, KEY.mu(m), coin)[1]}
    L = W.one(C, rest, m, coin=L["coin"] if how == "used" else None)
    if not L:
        return False
    mac = L["mac"] | {1: fmul(coin.reshape(3, 5), key).ravel()} if how == "kept" else None
    if how == "long":
        zero = np.poly1d([j for j in L["S"] if j in W.good], r=True).coeffs[::-1].astype(np.int64)
        t = mulp((coin[0] - L["kappa"][0]) % P, inv(zero[0], P))
        coin = (np.pad(L["kappa"], ((0, len(zero) - len(L["kappa"])), (0, 0))) + np.stack([mulp(t, int(c) % P) for c in zero])) % P
    end = W.run(W.two(L, coin, mac))
    return bool(end and end["true"] and end["x"]["pick"][2] == aim.get(end["a"]))


def early_coin(W, kind):
    """One honest message of round 1 is read alone, under one pad for all its lines. Without helpers it shows the coin, and with them, beside an opened coin, the keys of H5."""
    C, rest = ready(W, kind, 7, bad=(3,) if kind == "h" else (2,)), tuple(range(1, 7))
    B, mac, m = W.state(C, W.bad[0]), None, W.approve()
    if kind == "h":
        L, pair, key = W.one(C, (0,)), W.p[3].store["pair"], {}
        W.run(W.two(L))
        for g, j in ((1, 2), (2, 1)):
            x, k = L["got"][j]["x"], at([j], {0: L["kappa"][0], 3: B["kappa"][0]}, P)[0]
            y = (x[g] - x[0] - mulp((prf5(W, pair[j], B, g) - prf5(W, pair[j], B, "coin") - C["rows"][3]["x"]["coin"] * (j == 1))[0] % P, weigh(3, (1, 2, 3), P))) % P
            point = fmul((mulp(y, inv(weigh(j, (1, 2, 3), P), P)) + k)[:5] % P, power(k[:5], P**5 - 2))
            key[g] = at([0], {j: point, 3: B["keys"][g][1]}, P)[0]
        coin, use, S = fresh(W, 1, 15), None, None
    else:
        j, use, S = (3, 0, None) if kind == "p" else (1, 0, (2, 3, 4))
        x = W.one(C, (0,), coin=0, to=[j])["got"][j]["x"]
        a, b = (l for l in (1, 2, 3) if l != j)
        point = mulp((x[0] - x[1]) % P, (j - a) * (j - b) * inv(a * b + a + b, P) % P)
        zero = at([0], {j: point, 2: B["kappa"][0]}, P)[0]
        coin = np.stack([zero, mulp((B["kappa"][0] - zero) % P, inv(2, P))])
    aim = {x["a"]: x["pick"][2] for x in view(W, C, b"", rest, KEY.mu(m), coin)[1]}
    L = W.one(C, rest, m, S=S, coin=use)
    if kind == "h":
        mac = {g: (L["mac"][g] + fmul(((coin - L["kappa"]) % P).reshape(3, 5), x).ravel()) % P for g, x in key.items()}
    end = W.run(W.two(L, coin, mac))
    return bool(end and end["true"] and end["x"]["pick"][2] == aim.get(end["a"]))


def tries(W, kind):
    """Five false coins, each on a list of its own."""
    C = ready(W, kind, 6)
    return any(W.two(W.one(C, (a,)), fresh(W, 1, 15)) for a in range(5))


def second_form(W, kind):
    """A value of the coin plus P, inside 44 bits, gives another challenge, which is answered."""
    C = ready(W, kind)
    for a in range(8):
        L = W.one(C, (a,))
        k = np.flatnonzero(L["kappa"][0] + P < 2**44) if L else ()
        if len(k):
            coin = L["kappa"].copy()
            coin[0, k[0]] += P
            end = W.run(W.two(L, coin))
            if end and end["true"] and end["x"]["pick"][2] != view(W, C, b"", (a,), L["mu"], L["kappa"])[1][0]["pick"][2]:
                return True


def late_message(W, kind):
    """The message is picked once the coin has opened."""
    C = ready(W, kind, 6)
    L, m = W.one(C, tuple(range(6))), W.approve()
    end = W.run(W.two(L, m=m))
    return bool(end and end["raw"] and KEY.verifies(m, end["raw"]))


def twice_answered(W, kind):
    """Party 1 answers a false polynomial that meets its own point, and then the true one. An accept opens both of its points of z."""
    C = ready(W, kind)
    for a in range(8):
        L, t = W.one(C, (a,)), fresh(W, 15)
        if not L:
            return False
        false = L["kappa"] if kind == "h" else (L["kappa"] + np.stack([-t, t])) % P
        F = W.two(L, fresh(W, 1, 15) if kind == "h" else false, to=[1])
        end = F and F["chain"] and W.run(W.two(L))
        if end:
            z = (F["bodies"][1][0][7 * (1 + LN * len(L["Sp"])):][:1280] - short(1280, Q, "z", F["dg2"], a, end["seed"][1])) % Q
            d = ntt((end["x"]["pick"][3] - F["chain"][0]["pick"][3]) % Q)
            if d.all():
                point = intt(ntt(((end["pts"][1] - z) % Q).reshape(5, 256)) * np.array([inv(x, Q) for x in d]) % Q).ravel() % Q
                return np.array_equal(centre(at([0], {1: point, 2: W.p[2].store["s1"]}, Q)[0], Q), KEY.s[:1280])


def few(W, seed, second=False):
    """Plain, 4 of 4 with f = 1, and nobody is corrupt: three parties sign, as the set that prepares or as a second set in the task."""
    W.start("plain", 4, 4, ())
    C, m = W.prepare(6, who=W.who if second else (1, 2, 3), S=(2, 3, 4) if second else None), b"\0\0three of four"
    [W.p[j].approvals.append((b"sharing", m, None)) for j in C["S"]]
    end = C["ready"] and W.sign(C, tuple(range(6)), m)
    return bool(end and end["raw"] and KEY.verifies(m, end["raw"]))


def outside(W, seed):
    """Plain, 3 of 4: a set with no honest speaker gives a label with no zero label in it."""
    W.start("plain", 3, 4)
    C = W.prepare(2, who=W.who)
    L = W.two(W.one(C, (0,), S=(2, 3, 4)))
    if not L:
        return False
    v, labels, _ = W.read(L, 0, {})
    return shows(W, C, ratio(labels[1], np.zeros((7, LN), np.int64), v))


def stayed(W, seed):
    """With helpers, 2 of 3: the helper answers as a signer beside the corrupt one, so its pads are known."""
    C = ready(W, "h", 2)
    L = W.two(W.one(C, (0,), S=(2, 3)))
    if not L:
        return False
    k, found = 1 + 2 * LN, []
    for i, p in enumerate(PS):
        y = (L["bodies"][3][0][k * i:k * i + k] + gen(W.p[2].store["pair"][3], p, ("body", L["dg2"], 0)).integers(0, p, k)) % p
        found.append(at([0], {3: y[1:1 + LN] * inv(y[0], p) % p, 2: W.state(C, 2)["lane"][i][1][:LN]}, p)[0] if y[0] else None)
    return shows(W, C, found)


def beside(W, seed):
    """With helpers, 2 of 3: the helper is the corrupt party, and honest signer 2 answers on the set of the two, so its pads are known. The coordinator adds the part of the helper to the coin."""
    W.start("helped", 2, 3, (3,))
    C = W.prepare(2)
    L = W.one(C, (0,), S=(2, 3), to=[2])
    L = L and W.two(L, (L["got"][2]["x"][:2] - gen(W.p[3].store["pair"][2], P, (L["dg1"],)).integers(0, P, (2, 15)) + np.stack([mulp(W.state(C, 3)["kappa"][L["coin"]], c % P) for c in (-2, 1)])) % P)
    if not L:
        return False
    k, found = 1 + 2 * LN, []
    for i, p in enumerate(PS):
        y = (L["bodies"][2][0][k * i:k * i + k] - gen(W.p[3].store["pair"][2], p, ("body", L["dg2"], 0)).integers(0, p, k)) % p
        found.append(at([0], {2: y[1:1 + LN] * inv(y[0], p) % p, 3: W.state(C, 3)["lane"][i][1][:LN]}, p)[0] if y[0] else None)
    return shows(W, C, found)


def untested(W, seed):
    """With helpers, 2 of 3, beside a corrupt signer: the body of signer 1 on the set (1,) is a label on a false v, so the row of another digit opens."""
    C = ready(W, "h")
    me, k = W.state(C, 2), 1 + 2 * LN
    for a in range(8):
        L = W.one(C, (a,), S=(1,))
        L = L and W.two(L, kappa=L["kappa"][:1] * np.array([[1], [0]]))
        if not L:
            return False
        x, b, ident = L["chain"][0], L["bodies"][1][0], (C["rid"], a)
        half = [int(b[k * i]) * inv(2, p) % p for i, p in enumerate(PS)]
        v = int(crt(half))
        top = walk((ident, 1), C["made"][a]["table"][1], v, np.array([(b[k * i + 1:k * i + 1 + LN] - half[i] * me["lane"][i][1][:LN]) % p for i, p in enumerate(PS)]))
        d = v * G // M
        s1 = (C["made"][a]["rows"][1][d] - cover((ident, 1), d, 1, top) - cover((ident, 2), d, 1, me["seeds"][a]["top"][d])) % P
        part = at([0], {1: (b[7 * k:] - short(1280, Q, "z", L["dg2"], a, s1)) % Q, 2: (me["hat"][a] + times(x["pick"][3], W.p[2].store["s1"])) % Q}, Q)[0]
        W.released += [(C["bid"], a, C["engine"].passes(a, x["pick"][3]))] * np.array_equal(part, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q)
    return W.rejected()


def line(W, asked, part, weight, own, m, shape, *label):
    """The value at 0 of lines through the point own at 5, from a sum of honest messages less the pads with party 5 and with a stranger."""
    total, scale = 0, 0
    for j, S in asked:
        pads = sum(part(gen(W.p[5].store["pair"][j] if l == 5 else b"", m, label).integers(0, m, shape)) for l in S if l >= 5)
        w = weight(j, S) * j * inv(5, m) % m
        total, scale = total + obj(part(j)) - obj(pads) - w * obj(own), scale + weight(j, S) - w
    return total * inv(scale % m, m) % m if scale % m else None


def apart(W, C, asked, coin):
    """Honest parties, each on the set that it is told, with party 5 corrupt. The coin and then v are solved from their messages."""
    m, B = W.approve(), W.state(C, 5)
    one = {j: W.one(C, (0,), m, S=S, coin=coin, to=[j]) for j, S in asked}
    if None in one.values():
        return
    L = next(iter(one.values()))
    part = lambda x: one[x]["got"][x]["x"][0] if isinstance(x, int) else x[0]
    zero = line(W, asked, part, lambda j, S: weigh(j, S, P), B["kappa"][coin], P, (2, 15), L["dg1"])
    kappa = np.array([zero, (obj(B["kappa"][coin]) - zero) * inv(5, P) % P], np.int64)
    two = {j: W.two(x, kappa) for j, x in one.items()}
    if None in two.values():
        return
    L, v = next(iter(two.values())), []
    x, k = L["chain"][0], 1 + LN * len(L["Sp"])
    w, where = weights(x), C["idx"][0]
    F = (2 * (obj(w) @ B["phi"][where]) + P) // (2 * P)
    for i, p in enumerate(PS):
        part = lambda y: two[y]["bodies"][y][0][k * i] if isinstance(y, int) else y[0]
        v.append(line(W, asked, part, lambda j, S: weigh(j, S, p), int((B["rho"][i][where] + B["pub"][i][where]) @ w + F) % p, p, k, "body", L["dg2"], 0))
    if None not in v:
        W.note(C, x, int(crt(v)) * P // M)


def sets(W, seed, T, N, corrupt, one, two):
    """Any T of N: two sets answer on one attempt."""
    W.start("any", T, N, (corrupt,))
    C = W.prepare(2)
    for coin, S in enumerate((one, two) if C["ready"] else ()):
        apart(W, C, [(j, S) for j in S[:2]], coin) if 6 in S else W.sign(C, (0,), S=S, coin=coin)
    return W.twice()


def ring(W, seed):
    """Any 4 of 5: each honest party is told another set."""
    W.start("any", 4, 5, (5,))
    C = W.prepare(2)
    apart(W, C, [(j, tuple(sorted({j, j % 4 + 1, (j - 2) % 4 + 1, 5}))) for j in (1, 2, 3, 4)], 0)
    return bool(W.seen)


on = lambda f, *a, kinds="pha": [lambda W, k=k: f(W, k, *a) for k in kinds]
FOUR = ("S from the record", "helper refuses", "erasure at H3", "helper erases")
TABLE = (("sizes", "A, f against T and N: two values v", on(sets, 3, 5, 5, (1, 2, 5), (3, 4, 5), kinds="aa")),
         ("T or more prepare", "A, a plain batch has T or more parties: a signature from three parties at T = 4, with nobody corrupt", on(few, kinds="pp")), ("one set", "A, a plain task names one set: the same", on(few, True, kinds="pp")),
         ("restart drops batches", "A, a restart drops the batch: Delta", on(second_body, "restart")), ("restart drops approvals", "A, it drops approvals: an old approval signs", on(forge, "restart")),
         ("new nonce", "A, a kept nonce is refused: Delta", on(replayed, kinds="ph")), ("key file ends batches, key file ends approvals", "A, a key file ends batches and approvals: a retired committee signs", on(forge, "retired")),
         ("named set", "A, a named set is compared: a set that no approval names signs", on(forge, "set")),
         ("S from the record", "B, S comes from the record: Delta", on(outside, kinds="pp")),
         ("S from the record, erasure at H3", "A and B, beside a corrupt helper, that rule and the erasure at H3: Delta", on(beside, kinds="hh")),
         ("S from the record, erasure at H3", "A and B, beside a corrupt signer, the same two: a rejected response", on(untested, kinds="hh")),
         (", ".join(FOUR), "A and B, beside a corrupt signer, that rule, the refusal of a helper and both erasures: Delta", on(stayed, kinds="hh")),
         ("size of S", "B, the size of S: two values v", on(sets, 4, 5, 5, (1, 2, 5), (3, 4, 5), kinds="aa")), ("S rises", "B, S rises: the same", on(sets, 4, 5, 5, (1, 2, 5, 5), (3, 4, 5, 5), kinds="aa")),
         ("S among the holders", "B, S holds holders only: the same", on(sets, 4, 5, 5, (1, 2, 5, 6), (3, 4, 5, 6), kinds="aa")),
         ("all signers mark", "B, all signers mark: the same", on(sets, 3, 4, 2, (1, 2, 3), (2, 3, 4), kinds="aa")),
         ("S in dg1", "B, dg1 reads S: v opens on four requests that differ", on(ring, kinds="aa")),
         ("approval", "B, the approval: a forgery", on(forge, "none")), ("approval names the sharing", "B, it names the sharing: a forgery", on(forge, "name")),
         ("first byte", "B, the first byte: a string that begins with 255 is signed", on(forge, "file")), ("mu", "B, mu is formed: a forgery", on(forge, "mu")),
         ("each once", "B, each attempt once: Delta", on(second_body, "repeat")), ("of the batch", "B, attempts of the batch: Delta", on(second_body, "alias")),
         ("free attempts", "B, attempts are free: Delta", on(second_body, "plain")), ("marks on all attempts", "B, a speaker marks all: Delta", on(freed, "unmarked")),
         ("free coin", "B, the coin is free: a response under a challenge that was named first", on(named, "used")),
         ("place for each value", "B, a place for each value under the pad of round 1: the same", on(early_coin)),
         ("own place kept back", "B, g sends nothing at its own place: the same", on(named, "kept", kinds="hh")), ("test of H5", "B, the test of H5: the same", on(named, "false", kinds="hh")),
         ("own point", "B, the own point: the same", on(named, "false", kinds="pa")), ("count of coefficients", "B, f + 1 coefficients: the same", on(named, "long", kinds="pa")),
         ("under P", "B, values under P: a second form of the coin moves the challenge", on(second_form)),
         ("round 2 reads the record", "B, round 2 reads the record: a message that was picked after the coin is signed", on(late_message)),
         ("answer once", "B, one answer for a coin: s_1", on(twice_answered, kinds="pa")), ("draws read the attempt", "A and B, draws read the attempt: Delta", on(one_label)),
         ("own accept seed", "B, a reclaim shows the own accept seed: Delta", on(freed, "other", kinds="pa") + on(freed, "reject", kinds="ha")), ("later attempts only", "B, only later attempts are freed: Delta", on(freed, "all")),
         ("reclaim once", "B, one reclaim for a list: Delta", on(freed, "again")), ("one online phase", "B, no other online step: two values v", on(phase)),
         ("tests of Assemble", "B, the tests of Assemble, the bound on hints among them: a false signature goes out on the first 55 hints", on(spoiled)))
IDLE = (("key file ends batches", "the end of batches alone", on(forge, "retired", kinds="h")), ("key file ends approvals", "the end of approvals alone", on(forge, "retired", kinds="h")),
        ("draws read dg1", "dg1 in the draws", on(relisted, kinds="aa")), ("a failure drops the batch", "the drop after a failed test of H5", on(tries, kinds="h")),
        ("answer once", "one answer for a coin, with helpers", on(twice_answered, kinds="h")),
        ("S from the record", "S from the record alone, with helpers", on(beside, kinds="h") + on(untested, kinds="h")), ("erasure at H3", "the erasure at H3 alone", on(beside, kinds="h") + on(untested, kinds="h"))) + tuple(
            (", ".join(x for x in FOUR if x != y), "three of the four rules on helpers, for Delta beside a corrupt signer, with '%s' kept" % y, on(stayed, kinds="h")) for y in FOUR)
HONEST = [honest("plain", 3, 3, 5), honest("plain", 3, 4, 3, early=False, void=(2,)), honest("plain", 5, 5, 3, thin=True), honest("helped", 2, 3, 5, 8), honest("helped", 2, 5, 3, S=(2, 5)),
          honest("helped", 3, 5, 5), honest("helped", 3, 7, 3, S=(5, 6, 7), void=(0,), thin=True), honest("helped", 2, 6, 4), honest("any", 3, 4, 5, 8), honest("any", 4, 5, 3, early=False),
          honest("any", 5, 7, 3, void=(1,), thin=True), same_bytes]
