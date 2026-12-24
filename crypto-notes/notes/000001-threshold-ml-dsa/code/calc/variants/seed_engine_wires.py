"""Three rules of the engine on seeds at full size, each move under the rule and without it: addresses of carried wires, lasting wires at loose places, masks of tags.

Run: python3 seed_engine_wires.py
Seeds, pads, Join, rounds, link, folds and Verdict run on points. Pair keys are given, a dealer gives the points of the signing key, and lasting tag keys
are drawn from the seeds under a name of their own.
Addresses, on cores with the hash left alone: a batch keeps a nonce and a joint mask, and a second one carries a wire as its nonce into a difference with a
new block. Signers then open the wire that this batch carried. Their own masks, the dithers, Top and the opening of the block are left out, and the challenge
is hashed from the last digest and the message. Joint masks belong to rows with I > 1, such as W = 72 and I = 4 at f = 8. These widths run here at f = 1
and 2, and the move needs 9 to divide W.
Tags: the secret rounding runs whole, on uniform entries, and Top opens w1 and tests its tags. Their keys are fresh for each attempt, as in the file of
the rounding, or lasting, as leaders may take them. A key on 6,144 bits has 20 elements of GF(2^320).
A move reads messages, replies and the state of the corrupt parties. The guesses on one attempt are separate runs of Top, so their count gives a chance.
"""
import sys

from _fips204 import centre, sample_in_ball
from _seed_programs import *

done, rng = [], np.random.default_rng(7)
passed = lambda out, who: all(not isinstance(out[j], str) for j in who)
why = lambda out, who: ", ".join(sorted({out[j] for j in who if isinstance(out[j], str)}))
reply = lambda seen, name, j: next(r[1][j][name] for r in seen.values() if isinstance(r[1][j], dict) and name in r[1][j])


def say(name, ok, text):
    done.append(bool(ok))
    print("ok  " if ok else "FAIL", name + ":", text, flush=True)


def deal(x, keys):
    more = rng.integers(0, Q, (keys.f, len(x)))
    return {j: (x + sum(r * j**(i + 1) for i, r in enumerate(more))) % Q for j in keys.all}


print("The address of a carried wire")
A = expand_a(H("rho", size=32))


def items(S, W, digits):
    """Nonce 0 of one attempt and the joint mask of another. Signers keep the mask with no address, and helpers erase it."""
    def prog(s):
        bit = yield from par(*[roots(s, ("m0", i), 1280) for i in range(digits)])
        nonce = dict(wire=s.draw(P, "src", "xi", 1280), address=(s.rid, "nonce"))
        mask = dict(wire=W * sum(b << i for i, b in enumerate(bit)) % Q, address=None)
        return dict(carry=[nonce] + [mask] * (s.j in S or "keeps" in s.cheat), item=s.rid)
    return prog


def reuse(s):
    wire = s.mem[s.req["carried"][0]]
    if wire["address"] != (s.req["fix"]["item"], "nonce") and "address" not in s.drop:
        raise Stop("address")
    return difference(s, wire["wire"])


def difference(s, xi):
    block = s.draw(P, "src", "block", 1536)
    s.gate("open", P, "D", [], (intt(mat(A, ntt(xi.reshape(5, 256)))).ravel() * pow(8, -1, Q) - block * pow(16, -1, Q)) % Q)
    yield
    return dict(xi=xi)


def modulo_nine(psi, c):
    """s1 from an opening whose other term is small and a multiple of 9, or None."""
    M = np.array([np.roll(c, i) * np.where(np.arange(256) < i, -1, 1) for i in range(256)]).T

    def solve(b):
        a = np.concatenate([M % 3, b % 3], 1)
        for i in range(256):
            p = i + np.flatnonzero(a[i:, i])
            if not len(p):
                return None
            a[[i, p[0]]] = a[[p[0], i]]
            a[i] = a[i] * a[i, i] % 3
            a = (a - np.outer(a[:, i] * (np.arange(256) != i), a[i])) % 3
        return a[:, 256:]
    b = -centre(psi).reshape(5, 256).T % 9  # 8 is -1 modulo 9
    low = solve(b)
    return None if low is None else ((low + 3 * solve((b - M @ low) % 9 // 3) + 4) % 9 - 4).T.ravel()


def carry(N, f, S, C, W, digits, index, drop, by_name=False):
    """The request names the nonce as its item, and the wire at this index of the first batch. Gives the reason for a stop, or the count of true coefficients of s1."""
    keys, s1, cheat = Keys(N, f, ("address", W, S, C, index, drop)), rng.integers(-4, 5, 1280), {j: {"keeps": 1} for j in C}
    point, honest = deal(s1, keys), [j for j in keys.all if j not in C]
    first = run(keys, keys.request(keys.all), items(S, W, digits), drop, cheat)[0]
    out, party = run(keys, keys.request(keys.all, carried=((first[1].digest, index),), item=first[1].item), reuse, drop, cheat)
    if not passed(out, honest):
        return why(out, honest)
    c = sample_in_ball(H("c", out[1].digest, b"approved", size=48))
    term = lambda j: weight(2, 0, j, S) * (((first[j].carry[0]["wire"] if by_name else out[j].xi) + 8 * intt(ntt(c) * ntt(point[j].reshape(5, 256)) % Q).ravel()) % Q) + party[j].pads(P, 1280, Q, S, "psi", out[j].digest, b"approved")
    got = modulo_nine(sum(term(j) for j in S) % Q, c)
    return -1 if got is None else int((got == s1).sum())


for N, f, S, C, W, digits in ((3, 1, (1, 2, 3), (), 72, 2), (3, 1, (1, 2), (3,), 63, 1), (5, 2, (1, 2, 3), (4, 5), 36, 3)):
    res = [carry(N, f, S, C, W, digits, *x) for x in ((1, ()), (0, ()), (1, ("address",)))]
    say(f"a joint mask on {2**digits} multiples of {W} is carried as a nonce, {len(S)} of {N} with {len(C)} corrupt helpers", res[0] == "address" and 0 <= res[1] < 200 and res[2] == 1280,
        f"all refuse it, the nonce itself passes and its opening gives {res[1]} of 1280 coefficients of s1 (one in nine by chance), and without 'address' the mask passes and gives {res[2]}")
res = carry(3, 1, (1, 2), (), 63, 1, 1, ("address",))
say("control: without 'address', beside an honest helper", res == "Join, carried", f"it holds no such wire, and all stop at {res}")
res = carry(3, 1, (1, 2, 3), (), 72, 2, 1, ("address",), True)
say("control: without 'address', signers open the item that the request names and not the carried wire", 0 <= res < 200, f"the batch passes, and the opening gives {res} of 1280 coefficients")

print("Lasting wires at loose places only")


def zero_test(kind, last):
    """y keeps a drawn x, and a second place holds (y - x) times a lasting wire, which is zero on a true reply."""
    def prog(s):
        x = s.draw(F, "src", "x", 256)
        y = s.gate("kept", F, "y", [], x)
        yield
        if kind == "open":
            s.gate("open", F, "test", [(last[s.j], F.sub(y.v, x))], F.zero(256))
        else:
            s.show("loose", F, "test", 256, lambda: F.mul(last[s.j], F.sub(y.v, x)), 2 * s.f + 1)
        yield
        return {}
    return prog


def one_more(stage, sent, reply, party):
    for e in reply.values():
        if stage == 1:
            e["y"][:, 0] = (e["y"][:, 0] + 1) % Q


for N, f in ((3, 1), (5, 2)):
    keys, s2, res = Keys(N, f, "lasting"), rng.integers(-4, 5, 1536), []
    last = {j: slots(x) for j, x in deal(s2, keys).items()}
    for kind, move in (("open", None), ("loose", None), ("loose", one_more), ("open", one_more)):
        seen = {}
        out = run(keys, keys.request(keys.all), zero_test(kind, last), move=move, seen=seen)[0]
        e = reply(seen, "test", 1)
        res.append((why(out, keys.all), bool(e.any()), int((centre(intt(e[:, :6].T)).ravel() == s2).sum())))
    say(f"s2 in a test for zero, N = {N}, nobody corrupt", [x[:2] for x in res] == [("", False), ("", True), ("Verdict", True), ("Verdict", True)] and res[2][2] == 0 and res[3][2] == 1536,
        f"honest runs pass and the open place shows zero; after one shifted reply all stop at Verdict, a loose place has shown {res[2][2]} of 1536 coefficients, and an open place {res[3][2]}")

print("Masks of tags on w1")
S, E = (1, 2), 20
num = lambda x: int.from_bytes(x.tobytes(), "little")


def solve_k(rows, side):
    """x with <row, x> = side over K, for a square system."""
    a = np.concatenate([rows, side[:, None]], 1)
    for i in range(len(a)):
        p = i + next(t for t, x in enumerate(a[i:, i]) if x.any())
        a[[i, p]] = a[[p, i]]
        a[i] = kmul(a[i], K.inv(a[i, i:i + 1]))
        for t in range(len(a)):
            a[t] = a[t] if t == i else a[t] ^ kmul(a[i], a[t, i:i + 1])
    return a[:, -1]


def solve_bits(rows, want):
    base = {}
    for i, r in enumerate(list(rows) + [want]):
        t = 1 << i
        while r and r.bit_length() in base:
            r, t = r ^ base[r.bit_length()][0], t ^ base[r.bit_length()][1]
        if r and i == len(rows):
            return None
        base[r.bit_length()] = (r, t)
    return np.array([t >> i & 1 for i in range(len(rows))], np.uint8)


def differences(W, tau): return solve_k(W[1:] ^ W[0], tau[1:] ^ tau[0])


def parities(W, tau):
    """A relation among E + 1 tops leaves an equation in the bits of the masks alone."""
    c = np.concatenate([solve_k(W[:E].transpose(1, 0, 2).copy(), W[E]), ONE])
    b = solve_bits([num(x) for x in c], num(K.dot(c, tau)))
    return K.zero(E) if b is None else solve_k(W[:E], tau[:E] ^ K.up(b[:E]))


def for_all(prog):
    """With 'a mask for each signer' dropped too, the one mask of a batch serves the tags of all signers."""
    def run_(s):
        draw = s.draw
        s.draw = lambda ring, use, name, *more, **x: draw(ring, use, "tags" if use == "mask" and name[0] == "kappa" and "a mask for each signer" in s.drop else name, *more, **x)
        return prog(s)
    return run_


class Tags:
    def __init__(g, drop, lasting):
        g.keys, g.drop, g.tags = Keys(3, 1, ("tags", drop, lasting)), drop, {}
        if lasting:
            ps = {j: Party(g.keys, j, dict(prep=g.keys.all, outs=())) for j in g.keys.all}
            for p in ps.values():
                p.rid = b"key"
            g.key = {v: ps[v].know(K, "src", v, E, v) for v in S}
            g.tags = {"kappa": {j: {v: p.draw(K, "src", v, E, v)[None] for v in S} for j, p in ps.items()} | {"own": g.key}}

    def batch(g, count):
        """Gives the replies at the tags, the tops that Top opens, a run of Top with a lie on the last attempt, and the key of signer 2 there."""
        seen = {}
        out, party = run(g.keys, g.keys.request(g.keys.all), for_all(rounding(1536, count, S, tags=g.tags)), g.drop, entry={j: rng.integers(0, Q, 1536 * count) for j in g.keys.all}, seen=seen)
        at = lambda k, lie=None: top(party, out, S, k, dict.fromkeys(S, b"approved"), lie)
        assert passed(out, out) and all(all(at(k)[1].values()) for k in range(count))
        takes = lambda by, shift: by.any() and all(at(count - 1, lambda w, tags: (w ^ by, tags | {v: tags[v] ^ x for v, x in shift.items()}))[1][v] for v in shift)
        return {v: reply(seen, ("top", v), v) for v in S}, [at(k)[0] for k in range(count)], takes, out[2].own[2][-E:]


guesses = [dict(zip(S, (K.up(np.array([a], np.uint8)), K.up(np.array([b], np.uint8))))) for a in (0, 1) for b in (0, 1)]
res = {}
for drop in ((), ("a mask for each tag",), ("whole masks",)):
    g = Tags(drop, True)
    (tau, w, _, _), later = g.batch(E + 1), g.batch(1)[2]
    W, one = np.array([pack(x) for x in w]), (np.arange(6144) == 3).astype(np.uint8)
    row = [int(later(w[0] ^ w[1], {v: tau[v][:1] ^ tau[v][1:2] for v in S})), sum(later(w[0], {v: tau[v][:1] ^ b[v] for v in S}) for b in guesses)]
    for how in (differences, parities):
        key = {v: how(W, tau[v]) for v in S}
        row += [min(int((key[v] == g.key[v]).all(1).sum()) for v in S), int(later(one, {v: K.dot(key[v], pack(one)) for v in S}))]
    tau, w, last, _ = Tags(drop, False).batch(3)
    res[drop] = row + [int(last(w[0] ^ w[1], {v: tau[v][:1] ^ tau[v][1:2] for v in S})), sum(last(w[2], {v: tau[v][2:] ^ b[v] for v in S}) for b in guesses)]
kept, shared, short = res.values()
res = []
for drop in ((), ("a mask for each tag",), ("a mask for each tag", "a mask for each signer")):  # signer 2 cheats, and reads a mask from its own tag
    tau, w, last, own = Tags(drop, False).batch(2)
    res.append(int(last(w[1], {1: tau[1][1:] ^ tau[2][1:] ^ K.dot(own, pack(w[1]))})))
say("all rules", not any(kept), "each move below fails at the tags, and gives 0 of 20 elements of a key")
say("one mask for the tags toward a signer in a batch, lasting keys", shared[0] == 1 and shared[2:4] == [E, 1], f"after two tags a later w1 that is off by the sum of their tops passes at both signers, and {E + 1} tags give {shared[2]} of {E} elements of each key, so that any false w1 passes")
say("masks of one bit, lasting keys", short[1] == 1 and short[4:6] == [E, 1], f"after one tag a later w1 that is off by its top passes at both signers on {short[1]} of 4 guesses, and {E + 1} tags give {short[4]} of {E} elements of each key, so that any false w1 passes")
say("masks of one bit, a fresh key for each attempt", short[7] == 1, f"w1 = 0 passes at both signers on {short[7]} of 4 guesses")
say("control: one mask for the tags toward a signer, fresh keys", shared[6:] == [0, 0], "the moves from two tags and from one are refused")
say("one mask for the tags toward all signers, fresh keys, signer 2 corrupt", res == [0, 0, 1], "w1 = 0 passes at signer 1, and is refused under all rules and with a mask for each signer")
print(f"{sum(done)} of {len(done)} checks hold")
sys.exit(0 if all(done) else 1)
