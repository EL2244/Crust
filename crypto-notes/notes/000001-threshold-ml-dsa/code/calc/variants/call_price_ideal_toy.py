"""A toy of the call on free pair correlations (proofs/lower-bounds/call-bits.md, section 4): the test for one challenge, the pick by tokens, ties, tags, the check by halving, a list of latents and the two savings of section 6.

Run:  python3 call_price_ideal_toy.py   (about two minutes)
A party holds shares, a pair box hands out shares of products and tags on drawn values, and all else crosses the board as a message. Each play runs on thousands of instances at once.
Party 0 is honest, and its tests are the steps of the class Honest. A figure is a distance in standard errors, a share of lies that pass, or a distance of two views.
It must be small under all rules and large once the named rule is dropped, and a plus joins rules that are dropped together. Many keys in the ring of a value stand for one key in an extension.
Tags cover only the attacked openings. The plays on lists, slots, nonces, a second answer, searches, tied keys, closed pools and two stages run on plain models of one step.
"""
import sys
from functools import cache
from math import log2, sqrt
import numpy as np
rng = np.random.default_rng(7)


def setup(t=4, n=20000, j=4, w=10, o=13, fresh=False, tie=True):
    global T, N, J, W, O, P, POW, ALL, FRESH, TIE, BITS, WIRES
    T, N, J, W, O, P, FRESH, TIE = t, n, j, w, o, 2 ** o - 1, fresh, tie
    ALL, POW, BITS, WIRES = tuple(range(t)), np.array([pow(2, e, P) for e in range(o)]), np.zeros(t), np.zeros(1)
def total(shares, mod, width):                 # each party sends its share, and the coordinator returns the sum
    for h in shares: BITS[h] += width
    return sum(v.astype(np.int64) for v in shares.values()) % mod
draw = lambda shape, mod: rng.integers(0, mod, shape)
class Wire:                                    # value = pub + sum of lam. In model F, side[h](i) is the value of h in its correlation with i, formed when a product first reads it.
    def __init__(s, pub, lam, mod, side=None): s.pub, s.lam, s.mod, s.side = pub, lam, mod, side or {}
    def lin(s, f, c=0): return Wire((f(s.pub) + c) % s.mod, {h: f(v) % s.mod for h, v in s.lam.items()}, s.mod, {h: cache(lambda i, d=d, m=s.mod: f(d(i)) % m) for h, d in s.side.items()})
    def __add__(s, o):
        both, none = set(s.lam) | set(o.lam), lambda i: 0
        return Wire((s.pub + o.pub) % s.mod, {h: (s.lam.get(h, 0) + o.lam.get(h, 0)) % s.mod for h in both}, s.mod,
                    {h: cache(lambda i, a=s.side.get(h, none), b=o.side.get(h, none), m=s.mod: (a(i) + b(i)) % m) for h in both} if FRESH else None)
    def shares(s):
        out = dict(s.lam); h = min(out); out[h] = (out[h] + s.pub) % s.mod; return out
def sides(h, v, mod, width, same):
    """The sides of a value that h draws. Toward its first partner the side is the value itself, and toward each further one h sends a tie."""
    got = {}
    def side(i):
        if i not in got: BITS[h] += width * bool(got); got[i] = draw(v.shape, mod) if got and not same else v
        return got[i]
    return side
def drawn(pub, lam, mod, width, same=False):   # same: a unit vector or power, which a tie moves by a public shift, so its ties are counted and not run
    return Wire(pub, lam, mod, {h: sides(h, v, mod, width, same) for h, v in lam.items()} if FRESH else None)
own = lambda h, v, mod, width, same=True: drawn(np.zeros_like(v), {h: v % mod}, mod, width, same)
secret = lambda shape, mod: drawn(np.zeros(shape, np.int64), {h: draw(shape, mod) for h in ALL}, mod, log2(mod))
def form(x, y, f):
    """Shares of the bilinear form f(x, y). The box gives each cross term under a fresh mask. In model F it reads the sides, and ties move it."""
    m, g = x.mod, sorted(set(x.lam) | set(y.lam))
    out = {h: 0 for h in g}; out[g[0]] = f(x.pub, y.pub)
    for h, a in x.lam.items(): out[h] = out[h] + f(a, y.pub)
    for i, b in y.lam.items(): out[i] = out[i] + f(x.pub, b)
    for h, a in x.lam.items():
        for i, b in y.lam.items():
            if h == i: out[h] = out[h] + f(a, b); continue
            if FRESH:
                a1, b1 = x.side[h](i), y.side[i](h); t = f(a1, b1) % m
                if TIE: out[h] = out[h] + f(a1, (b - b1) % m); out[i] = out[i] + f((a - a1) % m, b)      # the two differences are the ties
            else: t = f(a, b) % m
            r = draw(t.shape, m); out[h] = out[h] + r; out[i] = out[i] + t - r
    return {h: v % m for h, v in out.items()}
def mul(x, y, f=np.multiply, lie=0):
    sh = form(x, y, f); shape = sh[min(sh)].shape; width = int(np.prod(shape[1:])) * log2(x.mod); lam = {h: draw(shape, x.mod) for h in sh}
    WIRES[0] += width * (len(sh) == T)
    return drawn((total({h: (sh[h] - lam[h]) % x.mod for h in sh}, x.mod, width) + lie) % x.mod, lam, x.mod, width)
NOT = lambda x: x.lin(lambda v: v, 1)
conv = lambda a, b: sum(a[:, [i]] * np.roll(b, i, 1) for i in range(a.shape[1]))
def hot(bits):                                 # unit vector of secret bits, low bit first
    v = bits[0].lin(lambda x: np.stack([x, x], 1), np.array([1, 0]))
    for b in bits[1:]:
        t = mul(v, b, lambda a, c: a * c[:, None]); k = t.pub.shape[1]
        v = v.lin(lambda x: np.hstack([x, 0 * x])) + t.lin(lambda x: np.hstack([x, x]))
    return v
def tree(leaves, f):
    while len(leaves) > 1: leaves = [f(leaves[i], leaves[i + 1]) if i + 1 < len(leaves) else leaves[i] for i in range(0, len(leaves), 2)]
    return leaves[0]
def add(a, b, carry=None, out=True):
    z = a[0].lin(lambda v: 0 * v); z.side = {h: lambda i, v=v: v for h, v in z.lam.items()}; c, s, n = carry or z, [], max(len(a), len(b))
    for k, (x, y) in enumerate(zip(a + [z] * (n - len(a)), b + [z] * (n - len(b)))):
        s.append(x + y + c)
        if k < n - 1 or out: c = mul(x + c, y + c) + c
    return s + [c] * out
DEPTH = []                                     # what a comparison that goes deeper only on a tie shows
def coin(drop=None):
    """The low part of the coin on [0, J), with chances that fall as 2^(-i/J): its base and its last step, from j + 1 + W fair bits."""
    j = int(log2(J)); top, low = [secret(N, 2) for _ in range(j + 1)], [secret(N, 2) for _ in range(W)]
    cdf = (lambda i: i / J) if drop == "coin" else (lambda i: 2 * (1 - 2 ** (-i / J)))
    th = [round(cdf(i) * 2 ** (j + 1 + W)) for i in range(1, J)]; cells = [s << W for s in range(2 * J)]
    base = np.array([sum(t <= s for t in th) for s in cells]); tau = np.array([next((t - s for t in th if s < t < s + 2 ** W), 0) for s in cells])
    e = hot(top); borrow = None
    if drop == "one depth": DEPTH.append(total(e.lin(lambda v: v @ (tau > 0).astype(int)).shares(), 2, 1))      # whether the top bits tie with a threshold
    for k in range(W):
        t = e.lin(lambda v, k=k: v @ ((tau >> k) & 1)); u = NOT(low[k])
        borrow = mul(u, t) if borrow is None else mul(u + borrow, t + borrow) + borrow
    return e, base, mul(NOT(borrow), e.lin(lambda v: v @ (tau > 0).astype(int)))
unit = lambda v, p: np.eye(p, dtype=np.int64)[v % p]
def table(primes, H, drop=None):
    """What one challenge takes ahead: masks r and two unit vectors of the sum of the masks less the coin."""
    D = int(np.prod(primes)); r = {h: draw(N, D) * (drop != "mask") for h in ALL}
    e, base, c = coin(drop); chain, V = [secret(N, 2)], []
    for _ in range(H - 1): chain.append(mul(chain[-1], secret(N, 2)))
    for p in primes:
        v = tree([own(h, unit(r[h], p), 2, log2(p)) for h in ALL], lambda a, b: mul(a, b, conv))
        I = np.eye(p, dtype=np.int64); hi = chain[0].lin(lambda x: x[:, None] * (I[0] + I[-J % p]), I[0])
        for k in range(1, H): hi = hi + chain[k].lin(lambda x, k=k: x[:, None] * (I[-J * k % p] + I[-J * (k + 1) % p]))
        for w in (hi, e.lin(lambda x: x @ I[-base % p]), c.lin(lambda x: x[:, None] * (I[0] + I[-1]), I[0])): v = mul(v, w, conv)
        V.append(v)
    return r, mul(V[0], V[1], lambda x, y: (x[:, :, None] * y[:, None, :]).reshape(N, -1)), V[2]
def verdict(U, V, x, L, win, primes):
    D = int(np.prod(primes)); s = np.arange(D); M = np.zeros((D, primes[0] * primes[1], primes[2]), np.int8)
    for y in range(D): M[y, (s % primes[0]) * primes[1] + s % primes[1], s % primes[2]] = (y - s - L) % D < win
    return form(U, V, lambda u, v: np.einsum("ni,nij,nj->n", u, M[x], v))
def single(a, L, win, primes=(3, 5, 7), H=10, drop=None):
    D = int(np.prod(primes)); r, U, V = table(primes, H, drop)
    x = total({h: (a[h] + r[h]) % D for h in ALL}, D, log2(D))
    return total(verdict(U, V, x, L, win, primes), 2, 1), x
def token(a, drop=None, lie=0, gate=None):
    """Shares modulo P of 2^floor((A + G) / J). gate tests the last product of the tree before any score opens."""
    j = int(log2(J)); rh, rl, rho, lc = ({h: draw(N, m) for h in ALL} for m in (O, J, O, 2))
    e, base, c = coin(drop)
    G = add([e.lin(lambda v, k=k: v @ ((base >> k) & 1)) for k in range(j)], [c], out=False)
    if drop == "token": G = [g.lin(lambda v: 0 * v) for g in G]
    s = tree([[own(h, (rl[h] >> k) & 1, 2, 1, False) for k in range(j)] for h in ALL], add)
    one = s[0].lin(lambda v: 0 * v, 1); n = len(s) + 1
    sig = add(s + [NOT(one)], [NOT(g) for g in G] + [one] * (n - j), carry=one, out=False)        # the low digits less G, in two's complement
    I = np.eye(O, dtype=np.int64); leaves = [own(h, unit(rho[h], O), 2, log2(O)) for h in ALL]; cut = 1 << (T - 1).bit_length() - 1
    u, w = (tree(part, lambda x, y: mul(x, y, conv)) for part in (leaves[:cut], leaves[cut:])); v = mul(u, w, conv, lie * I[0])
    go = gate(u, w, v) if gate else np.ones(N, bool)
    for k, b in enumerate(sig[j:]): v = mul(v, b.lin(lambda x, k=k: x[:, None] * (I[0] + I[(-2 ** k if k == n - j - 1 else 2 ** k) % O]), I[0]), conv)
    Y = total(v.shares(), 2, O); y = Y.argmax(1)
    mulP = lambda x, z: mul(x, z, lambda p, q: p * q % P)
    Z, Zs = (tree([own(h, POW[(rho[h] - rh[h]) % O] * (1 - 2 * lc[h] * t), P, log2(O) + t) for h in ALL], mulP) for t in (0, 1))
    lo = hot(sig[:j])
    x = total({h: (a[h] + J * rh[h] + rl[h]) % (O * J) for h in ALL}, O * J, log2(O * J))         # the first round after the challenge
    cw = lo.lin(lambda v: (v * (np.arange(J)[None] > (x % J)[:, None])).sum(1))
    m = total({h: (v + lc[h]) % 2 for h, v in cw.shares().items()}, 2, 1)
    q = pow(4, -1, P); k0 = POW[(x // J - y) % O]
    return Z.lin(lambda v: v * (3 * q % P) % P * k0) + Zs.lin(lambda v: v * ((1 - 2 * m) * q % P) % P * k0), (go, Y, x, sum(rl[h] for h in ALL[1:]))
def edabit():
    mu = {h: draw(N, P) for h in ALL}; s = tree([[own(h, (mu[h] >> k) & 1, 2, 1, False) for k in range(O)] for h in ALL], add)
    t = add(s[:O], s[O:]); t = add(t[:O], [t[O]], out=False)                   # two folds; a sum that is 0 modulo P comes out as P
    return Wire(np.zeros(N, np.int64), mu, P), t
def below(d, seen=None):
    """Opens whether d, a residue of size under P/2, is negative: the low bit of 2d. seen collects the shares of the verdict."""
    mu, bits = edabit(); v, b = total({h: (x + mu.lam[h]) % P for h, x in Wire(2 * d.pub, {h: 2 * x for h, x in d.lam.items()}, P).shares().items()}, P, O), None
    for k in range(O):
        vk = (v >> k) & 1; x = bits[k]
        if b is None: b = x.lin(lambda z, vk=vk: z * (1 - vk))
        else: t = mul(x, b); b = t + (x + b).lin(lambda z, vk=vk: z * (1 - vk))
    sh = (b + bits[0]).lin(lambda z: z, v & 1).shares()
    if seen is not None: seen.append(sh)
    return total(sh, 2, 1)
def lift(bit, weight):                         # a secret bit becomes shares modulo P of weight times the bit, by one sign
    lc = {h: draw(N, 2) for h in ALL}; m = total({h: (v + lc[h]) % 2 for h, v in bit.shares().items()}, 2, 1); half = pow(2, -1, P) * weight % P
    return tree([own(h, 1 - 2 * lc[h], P, 1) for h in ALL], lambda x, z: mul(x, z, lambda p, q: p * q % P)).lin(lambda v: v * ((2 * m - 1) * half % P), half)
def point(k, D, drop):
    """The point and its low part: k low bits of a mask with bits, and a digit on D values, from a unit vector, that weighs 2^k - 1."""
    low, bits = edabit()
    for i in range(k, O): low = low + lift(bits[i], -2 ** i)
    e, u = tree([own(h, unit(draw(N, D), D), 2, log2(D)) for h in ALL], lambda x, y: mul(x, y, conv)), low
    for i in range((D - 1).bit_length()): u = u + lift(e.lin(lambda v, i=i: v @ ((np.arange(D) >> i) & 1)), 2 ** i * (2 ** k - ("digit" not in drop)))
    return u, low
def pick(lengths, k, D, drop=None, seen=None, shown=None, named=1, me=None):
    """Tokens lie from 1 on. A first comparison, ahead, refuses a low part of 0 (the result -1), so each point from 1 to D (2^k - 1) has the chance 2^(O - k) / (P D).
    named is the start of the line in the request, which a party drops while it forms the line. With me, the coordinator reports that no low part is 0, and party 0 goes on where this passes its tags."""
    drop = (drop or "").split("+"); (u, low), S, out = point(k, D, drop), np.full(N, 1), np.full(N, len(lengths)); lam = {h: 0 for h in ALL}; w = u if "low" in drop else low
    first = []; early = below(Wire((w.pub - S) % P, w.lam, P), first) == 1 if "start" not in drop else np.zeros(N, bool)
    if me: me.summed("batch", [first[0][0]], [sum(first[0][h] for h in ALL[1:]) % 2], [np.zeros(N, np.int64)]); early = ~me.ok
    S = np.full(N, named) if "line" in drop else S
    for i, n in enumerate(lengths):
        S, lam = S + n.pub, {h: (lam[h] + n.lam.get(h, 0)) % P for h in ALL}
        b = np.where(early & ("dropped" not in drop), -1, below(Wire((u.pub - S) % P, {h: (u.lam[h] - lam[h]) % P for h in ALL}, P), seen))      # no verdict opens on a refused point
        if shown is not None: shown.append(b + 1 + 3 * early)
        out = np.where((b == 1) & (out == len(lengths)), i, out)
    return np.where(early, -1, out)

EXP = np.zeros(2 ** 17, np.int64); LOG = np.zeros(2 ** 16, np.int64); _x = 1      # the field of 2^16 elements
for _i in range(2 ** 16 - 1):
    EXP[_i] = EXP[_i + 2 ** 16 - 1] = _x; LOG[_x] = _i; _x <<= 1; _x ^= (_x >> 16) * 0x1100B
gm = lambda a, b: np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])
ginv = lambda a: int(EXP[2 ** 16 - 1 - LOG[a]])
xor = lambda xs: np.bitwise_xor.reduce(np.array(list(xs)), 0)
class Honest:
    """Party 0. Each step takes one message, and answers or marks the instances that it refuses."""
    def __init__(s, drop): s.drop, s.ok, s.spent, s.done, s.board, s.late, s.closed = drop, np.ones(N, bool), set(), set(), [], np.ones(N, bool), False
    def off(s, rule): return rule in (s.drop or "").split("+")
    def spend(s, kind, name):                  # an item that serves once: a slot, a search of a slot, a kit
        if s.closed or (kind, name) in s.spent and s.drop != kind: return False
        s.spent.add((kind, name)); return True
    def restart(s): s.spent, s.closed = set(), s.drop != "restart"      # the list of spent items is lost, so the pool closes
    def summed(s, rule, mine, others, reported):   # one tag on several bits, with a key for each place
        D = [draw(N, 2 ** 16) for _ in mine]; D = [D[0]] * len(D) if s.drop == "places" else D; k = draw(N, 2 ** 16)
        if s.drop != rule: s.ok &= k ^ xor(gm(d, r ^ m) for d, r, m in zip(D, reported, mine)) == k ^ xor(gm(d, o) for d, o in zip(D, others))
    def respond(s, slots, slot, named):        # nonce and challenge are formed from the slot whose pass was tested
        return slots[named if s.off("formed") else slot]
    def box(s, others, mod, keys):             # keys that serve one opening, and the sum of the tags of the others on their drawn shares
        keys = 1 if s.drop == "ring" else keys; D, k = draw((keys, N), mod), draw((keys, N), mod)
        s.key = (D, k, mod); return (k + D * (others % mod)) % mod
    def send(s, slot, share):
        if not s.spend("slot", slot): return None
        s.mine = share; return share
    def take(s, rule, value, tags):            # the reported sum, tested by the tags under the own keys
        D, k, mod = s.key
        good = ((k + D * ((value - s.mine) % mod)) % mod == tags).all(0) | (s.drop == rule)
        if s.drop == "tags first": s.late &= good      # the test waits until the response
        else: s.ok &= good
        return value
    def verdict(s, shares):                    # the share of a verdict goes out where all tests so far passed; elsewhere nothing opens (-1)
        return np.where(s.ok, total(shares, 2, 1), -1)
    def gf(s, rule, w, lie=0):                 # the same in the field, for a wire (pub, lam)
        D, k = draw(N, 2 ** 16), draw(N, 2 ** 16); others = xor(w[1][h] for h in ALL[1:]); tags, value = k ^ gm(D, others), w[1][0] ^ others ^ lie
        if s.drop != rule: s.ok &= (k ^ gm(D, value ^ w[1][0])) == tags
        s.board.append(value ^ w[0]); return value ^ w[0]
    def answer(s, nonce, passed):
        if nonce in s.done and not s.off("once"): return np.zeros(N, bool)
        s.done.add(nonce); return s.ok & s.late & passed
KIT = [rng]                                    # the source of the values that a test by halving draws
fresh = lambda: (np.zeros(N, np.int64), {h: KIT[0].integers(0, 2 ** 16, N) for h in ALL})
comb = lambda cs, ws: (xor(gm(c + 0 * w[0], w[0]) for c, w in zip(cs, ws)), {h: xor(gm(c + 0 * w[0], w[1][h]) for c, w in zip(cs, ws)) for h in ALL})
worth = lambda w: w[0] ^ xor(w[1].values())
def inner(f, g, err=0):                        # an inner product becomes a wire; a cheater may add err to its share
    w = fresh(); return (xor(gm(worth(a), worth(b)) for a, b in zip(f, g)) ^ xor(w[1].values()) ^ err, w[1])
def halve(me, f, g, claim, lie=None, err=0):
    """Tests that claim is the inner product of f and g. Each point is a drawn value that opens after the products of its step.
    err is the error that the cheaters put into the claim. They follow it through the public points. The coordinator sees each share of an opening before it reports the sum."""
    a, b = fresh(), fresh()
    while True:
        last = len(f) == 1                     # a random pair hides the last step, at a point of its own; a cheater may shape its product to the error of the claim
        if last: pair = inner([a], [b], err if lie == "pair" else 0); f, g = f + [a], g + [b]
        if len(f) % 2: z = comb([0], [a]); f, g = f + [z], g + [z]
        n = len(f) // 2; line = lambda u, t: [comb([1 ^ t, t], [u[i], u[n + i]]) for i in range(n)]
        h0, h2 = inner(f[:n], g[:n]), inner(line(f, 2), line(g, 2)); h1 = comb([1, 1], [claim, h0])
        if last: h0, h1 = (h0, comb([1, 1], [h1, pair])) if me.drop == "apart" else (claim, pair)
        w = fresh(); t = me.gf("toss", w, worth(w) if lie == "toss" else 0)      # the coordinator reports the point 0, where the claim drops out
        c = [gm(gm(t ^ 1, t ^ 2), ginv(2) + 0 * t), gm(gm(t, t ^ 2), ginv(3) + 0 * t), gm(gm(t, t ^ 1), ginv(6) + 0 * t)]
        if last and lie in ("late pair", "late tie"):                           # a message that cancels the error of the claim, if it may come after the point
            s = t if me.drop == "early" else draw(N, 2 ** 16); inv = lambda v: np.where(v == 0, 0, EXP[(2 ** 16 - 1 - LOG[v]) % (2 ** 16 - 1)])
            d = [gm(s ^ 1, s ^ 2), gm(s, s ^ 2), gm(s, s ^ 1)]
            fit = lambda i, k: gm(gm(gm(err, d[0]), ginv(2) + 0 * t), gm(inv(d[i]), k + 0 * t))
            if lie == "late pair": h1 = (h1[0] ^ fit(1, 3), h1[1])
            else: h2 = (h2[0], {**h2[1], 1: h2[1][1] ^ fit(2, 6)})              # a tie on a mask moves the share of party 1 with its tags
        f, g, claim, err = line(f, t), line(g, t), comb(c, [h0, h1, h2]), gm(c[1], err + 0 * t)
        if last: break
    u, v = me.gf("end", f[0]), me.gf("end", g[0]); z = me.gf("end", claim, gm(u, v) ^ worth(claim) if lie == "last" else 0)
    if me.drop != "halving": me.ok &= z == gm(u, v)
    return me.ok
def play_products(lie, drop, K=8):
    """Squares of drawn values are made wires, and a cheater adds errors. The figure is the share of runs that pass."""
    setup(n=4000); me = Honest(drop); x = [fresh() for _ in range(K)]; w = fresh(); e = [0] * K
    early = worth(w) if drop == "late weights" else draw(N, 2 ** 16)           # what the cheaters take for the toss
    if lie: e[0] = 1 + 0 * early
    if lie == "fitted": e[0], e[1] = early, 1 + 0 * early                       # cancels under the weights 1, chi
    zs = [inner([a], [a], d) for a, d in zip(x, e)]; ws = [1 + 0 * early]
    while len(ws) < K: chi = me.gf("toss", w); w = fresh(); ws += [gm(u, chi) for u in ws]      # one toss for each bit of the index
    return float(halve(me, [comb([c], [a]) for c, a in zip(ws, x)], x, comb(ws, zs), lie, xor(gm(u, d + 0 * u) for u, d in zip(ws, e))).mean())
def split(A):
    a = {h: draw(N, 7) - 3 for h in ALL[1:]}; a[0] = A - sum(a.values()); return a
z = lambda x, p: (x.mean() - p) / sqrt(p * (1 - p) / len(x))
want = lambda A: 2 ** ((A - 40) / J) * (1 - 2 ** (-20 / J))
def play_single(drop, fresh=False, n=12000, t=4):
    setup(t=t, n=n, fresh=fresh, tie=drop != "ties"); worst = 0
    for A in (39, 37, 35): b, x = single(split(np.full(N, A)), 40, 20, drop=drop); worst = max(worst, abs(z(b, want(A))))
    c = np.bincount(x, minlength=105)
    return worst, abs(((c - N / 105) ** 2 / (N / 105)).sum() - 104) / sqrt(208)
def play_round(drop):
    setup(); th = rng.normal(-.02, .2, (T, N)); t = th * J / np.log(2); f = np.floor(t); rho = 2 ** (1 / J)
    a = (f + (drop != "round") * (rng.random(t.shape) < (rho ** (t - f) - 1) / (rho - 1))).astype(np.int64)
    b, _ = single({h: a[h] + 30 * (h == 0) for h in ALL}, 40, 20); w = np.exp(th.sum(0)) * want(30)
    return abs((b - w).sum()) / sqrt((w * (1 - w)).sum())
def play_active(lie, drop, A=30, n=3000, shown=False):
    """One challenge beside three cheaters and the coordinator. The figure is the share of runs in which party 0 answers where the true sum refuses, or shows a difference of scores, or its key."""
    setup(n=n); pr, D = (3, 5, 7), 105; r, U, V = table(pr, 10); a, me = split(A if np.ndim(A) else np.full(N, A)), Honest(drop)
    others = sum(a[h] + r[h] for h in ALL[1:]); tags = me.box(others, D, 40); mine = me.send("slot 1", (a[0] + r[0]) % D)
    if lie in ("slot", "restart"):
        if lie == "restart": me.restart()
        again = me.send("slot 1", (a[0] + 5 + r[0]) % D)
        return 0. if again is None else float(((again - mine) % D == 5).mean())
    x = me.take("tags", (mine + others + {"sum": 8, "step": 15}.get(lie, 0)) % D, tags)      # 15 is 0 modulo 3 and 5, so it passes one key of the ring once in 7
    named = 30 if lie == "window" else 40                                       # the start of the window in the request, which party 0 drops while it forms the window
    opened = me.verdict(verdict(U, V, x, named if me.off("window") else 40, 20, pr))
    if shown: return opened
    true = sum(verdict(U, V, (mine + others) % D, 40, 20, pr).values()) % 2      # for the judge alone
    b = np.maximum(opened, 0) | (lie in ("verdict", "end"))                     # the coordinator reports a pass
    s = np.arange(D); M = np.zeros((D, 15, 7), np.int64)
    for y in range(D): M[y, (s % 3) * 5 + s % 5, s % 7] = (y - s - 40) % D < 20
    col = lambda w, k, f=lambda v: v: (f(w.pub)[:, k] % 2, {h: f(w.lam[h])[:, k] % 2 for h in ALL})
    halve(me, [col(U, k, lambda v: np.einsum("ni,nij->nj", v, M[x])) for k in range(7)], [col(V, k) for k in range(7)], (b, {h: 0 * b for h in ALL}), "last" if lie == "end" else None)
    out = me.answer("nonce 1", b == 1)
    if lie == "twice":                         # the coordinator asks again and names another challenge; responses are y + c key modulo a prime
        q = 65521; y, key, c = draw(N, q), draw(N, q), {"slot 1": 3, "named": 4}
        z1, again = (y + me.respond(c, "slot 1", "slot 1") * key) % q, me.answer("nonce 1", b == 1)
        z2 = np.where(again, (y + me.respond(c, "slot 1", "named") * key) % q, z1)
        return float((out & ((z2 - z1) % q == key)).sum() / out.sum())
    return float((out & (true == 0)).sum() / (true == 0).sum()) if lie else float((out == true).mean())
def play_order(drop, lie="sum", n=6000):
    """Two keys give scores with one mean weight, 30 always, or 22 and 34, so a true verdict does not tell them apart. The figure is the distance of the verdicts that open after a false sum, or on a window that the coordinator names."""
    views = [np.bincount(1 + play_active(lie, drop, A, n, True), minlength=3) / n for A in (30, np.where(rng.random(n) < 4 / 7, 22, 34))]
    return np.abs(views[0] - views[1]).sum() / 2
def play_ahead(drop, lie=1):
    """A cheater adds X^0 to the last product of a tree whose unit vector opens ahead. The figure is the distance of its views at two scores."""
    views = []
    for A in (36, 38):
        setup(n=6000); me = Honest(drop)
        def gate(u, w, v):
            t = fresh(); chi = me.gf("toss", t); ws = [chi]
            for _ in range(O - 1): ws.append(gm(ws[-1], chi))
            col = lambda q, k: (q.pub[:, k], {h: q.lam[h][:, k] if h in q.lam else 0 * chi for h in ALL})
            ok = halve(me, [col(u, k) for k in range(O)], [comb(ws, [col(w, (i - k) % O) for i in range(O)]) for k in range(O)], comb(ws, [col(v, i) for i in range(O)]), "last" if lie else None)
            return ok | (drop == "ahead")
        _, (go, Y, x, s) = token(split(np.full(N, A)), lie=lie, gate=gate)         # s: the low masks of the cheaters
        near = sum(Y[np.arange(N), (s // J + k - 1) % O] << k for k in range(3))
        views.append(np.bincount(np.where(go, 1 + near + 8 * ((x - s) % J + J * (s % J)), 0), minlength=8 * J * J + 1) / N)
    return np.abs(views[0] - views[1]).sum() / 2
def play_pick(drop):
    setup(n=20000); A = (38, 34); out = pick([token(split(np.full(N, v)), drop)[0] for v in A], 8, 7)
    return max(abs(z(out == k, 2 ** (v / J) * 32 / (7 * P))) for k, v in enumerate(A))
def play_start(drop, named=1, lie=False):
    """Tokens of 8 and 4 on a point with 3 low bits and a digit on two values. The figure is the distance from chances in proportion to the tokens."""
    setup(n=100000, o=5); out = pick([Wire(np.full(N, v), {}, P) for v in (8, 4)], 3, 2, drop, named=named, me=Honest(drop) if lie else None)
    return max(abs(z(out == k, v * 4 / (2 * P))) for k, v in enumerate((8, 4)))
def play_point(drop, n=100000):
    """Two keys give a first token of mean 4, always 4, or 2 and 8. The figure is the distance of all verdicts that open."""
    views = []
    for two in (0, 1):
        setup(n=n, o=5); shown = []; pick([Wire(np.where(rng.random(N) < 1 / 3, 8, 2) if two else np.full(N, 4), {}, P), Wire(np.full(N, 4), {}, P)], 3, 2, drop, shown=shown)
        views.append(np.bincount(shown[0] + 6 * shown[1], minlength=36) / N)
    return np.abs(views[0] - views[1]).sum() / 2
def play_bits(drop):
    """The coordinator names challenge 0 of a pick. The figure is the share of false picks that party 0 answers."""
    setup(n=3000); seen, me = [], Honest(drop); out = pick([Wire(np.full(N, 400), {}, P)] * 2, 10, 2, seen=seen)
    me.summed("bits", [sh[0] for sh in seen], [sum(sh[h] for h in sh if h) % 2 for sh in seen], [np.full(N, x) for x in (1, 1)])
    return float(me.answer("nonce 1", out > 0).sum() / (out > 0).sum())
def play_nonce(lie, drop, b=.3):
    """A slot holds one nonce with its coin. The figure is the centre of the responses along the shift, in standard errors."""
    setup(n=60000); me = Honest(drop); y = rng.standard_normal((3, N)); y = y[[0, 0, 0]] if lie == "again" and drop == "holds" else y
    passed = rng.random((3, N)) < np.exp(-b * y - b * b / 2) / 4; first = passed.argmax(0); some = passed.any(0)
    r = (me.respond(y, 0, 1) + b)[passed[0]] if lie == "other" else (y[first, np.arange(N)] + b)[some]
    return abs(r.mean()) * sqrt(len(r))
def play_search(drop, step=64):
    """A second search on one slot opens a second exponent under the same dither. The figure is the share of runs that show a difference of scores."""
    setup(n=3000); me = Honest(drop); th, dither = draw((2, N), 4096), draw(N, 4096)
    y = [(th[k] + dither + step * draw(N, 64)) % 4096 for k in (0, 1) if me.spend("search", "slot 1")]
    return float(((y[0] - y[1] - th[0] + th[1]) % step == 0).mean()) if len(y) == 2 else 0.
def play_kit(drop, n=7):
    """The kit of a pass test is named for two slots. The figure is the share of runs in which the last openings show the places of both unit vectors."""
    setup(n=2000); me, at, v = Honest(drop), draw((2, N), n), []
    for i in (0, 1):
        if not me.spend("kit", "kit 1"): return 0.
        V = [((at[i] == k) ^ xor((m := fresh()[1]).values()), m) for k in range(n)]; KIT[0] = np.random.default_rng(5); me.board = []
        halve(me, V, V, (np.ones(N, np.int64), {h: np.zeros(N, np.int64) for h in ALL})); v.append(me.board[-2]); ts = me.board[:-3]; KIT[0] = rng
    c = [1 + 0 * v[0]] * 1
    for t in reversed(ts[:-1]): c = [gm(x, 1 ^ t) for x in c] + [gm(x, t) for x in c]
    c = [gm(x, 1 ^ ts[-1]) for x in c]; hits = [(v[0] ^ v[1]) == (c[i] ^ c[j]) for i in range(n) for j in range(i)]
    true = [(np.minimum(*at) == j) & (np.maximum(*at) == i) for i in range(n) for j in range(i)]
    return float((sum(h & t for h, t in zip(hits, true)) * (sum(hits) == 1)).sum() / (at[0] != at[1]).sum())
def play_keys(drop):
    """Model F: one tag from each partner is summed by the coordinator. The figure is the share of honest runs that party 0 refuses."""
    setup(n=3000); x, D = {h: draw(N, 2 ** 16) for h in ALL[1:]}, draw(N, 2 ** 16); side, k = ({h: draw(N, 2 ** 16) for h in x} for _ in "ab")
    tags = xor(k[h] ^ gm(side[h], x[h]) ^ gm((D ^ side[h]) * (drop != "tied"), x[h]) for h in x)      # the tie on the key is D less the side
    return float((xor(k.values()) ^ gm(D, xor(x.values())) != tags).mean())
def play_close(drop, n=12):
    """A key modulo 2^n meets errors in the top bits first, and each test shows one more bit of it. The figure is the share of runs in which an error of 1 then passes."""
    setup(n=4000); D, known, alive = draw(N, 2 ** n), np.zeros(N, np.int64), np.ones(N, bool)
    for j in range(n + 1):
        e, x, k = 2 ** max(n - 1 - j, 0), draw(N, 2 ** n), draw(N, 2 ** n)
        passed = (k + D * (x + e)) % 2 ** n == (k + D * x + known * e) % 2 ** n      # the report is x + e, with the tag moved by the guess of the key
        if j < n: known += ~passed * 2 ** j; alive &= passed | (drop == "close")
    return float((alive & passed).mean())
def play_list(drop, n=6, m=17, alpha=.6, M=400000):
    """A latent is an entry of a public list plus a filling. The test weighs the entry alone, by the shift over the root of alpha."""
    G = rng.standard_normal((2 ** m, n)); k = np.full(n, .25); j = draw(M, 2 ** m); s = 1 if drop == "scale" else alpha ** -.5
    w = np.exp(-s * G[j] @ k - s * s * k @ k / 2); y = (sqrt(alpha) * G[j] + sqrt(1 - alpha) * rng.standard_normal((M, n)) + k) @ k / sqrt(k @ k)
    return abs((w * y).sum() / w.sum()) / sqrt(1.8 / M + 1.8 / 2 ** m)
def play_toss(drop, n=6, m=14, M=200000):
    """Three cheaters send ties on their indices. A short toss names a shift through a public map. The figure is the variance of their score over the honest one, less 1."""
    G = rng.standard_normal((3, 2 ** m, n)); G = G[[0, 0, 0]] if drop == "lists" else G
    table_ = draw(2 ** 11, 2 ** m); toss = draw(M, 2 ** 11); aim = table_[toss] * (drop == "order")      # with the order dropped the ties are sent after the toss
    c = rng.standard_normal((M, n)) / sqrt(n)
    return abs(((sum(g[(int(g[:, 0].argmax()) - aim + table_[toss]) % 2 ** m] for g in G) * c).sum(1) ** 2).mean() / 3 - 1)
def low_part(drop=None):                       # the value of the low part of the coin, for the judge
    e, base, c = coin(drop); return (sum(e.shares().values()) % 2) @ base + sum(c.shares().values()) % 2
def play_stages(drop, n=200000):
    """A coin in two stages first opens whether its whole doublings reach those of L - A, and reads its low part only then.
    Two keys give scores with one mean weight, 29 always, or 28 and 32. The figure is the distance of all verdicts that open."""
    views, u = [], 2 ** .25
    for two in (0, 1):
        setup(n=n); A = np.where(rng.random(N) < (u ** 3 - 1) / (u ** 3 - 1 / u), 28, 32) if two else np.full(N, 29); high = rng.geometric(.5, N) - 1
        b = (A + J * high + low_part() - 40) // 20 == 0
        views.append(np.bincount(b + 2 * (drop == "one verdict") * (high >= (40 - A) // J), minlength=4) / N)
    return np.abs(views[0] - views[1]).sum() / 2
def play_depth(drop, n=50000):
    """The comparison that draws the low part of the coin reads its low bits only where the top bits tie with a threshold. The figure is the distance of the low part, at the depth shown, from its chances."""
    setup(n=n); DEPTH.clear(); g = low_part(drop); depth = DEPTH[0] if DEPTH else np.zeros(N, np.int64)
    return max(abs(z(g[depth == k] == i, 2 * (2 ** (-i / J) - 2 ** (-(i + 1) / J)))) for k in np.unique(depth) for i in range(J))
ok = True
def show(name, f, small, large, drops):
    global ok
    x = f(None); ys = [f(d) for d in drops]; holds = x < small and all(y > large for y in ys); ok = ok and holds
    print(("ok   " if holds else "FAIL ") + name + ": %.2f; " % x + ", ".join("no %s %.2f" % p for p in zip(drops, ys)), flush=True)
base = play_single(None)
show("one challenge, chance of a pass", lambda d: (play_single(d) if d else base)[0], 4, 6, ["coin"])
show("one challenge, the opened sum is uniform", lambda d: (play_single(d, n=2000) if d else base)[1], 4, 100, ["mask"])
show("one challenge on fresh correlations", lambda d: play_single(d, True, 4000)[0], 4, 10, ["ties"])
show("rounding of scores", play_round, 4, 6, ["round"])
show("pick by tokens", play_pick, 4, 4.5, ["coin", "token"])
show("start: the point is uniform from 1 on", play_start, 4, 6, ["start", "low", "digit", "low+digit"])
show("point: no token meets a refused point", play_point, .01, .03, ["dropped"])
for name, x in (("beside cheaters who do not lie, party 0 answers on the passes", play_active(None, None)), ("honest products pass", play_products(None, None))):
    ok = ok and x == 1; print(("ok   " if x == 1 else "FAIL ") + name + ": %.2f" % x)
for lie, drop, large in (("sum", "tags", .5), ("step", "ring", .1), ("slot", "slot", .99), ("verdict", "halving", .99), ("end", "end", .99), ("twice", "once+formed", .99)):
    show("lie: " + lie, lambda d: play_active(lie, d), .002, large, [drop])
show("lie: late tags", play_order, .002, .1, ["tags first"])
show("lie: window", lambda d: play_order(d, "window"), .03, .3, ["window"])
show("lie: line", lambda d: play_start(d, 0), 4, 6, ["line"])
for name, x, small in (("the same distance with no lie, which is noise", play_order(None, None), .03), ("idle: twice with once alone dropped", play_active("twice", "once"), .002), ("twice with formed alone dropped", play_active("twice", "formed"), .002)):
    ok = ok and x < small; print(("ok   " if x < small else "FAIL ") + name + ": %.2f" % x, flush=True)
for lie, drop in (("product", "halving"), ("fitted", "late weights"), ("toss", "toss"), ("last", "end"), ("pair", "apart"), ("late pair", "early"), ("late tie", "early")):
    show("lie: " + lie, lambda d: play_products(lie, d), .002, .99, [drop])
show("lie: a product ahead", play_ahead, .02, .2, ["ahead", "end"])
show("lie: bits of a pick", play_bits, .002, .5, ["bits", "places"])
show("lie: other", lambda d: play_nonce("other", d), 4, 10, ["formed"])
show("lie: again", lambda d: play_nonce("again", d), 4, 6, ["holds"])
show("lie: search", play_search, .002, .99, ["search"])
show("lie: kit", play_kit, .002, .95, ["kit"])
show("lie: close", play_close, .002, .99, ["close"])
show("keys: honest runs refused on summed tags in F", play_keys, .002, .99, ["tied"])
x = play_ahead(None, 0); ok = ok and x < .1; print(("ok   " if x < .1 else "FAIL ") + "the same distance with no lie, which is noise: %.2f" % x)
show("list of latents, centre of the response", play_list, 4, 10, ["scale"])
show("order, lists: ties and toss", play_toss, .1, 1, ["order", "lists"])
x = play_single("ties", True, 4000, 2)[0]; ok = ok and x < 4; print(("ok   " if x < 4 else "FAIL ") + "control: one challenge in F among two parties, who send no tie, with ties off: %.2f" % x, flush=True)
show("lie: restart", lambda d: play_active("restart", d), .002, .99, ["restart"])
show("lie: verdict on the low part of a point", lambda d: play_start(d, lie=True), 4, 6, ["batch"])
show("a coin in two stages", play_stages, .01, .05, ["one verdict"])
show("a comparison that goes deeper only on a tie", play_depth, 4, 10, ["one depth"])
for name, f, kw, counted in (("one challenge, S", lambda: single(split(np.zeros(N, np.int64)), 40, 20, (5, 11, 13), 20), dict(j=32, w=28), 51),
                             ("one challenge, F", lambda: single(split(np.zeros(N, np.int64)), 40, 20, (5, 7, 11), 20), dict(j=16, w=29, fresh=True), 611),
                             ("a token, S", lambda: token(split(np.zeros(N, np.int64))), dict(j=32, w=28), 75), ("a comparison by ripple, S", lambda: below(Wire(np.zeros(N, np.int64), {0: np.zeros(N, np.int64)}, P)), {}, 23),
                             ("a tree of adders, F", lambda: tree([[own(h, draw(N, 2), 2, 1, False) for _ in range(20)] for h in ALL], lambda x, y: add(x, y, out=False)), dict(fresh=True), 238)):
    setup(t=17, n=4, o=19, **kw); f(); x = BITS.max() / 8; holds = abs(x / counted - 1) < .1; ok = ok and holds
    print(("ok   " if holds else "FAIL ") + "bytes of the busiest of 17 parties, %s: %.0f, counted %d" % (name, x, counted), flush=True)
    if name == "one challenge, F": print("       wires among all parties, in bits: %d" % WIRES[0])
print("ok" if ok else "FAIL")
sys.exit(0 if ok else 1)
