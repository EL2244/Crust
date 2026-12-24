"""Rime: two signers in one round trip under shaped nonces, and the test against passing faults. Parties run the Python reference on bytes.

Run: python3 rime_pair_fault_inputs.py   (five to eight minutes)
They make the tests for shaped nonces and those of Table D in proofs/rime.md. Honest runs sign for a stock verifier.
Each play must fail under all rules and work with the rule of its row dropped. A play of a limit works under all rules, and must fail if the process starts again between its two faults.
The adversary reads messages and the memory of corrupt parties, and it names the place of a fault. It also names the value that a fault writes into a word, mu, a kept cm or a string ctilde.
Only the fault on the second part of a nonce reads secrets, to pick its attempt. Judges read honest memory to compare the gain with the true value.
"""
from _inputs_kit import controls
from _rime_pair_fault import *

bad, ntt, back = [], fips.ntt, fips.ntt_inverse


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


class Lost(Exception):
    """An honest party refused, so the move ends."""


def must(x):
    if x is None or isinstance(x, dict) and None in x.values():
        raise Lost
    return x


def play(f, *a):
    def run(n):
        try:
            return f(n, *a)
        except (Lost, core.Abort):
            return False
    return run


def group(n, byte, T, N, fewer=0, C=()):
    """Hosts on one key. The adversary reads the memory of those in C, which run no test."""
    seeds, data = key(byte, T, N, fewer, n.seed)
    g = Record(h={i: Host(n, i, x, data, i not in C) for i, x in seeds.items()}, k=K.check(data), C=C)
    g.P = g.k.P
    return g


def begun(n, g, S, msg, ctx=b"", say=None):
    """Offer and Commit. Gives the coordinator of the reference and its Reveal requests."""
    co = sign.Session(g.k, must({i: g.h[i].offer(name=n.rng.bytes(8)) for i in S}))
    co.take_commitments(must({i: g.h[i].commit(req=b) for i, b in co.commit_requests({i: n.rng.bytes(32) for i in S}).items()}))
    return co, asked(g, co, msg, ctx, say)


def asked(g, co, msg, ctx=b"", say=None):
    for i in co.S if say is None else say:
        g.h[i].say(co.S, ctx, msg)
    return co.reveal_requests(ctx, msg)


def ended(g, co, got, off=False):
    if g.P.form == "flags":
        asks = co.respond_requests(got)
        got = asks and must({i: g.h[i].respond(req=b, off=off) for i, b in asks.items()})
    return got


def paired(g, co, asks, local, seen=None):
    """The order for two signers, under an honest coordinator."""
    remote = sum(co.S) - local
    early = must(g.h[local].reveal(req=asks[local]))
    reply = must(g.h[remote].pair(req=asks[remote] + early))
    if seen is not None:
        seen.append((remote, asks[remote] + early, reply))
    return ended(g, co, {local: must(g.h[local].sign(req=co.sign_requests({local: early, remote: reply[:128]})[local])), remote: reply[128:]})


def plain(g, co, asks, off=False, again=False):
    asks = co.sign_requests(must({i: g.h[i].reveal(req=b) for i, b in asks.items()}))
    return ended(g, co, must({i: g.h[i].sign(req=b, off=off) or again and g.h[i].sign(req=b) or None for i, b in asks.items()}), off)


def life(n, byte, T, N, fewer, count, two):
    """Honest parties, with a restart before each message. In the order for two signers each request comes again after a last restart."""
    n.full, ok, seen = True, np.zeros(2, int), []
    g = group(n, byte, T, N, fewer)
    for m in range(count):
        S, msg = core.subsets(N, T)[m % len(core.subsets(N, T))], b"message %d" % m
        for h in g.h.values():
            h.restart()
        for _ in range(40):
            co, asks = begun(n, g, S, msg, b"c")
            got = paired(g, co, asks, S[m % 2], seen) if two else plain(g, co, asks)
            if sig := got and co.finish(got):
                break
        ok += [demo.stock_verifies(g.P.suite.level, g.k.pk, b"c", x, sig) for x in (msg, msg + b"!")]
    for h in g.h.values():
        h.restart()
    return ok, all(g.h[i].pair(req=req) == out for i, req, out in seen)


def mirrored(n, byte, two):
    """Signers of the reference take each request too, on the same fresh bytes. All replies must be equal."""
    n.full, same, last = True, [], {}
    g, S = group(n, byte, 2, 3), (1, 2)
    for i, h in g.h.items():
        p = (shaped.ShapedSigner if g.P.shape else sign.Signer)(recovered(h.seed, h.data))
        h.fresh = lambda size, i=i, f=h.fresh: last.update({i: f(size)}) or last[i]
        twins = dict(offer=lambda m, p=p, i=i: p.offer(last[i]), commit=lambda m, p=p, i=i: p.commit(m["req"], last[i]), reveal=lambda m, p=p: p.reveal(m["req"], honest.yes), sign=lambda m, p=p: p.sign(m["req"]),
                     respond=lambda m, p=p: p.respond(m["req"]), pair=lambda m, p=p, i=i: two_signers.reveal_and_sign(p, 3 - i, m["req"], honest.yes))
        for step, twin in twins.items():
            setattr(h, step, lambda f=getattr(h, step), twin=twin, **m: (x := f(**m), same.append(x == twin({k: v for k, v in m.items() if k == "req"})))[0])
    for _ in range(2):
        co, asks = begun(n, g, S, b"m")
        paired(g, co, asks, 1) if two else plain(g, co, asks)
    return len(same) >= 14 and all(same) and n.tested > 0


def name(g, co, picks):
    ssid = sign.session_id(g.k, co.mu, co.S, [m.cm for m in co.m.values()], pack(co.total, 10), hds=[b"".join(m.hd for m in co.m.values())] * g.P.bound)
    return label(g.P, ssid, [p.ctilde if p else bytes(48) for p in picks])


def opened(g, co, i, value, sds):
    """Challenge and response for each flag in a Sign value of i, less the masks that corrupt parties can form."""
    P = g.P
    picks = [core.steer(g.k, co.mu, w) for w in core.opened(P, co.total, [sign.commitment(g.k, l, sds[l])[1] for l in co.S])]
    lb, size = name(g, co, picks), (P.K + 7) // 8
    less = lambda k: sum((1 if l > i else -1) * core.mask(P, g.h[l].p.a.pair[i], i, l, H(P, b"mask", [lb, le(k, 2)])) for l in co.S if l in g.C)
    return {k: (picks[k].c, (unpack(z, 23) - less(k)) % q) for k, z in zip(map(int, np.flatnonzero(unpack(value[:size], 1)[:P.K])), split(value[size:], 3680))}


def forges(n, g, s1):
    """The adversary signs alone for a stock verifier. Whoever knows a short s1 with A s1 near t need not hide it."""
    mu = fips.message_hash(g.k.pk, b"", b"forged")
    for _ in range(16):
        y = n.rng.integers(-2**18, 2**18, 1280)
        w1 = fips.high_bits(fips.times_a(fips.expand_a(65, g.k.rho), y))
        ct = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        c = fips.sample_in_ball(65, ct)
        sig = core.combine(g.k, Record(c=c, w1=w1, ctilde=ct), (y + fips._times(c, s1)) % q)
        if sig and demo.stock_verifies(65, g.k.pk, b"", b"forged", sig):
            return True


def own(g, l, S): return core.share(g.P, g.h[l].p.a.pieces, l, S)[:1280] * pow(g.P.L, -1, q)


def divided(n, g, S, c, z):
    """z = c times the share of the honest signer gives the key."""
    d = ntt(c % q)
    return d.all() and forges(n, g, (back(ntt(z % q) * np.array([pow(int(x), -1, q) for x in d[0]]) % q) + sum(own(g, l, S) for l in g.C)) % q)


def from_two(n, g, S, a, b): return any(divided(n, g, S, a[k][0] - b[k][0], a[k][1] - b[k][1]) for k in a.keys() & b.keys() if (a[k][0] != b[k][0]).any())
def save(g, i, co): return copy.copy(g.h[i].p.states[co.m[i].hd])
def resume(g, i, st): g.h[i].p.states[st.hd] = copy.copy(st)
def seeds_of(early, reply): return {1: xor(early[:48], reply[80:128]), 2: xor(reply[:48], early[80:])}


# Two signers. Party 1 is local and party 2 is remote.

def twice(n, how):
    """The local signer is corrupt. The remote one is asked twice under one handle."""
    g, S = group(n, 143, 2, 3, 4, (1,)), (1, 2)
    for _ in range(4):
        co, asks = begun(n, g, S, b"m")
        mine, kept = save(g, 1, co), how == "seed" and save(g, 2, co)
        early = g.h[1].reveal(req=asks[1])
        if how == "refusal":      # a false tag first
            g.h[2].pair(req=asks[2] + early[:48] + bytes(32) + early[80:])
            a = {}
        else:
            reply = must(g.h[2].pair(req=asks[2] + early))
            a = opened(g, co, 2, reply[128:], seeds_of(early, reply))
        if kept:      # a copy of the state, the same session and another seed
            resume(g, 2, kept)
            g.h[2].say(S, b"", b"m")
            early = xor(early[:48], b"\1") + early[48:]
        else:
            resume(g, 1, mine)
            asks = asked(g, co, b"other")
            early = g.h[1].reveal(req=asks[1])
        reply = must(g.h[2].pair(req=asks[2] + early))
        if from_two(n, g, S, a, opened(g, co, 2, reply[128:], seeds_of(early, reply))) or how == "refusal" and n.tested_twice(2):
            return True


def no_word(n, how):
    """The remote signer has no word for m. It may have one for m followed by the 128 bytes of the local signer."""
    n.full = True
    g, S = group(n, 143, 2, 3, 0, (1,)), (1, 2)
    for _ in range(6):
        co, asks = begun(n, g, S, b"m", say=(1,))
        early = g.h[1].reveal(req=asks[1])
        if how:
            g.h[2].say(S, b"", b"m" + early)
        if how == "step":
            must(g.h[2].reveal(req=asks[2] + early))
        reply = must(g.h[2].pair(req=asks[2] + early))
        sig = co.finish({1: must(g.h[1].sign(req=co.sign_requests({1: early, 2: reply[:128]})[1])), 2: reply[128:]})
        if sig and demo.stock_verifies(65, g.k.pk, b"", b"m", sig):
            return True


def many(n, cap, uses, junk=0):
    """The remote host admits cap sessions, on a word with that many uses. The first junk tries carry bytes that Sign refuses. The game counts the Reveals that pass."""
    g, S = group(n, 143, 2, 3, 3, (1,)), (1, 2)
    g.h[2].cap = cap
    g.h[2].say(S, b"", b"m", uses)
    for k in range(4 + junk):
        co, asks = begun(n, g, S, b"m", say=(1,))
        early = g.h[1].reveal(req=asks[1])
        g.h[2].pair(req=asks[2] + (early if k >= junk else n.rng.bytes(128)))
        g.h[2].restart()
    return n.revealed.count(2) > 2


def beside(n, stale=False):
    """The local signer is sound and binds one session. Copies of the remote state are asked on a second one, under the tag of the first. A Reveal on a copy gives both gates, or the listed gate is that of the first session."""
    g, S = group(n, 143, 2, 3, 4), (1, 2)
    co, asks = begun(n, g, S, b"m")
    kept = save(g, 2, co)
    early = must(g.h[1].reveal(req=asks[1]))
    sd = seeds_of(early, must(g.h[2].pair(req=asks[2] + early)))
    g.h[2].say(S, b"", b"other")
    asks = asked(g, co, b"other", say=(2,))
    resume(g, 2, kept)
    value = must(g.h[2].reveal(req=asks[2]))
    resume(g, 2, kept)
    g.h[2].pair(req=asks[2] + xor(sd[1], value[80:]) + early[48:80] + (early[80:] if stale else xor(value[:48], sd[2])))
    return n.tested_twice(2)


def half(n):
    """The local signer never binds. The seed of the remote one must stay closed."""
    g, S = group(n, 143, 2, 3, 4), (1, 2)
    co, asks = begun(n, g, S, b"m")
    reply = must(g.h[2].pair(req=asks[2] + n.rng.bytes(128)))
    return any(sign.commitment(g.k, 2, xor(reply[:48], x))[0] == co.m[2].cm for x in (bytes(48), reply[80:128]))


def three(n):
    g, S = group(n, 143, 3, 3, 4, (1, 3)), (1, 2, 3)
    co, asks = begun(n, g, S, b"m")
    return bool(g.h[2].pair(req=asks[2] + g.h[1].reveal(req=asks[1])[:128]))


def read_local(n):
    """The remote signer is corrupt, and the coordinator reads the memory of the local one."""
    g = group(n, 143, 2, 3, 4, (2,))
    read = own(g, 1, (1, 2)) if n.allows("closed memory") else 0
    return forges(n, g, (read + own(g, 2, (1, 2))) % q)


# Faults. At most one strikes in each session, at a place that the adversary knows.

def bound(n): return 143 if n.seed else 129      # suite 1 with bound sessions, or suite 15


def bare(n, where, how="", first="", anew=False):
    """Party 2 signs beside a cheater. A response with no nonce gives its share. The first session may take another fault, and the process may start again after it."""
    g, S = group(n, bound(n) if how == "pair" else 1, 2, 3, 4, (1,)), (1, 2)
    ready = [begun(n, g, S, b"m") for _ in range(6 * (first == "V"))]      # Commit reads V too, so these sessions commit before the fault.
    for k in range(6):
        if anew and k:
            g.h[2].restart()
            ready = []
        n.fault = [2, first if first and not k else where, 1]
        co, asks = ready.pop() if ready else begun(n, g, S, b"m")
        if how == "pair":
            early = g.h[1].reveal(req=asks[1])
            reply = g.h[2].pair(req=asks[2] + early)
            got = reply and opened(g, co, 2, reply[128:], seeds_of(early, reply))
        else:
            asks = co.sign_requests({i: g.h[i].reveal(req=b) for i, b in asks.items()})
            value = g.h[2].sign(req=asks[2], off=how == "off") or g.h[2].sign(req=asks[2])
            got = value and opened(g, co, 2, value, {i: m.sd for i, m in co.m.items()})
        if got and any(divided(n, g, S, c, z) for c, z in got.values() if np.abs(core.centred(g.P.L * z % q)).max() < 2**12):
            return True


def free_bits(d):
    """The power of X + 1 that divides d modulo 2. A product by d hides that many bits of a polynomial."""
    d, k = d % 2, 0
    while d.any() and d.sum() % 2 == 0:
        d, k = np.cumsum(d) % 2, k + 1
    return k if d.any() else 256


def parity(n, where, first="", quiet=False, anew=False):
    """Parties 1 and 2 are honest, and party 3 lacks one piece. A wrong response of party 1 leaves halves in the sum, which show this piece modulo 2. It runs in suite 2 or in suite 18.
    The fault first strikes until a test fails or, if quiet is set, in a first session in which no response is wanted."""
    g, S = group(n, 146 if n.seed else 2, 2, 3, 4, (3,)), (1, 2)
    n.hidden, n.from_string = (3,), where in ("string", "tau")
    piece = g.h[2].p.a.pieces[3,][:1280]
    for k in range(6):
        if not first or anew:
            g.h[1].restart()
        co, asks = begun(n, g, S, b"m")
        asks = co.sign_requests(must({i: g.h[i].reveal(req=b) for i, b in asks.items()}))
        asks = co.respond_requests(must({i: g.h[i].sign(req=b) for i, b in asks.items()}))
        if quiet and not k:
            n.fault = [1, first, 1]
            must(g.h[1].respond(req=co.m[1].hd + pack(np.zeros(g.P.K, np.int64), 1)))
            continue
        n.fault = [1, first if first and not quiet and not n.refused else where, 1]
        got = asks and {i: g.h[i].respond(req=b) for i, b in asks.items()}
        if got and got[1]:
            pick = co.picks[int(np.argmax(co.wanted))]
            d, z = pick.c, sum(unpack(got[i][:3680], 23) for i in ((1,) if where == "masks" else S))
            if where == "pair key":
                z = unpack(got[1][:3680], 23) - core.mask(g.P, bytes(32), 1, 2, H(g.P, b"mask", [name(g, co, co.picks), le(int(np.argmax(co.wanted)), 2)]))
            if where == "challenge":
                d = np.eye(256, dtype=np.int64)[np.flatnonzero(d)[0]]
            if where == "string":
                d = d + fips.sample_in_ball(65, xor(pick.ctilde, b"\1"))
            if free_bits(d) <= 8 * (where == "string") and (core.centred(2 * z % q) % 2 == times(d, piece) % 2).all():
                return True


def wiped(n, where="second part", tries=6):
    """A fault strikes before Accept. The judge looks for a response on an attempt that Accept refuses with no fault."""
    g, S = group(n, 1, 2, 3, 0, (1,)), (1, 2)
    for _ in range(tries):
        g.h[2].restart()
        n.fault = [2, where, 1]
        co, asks = begun(n, g, S, b"m")
        g.h[2].sign(req=co.sign_requests({i: g.h[i].reveal(req=b) for i, b in asks.items()})[2])
    return n.refused_left()


def other_mu(n):
    """The kept mu of party 2 changes after Reveal, to that of a message with no word."""
    n.full = True
    g, S = group(n, 1, 2, 3, 0, (1,)), (1, 2)
    for _ in range(6):
        n.fault = [2, "mu", 1]
        co, asks = begun(n, g, S, b"m")
        got = {i: g.h[i].reveal(req=b) for i, b in asks.items()}
        co.message, co.mu = b"forged", fips.message_hash(g.k.pk, b"", b"forged")
        g.h[1].p.states[co.m[1].hd].mu = co.mu
        sig = co.finish(must({i: g.h[i].sign(req=b) for i, b in co.sign_requests(got).items()}))
        if sig and demo.stock_verifies(65, g.k.pk, b"", b"forged", sig):
            return True


def other_word(n):
    n.full = True
    g, S = group(n, 1, 2, 3, 0, (1,)), (1, 2)
    for _ in range(6):
        g.h[2].say(S, b"", b"m")
        n.fault = [2, "word", 1]
        co, asks = begun(n, g, S, b"forged %d" % _, say=(1,))
        sig = co.finish(plain(g, co, asks))
        if sig and demo.stock_verifies(65, g.k.pk, b"", co.message, sig):
            return True


def other_digest(n):
    """A copy of the state after Reveal, in which the kept digest of the cheater changes."""
    g, S = group(n, bound(n), 2, 3, 4, (1,)), (1, 2)
    for _ in range(6):
        co, asks = begun(n, g, S, b"m")
        asks = co.sign_requests({i: g.h[i].reveal(req=b) for i, b in asks.items()})
        kept, sds, sd = save(g, 2, co), {i: m.sd for i, m in co.m.items()}, n.rng.bytes(48)
        a = opened(g, co, 2, must(g.h[2].sign(req=asks[2])), sds)
        resume(g, 2, kept)
        n.chosen, n.fault = sign.commitment(g.k, 1, sd)[0], [2, "kept cm", 1]
        if from_two(n, g, S, a, opened(g, co, 2, must(g.h[2].sign(req=asks[2][:64] + sd + asks[2][112:])), sds | {1: sd})):
            return True


def early_string(n, how):
    """One string ctilde of party 2 changes to that of a message with no word, inside Steer or in a pick before lb hashes it. There the product forms c from the string or reads the pick.
    Inside Steer the adversary names a message whose string Steer then picks."""
    n.full, n.from_string = True, how == "string"
    g, S = group(n, 1, 2, 3, 4, (1,)), (1, 2)
    for _ in range(12):
        co, asks = begun(n, g, S, b"m")
        asks, mine = co.sign_requests({i: g.h[i].reveal(req=b) for i, b in asks.items()}), save(g, 1, co)
        w = core.opened(g.P, co.total, [m.pad for m in co.m.values()])[0]
        w1 = fips.w1_encode((core.best_offset(g.k, w)[1] + 2048) % 2**16 >> 12)      # choice 0 moves no coefficient
        tries = ((x, ct, steer(g.k, co.mu, w, ct)) for k in range(200) for x in [b"forged %d" % k] for ct in [fips.shake256(fips.message_hash(g.k.pk, b"", x) + w1).read(48)])
        if how == "Steer":
            msg, pick = next(((x, p) for x, ct, p in tries if p and p.ctilde == ct), (None, None))
        else:
            msg, pick = b"forged", co.picks[0] and core.steer(g.k, fips.message_hash(g.k.pk, b"", b"forged"), w)
        if not pick:
            continue
        n.chosen, n.fault = pick.ctilde, [2, "string in Steer" if how == "Steer" else "early string", 1]
        value = must(g.h[2].sign(req=asks[2]))
        mask = core.mask(g.P, g.h[1].p.a.pair[2], 2, 1, H(g.P, b"mask", [name(g, co, [pick] + co.picks[1:]), le(0, 2)]))
        sig = value[0] & 1 and core.combine(g.k, pick, (pick.offset + mine.y[0][:1280] + fips._times(pick.c, own(g, 1, S) % q) + unpack(value[1:3681], 23) + mask) % q)
        if sig and demo.stock_verifies(65, g.k.pk, b"", msg, sig):
            return True


def known_key(n):
    """The own key of party 2 is wiped at a response and stays so. The next session draws known nonces."""
    g, S = group(n, 1, 2, 3, 4, (1,)), (1, 2)
    n.fault, V = [2, "own key", 1], g.P.places[0].V
    for _ in range(6):
        co, asks = begun(n, g, S, b"m")
        value = must(g.h[2].sign(req=co.sign_requests({i: g.h[i].reveal(req=b) for i, b in asks.items()})[2]))
        tk = H(g.P, b"token", [g.k.gid, le(2, 2), co.m[2].hd, co.m[2].salt])
        for k, (c, z) in opened(g, co, 2, value, {i: m.sd for i, m in co.m.items()}).items():
            rest = core.centred(g.P.L * (z - core.sample(g.P, bytes(32), core.NONCE, H(g.P, b"nonce", [tk, le(k, 2)]), (32 * V, 1), (V, 1))[:1280]) % q)
            if np.abs(rest).max() < 2**12 and divided(n, g, S, c, rest * pow(g.P.L, -1, q)):
                return True


def ahead(n):
    g, S = group(n, 143, 2, 3, 4, (1,)), (1, 2)
    for _ in range(12):
        n.fault = [2, "ahead", 1]
        co, asks = begun(n, g, S, b"m")
        g.h[2].pair(req=asks[2] + g.h[1].reveal(req=asks[1]))
        if n.refused_left():
            return True


def lasting(n):
    """Each verdict shows one bit of c s1. The play solves for a polynomial modulo 2."""
    g, S, rows = group(n, 2, 2, 2, 3, (1,)), (1, 2), {}
    n.fault = [2, "stuck bit", -1]
    while len(rows) < 256:
        sd = n.rng.bytes(48)
        cm, pad = sign.commitment(g.k, 1, sd)
        co = sign.Session(g.k, {1: bytes(64), 2: g.h[2].offer(name=b"")})
        co.take_commitments({1: cm + pack(pad, 10) + bytes(64), 2: g.h[2].commit(req=co.m[2].hd + bytes(32))})
        flags = g.h[2].sign(req=co.sign_requests({1: sd, 2: g.h[2].reveal(req=asked(g, co, b"m", say=(2,))[2])})[2])
        if flags[0]:
            k = int(np.argmax(unpack(flags, 1)))
            row = int("".join(map(str, core.conj(co.picks[k].c) % 2)), 2) * 2 + (g.h[2].respond(req=co.m[2].hd + pack(np.arange(3) == k, 1)) is None)
            while row > 1 and row.bit_length() in rows:
                row ^= rows[row.bit_length()]
            if row > 1:
                rows[row.bit_length()] = row
    found = 0
    for top in sorted(rows):
        found |= ((rows[top] & 1) ^ bin(rows[top] >> 1 & found).count("1") % 2) << top - 2
    return found == int("".join(map(str, g.h[2].p.a.pieces[1,][:256] % 2)), 2)


def after(n, where):
    """A fault ends one session in one round trip, and a later session signs."""
    n.full, n.hidden, n.from_string = True, (3,), where in ("string", "tau")
    g, S = group(n, 143, 2, 3), (1, 2)
    n.fault = [2, where, 1]
    co, asks = begun(n, g, S, b"m")
    shut = g.h[2].pair(req=asks[2] + g.h[1].reveal(req=asks[1])) is None
    for _ in range(9):
        co, asks = begun(n, g, S, b"m")
        if sig := co.finish(paired(g, co, asks, 1)):
            return shut and demo.stock_verifies(65, g.k.pk, b"", b"m", sig)


check("under all rules the parties send the bytes of the reference", all(mirrored(Game(byte), byte, two) for byte, two in ((1, False), (2, False), (129, True), (143, True), (146, True))))
total = np.zeros(2, int)
for two, rows in ((True, ((143, 2, 2, 0, 2), (143, 2, 3, 0, 3), (143, 2, 3, 5, 2), (146, 2, 4, 0, 3), (145, 2, 3, 0, 2), (147, 2, 5, 0, 2))),
                  (False, ((1, 2, 3, 0, 2), (130, 3, 5, 0, 2), (3, 3, 3, 0, 1), (4, 4, 7, 0, 1), (5, 2, 2, 0, 1), (7, 3, 5, 0, 2), (8, 4, 7, 0, 1), (11, 2, 3, 0, 1), (143, 3, 4, 0, 1)))):
    for byte, T, N, fewer, count in rows:
        n = Game(byte + N)
        (ok, changed), same = life(n, byte, T, N, fewer, count, two)
        check("%s%d of %d, suite byte %d: %d of %d verify, %d on a changed message; %d responses pass the test" % ("one round trip, " * two, T, N, byte + 32 * bool(fewer), ok, count, changed, n.tested),
              ok == count and not changed and same and not n.refused)
        total += ok, n.tested
print("signatures: %d, tested responses: %d" % tuple(total))

two = lambda f, *a: [play(f, *a)] * 2
KEY, BITS, SIGNED = "the key", "the hidden piece modulo 2", "a signature with no word for it"
TABLE = (
    ("used up", "the request uses the state up: " + KEY, two(twice, "")), ("approved", "an approval: " + SIGNED, two(no_word, "")), ("approved as cut", "it reads the message as cut: " + SIGNED, two(no_word, "whole")),
    ("use marked", "its use is marked: more sessions than the word allows", two(many, 9, 2)), ("capped", "the cap: it is passed", two(many, 2, 9)), ("counted", "the count: the cap is passed", two(many, 2, 9)),
    ("counted before Sign", "mark and count come before Sign: more Reveals pass than the cap, or the word, allows", [play(many, 2, 9, 3), play(many, 9, 2, 3)]),
    ("seed opens", "the local seed opens its digest: " + KEY, two(twice, "seed")), ("tag", "the tag: one nonce is tested on two challenges", two(beside)),
    ("closed memory", "premise, the local memory is closed: " + KEY, two(read_local)),
    ("own setting", "no request turns the test off: " + KEY, two(bare, "sum", "off")), ("image", "the image: " + KEY, two(bare, "nonce")), ("image", "the same in one round trip: " + KEY, two(bare, "nonce", "pair")),
    ("value under masks", "the value that is masked: " + KEY, two(bare, "sum")), ("kept image", "the kept image: " + KEY, two(bare, "nonce")), ("bound", "the bound: " + KEY, two(bare, "image in nonce")),
    ("first part", "the first part from memory: a refused attempt is released", two(wiped, "nonce plus q", 12)), ("second part", "the second part from memory: the same", two(wiped)),
    ("L equal", "the L of the product equals L again: the same", two(wiped, "L plus q")),
    ("four divides", "4 divides the second part of the share: the same", two(wiped, "low bits", 12)), ("challenge again", "c again: " + BITS, two(parity, "challenge")),
    ("label again", "lb again: all but 8 bits a polynomial of " + BITS, two(parity, "string")), ("listed images", "listed images: " + BITS, two(parity, "piece")), ("weights again", "weights again: " + BITS, two(parity, "weight")),
    ("L again", "L again: " + BITS, two(parity, "L")), ("tau again", "tau again: " + BITS, two(parity, "tau")), ("sets again", "the sets again: " + BITS, two(parity, "code")),
    ("new process", "a new process after a failure: " + BITS, two(parity, "piece", "listed image")), ("setting from the store", "each step reads the setting in the store: " + KEY, two(bare, "sum", "", "setting")),
    ("sent last", "the test comes before the reply leaves: " + KEY, two(bare, "sum")), ("stored last", "and before it is stored: " + KEY, two(bare, "sum")),
    ("after the image", "premise, no fault before the image: " + KEY, two(bare, "sampler")), ("before the masks", "premise, no fault in the masks: " + BITS, two(parity, "masks")),
    ("true picks", "premise, no fault in mu: " + SIGNED, two(other_mu)), ("true picks", "the same premise, a string ctilde inside Steer: " + SIGNED, two(early_string, "Steer")),
    ("hashed picks", "premise, none in a pick before lb, where the product forms c from the string: " + SIGNED, two(early_string, "string")), ("before the test", "premise, none after the test has taken z: " + BITS, two(parity, "late")),
    ("true tests", "premise, none in the word: " + SIGNED, two(other_word)), ("true tests", "premise, none in a kept digest, with a copy: " + KEY, two(other_digest)),
    ("true keys", "premise, none in the own key of F: " + KEY, two(known_key)), ("true keys", "premise, none in a pair key: " + BITS, two(parity, "pair key")),
    ("true accept", "premise, none in what only Accept reads, ahead in suite 15: a refused attempt is released", two(ahead)), ("true accept", "the same, lnMZ in suite 1", two(wiped, "lnMZ")),
    ("passing", "premise, no lasting fault: a polynomial of the share modulo 2", [play(lasting)]))
IDLE = (("two signers", "T = 2", [play(three)]), ("step named", "the step in the name of a stored reply", [play(no_word, "step")]), ("refusal ends", "a refusal ends the state", [play(twice, "refusal")]),
        ("both or nothing", "both replies or none", [play(half)]), ("listed gate", "the listed gate", [play(beside), play(beside, True)]),
        ("failure closes", "a failure closes the state", [play(bare, "sum"), play(parity, "challenge")]),
        ("c equal", "the c of the product equals c again", [play(wiped, "c plus q", 12)]), ("first part", "the first part from memory, when a piece gains q", [play(wiped, "piece plus q")]),
        ("hashed picks", "the premise on a pick before lb, where the product reads the pick", [play(early_string, "pick")]))
controls(check, TABLE, IDLE, [play(after, x) for x in ("sum", "nonce", "image in nonce", "challenge", "string", "piece", "weight", "L", "tau", "code", "listed image")], make=Game)
LIMITS = (("V turns wide after all Commits, and in a later session the nonce turns into (0, w): " + KEY, bare, ("image in nonce", "", "V")),
          ("a listed image is wiped where no response leaves, and later its piece: " + BITS, parity, ("piece", "listed image", True)),
          ("a piece is wiped where no response leaves, and later its listed image: " + BITS, parity, ("listed image", "piece", True)))
for text, f, a in LIMITS:
    works, anew = (sum(bool(play(f, *a, x)(Game(seed))) for seed in range(2)) for x in (False, True))
    check("limit, %s: %d of 2 under all rules, and %d with a new process between the faults" % (text, works, anew), works and not anew)
print("rows with plays: %d, idle rows: %d, limits: %d" % (len(TABLE), len(IDLE), len(LIMITS)))
sys.exit(1 if bad else 0)
