"""Moves of a lying coordinator beside f cheaters against the holders of _exact_seeds_party.py. Plays read true values to pick attempts, gates and messages, in place of many more runs.
All else that a move reads is public, has opened, or is the cheaters' own (guess, known, and their points). The last test of a play compares with true values."""
from _exact_seeds_lead import *

NINE, FIVE, FLAT, ASK = dict(N=9, f=4, code=("table", 9, 4)), dict(N=5, f=2), dict(N=4, flat=True), dict(approval=True)
PACKED = dict(FLAT, flag=True, approval=True, packed=("top", "fetch", "low"), kappa=2)
def power(a, e):
    out = np.ones_like(a)
    for bit in bin(e)[2:]: out = out * out % Q; out = out * a % Q if bit == "1" else out
    return out
def divide(d, c): return centre(intt(ntt(d) * power(ntt(c), Q - 2) % Q))
def quiet(w, a, mu):
    """All marks are 0 on true replies. Gives the challenge."""
    t, K = w.true[a], w.keys[w.kid]; c = sample_in_ball(challenge(mu, t.w.w1)); e1, e2 = times(c, K.p1, p).ravel(), times(c, K.p2, p).ravel()
    for x, e in [(t.w, e2)] + [(x, e1[x.at]) for x in t.parts.values()]:
        S = x.slots
        if mark(S, (S.zeta + (S.a * (S.b @ e.reshape(S.a.shape[1], -1).T % p)).sum(1)) % p).any(): return None
    return c
def bad(w, a, c, w1, key=None):
    K, y = w.keys[key or w.kid], w.true[a].y; v = K.mv(y); r = (v - times(c, K.s2)) % Q; false = (w1 != high_bits(v).ravel()).any()
    return false, not false and abs(centre(r - G * high_bits(r))).max() >= G2 - BETA, abs(y + centre(times(c, K.s1))).max() >= G1 - BETA
SEEN = {}
def harm(r):
    """V opened under false high bits or on a low part that fails, or a z that the standard refuses was released."""
    found = set()
    for a in r.atts:
        if ("top", a, "w") in r.told:
            false, low, wide = bad(r.w, a, r.c(a), r.told["top", a, "w"], r.key); V = r.shown("low", a) is not None
            found |= {k for k, x in (("V under false high bits", false and V), ("V on a low part that fails", low and V), ("a refused z", wide and r.out == a)) if x}
    SEEN.setdefault(frozenset(r.w.net.drop), set()).update(found)
    return bool(found)
def hunt(w, batches=8, tries=40, **more):
    for _ in range(batches * bool(w.kid)):
        e = w.batch(4, **more)
        for a, g in zip(e.attempts, e.gates) if e else ():
            m = next((m for m in (b"m%d" % i for i in range(tries)) for c in [quiet(w, a, w.mu(m))] if c is not None and any(bad(w, a, c, w.true[a].w.w1))), None)
            if m and harm(Run(w, [a], [g], m).all()): return True
    return False
def take(w, *whys, fit=lambda t: True, key=None, size=6, **more):
    """A ready attempt, a free gate and, for each of whys, a message on which the standard's pass ends so. Raises Refused if there is no key, a batch is refused, or 80 batches give no such attempt."""
    for _ in range(80 * bool(w.kid)):
        e = w.batch(size, **more, **({"kid": key} if key else {}))
        if not e: break
        for a, g in zip(e.attempts, e.gates):
            ms = [w.find(a, (y,), 50 * i + w.turn, 12, key=key) for i, y in enumerate(whys)] if fit(w.true[a]) else [None]
            if all(ms): w.turn += 100 * w.N; return (a, g, *ms)
    raise Refused("no such attempt")
def safe(play):
    def run(n):
        try: return play(n)
        except Refused: return False
    return run
def whole_key(one, two, polys=5): return one.z is not None and two.z is not None and (divide(one.z - two.z, one.c() - two.c())[:polys] == one.w.keys[one.key].s1[:polys]).all()
def known(w, **more):
    """A release, less the part of the nonce that the cheaters know, is c s1 at all places that they hold for known. Gives the number of these places."""
    a, g, m = take(w, "sign", **more); r = Run(w, [a], [g], m).all(); t = w.true[a].parts.values(); on = w.nonce(t, "known") == 1
    return r.z is not None and ((r.z - w.nonce(t, "guess") - times(r.c(), w.keys[w.kid].s1))[on] % Q == 0).all() and on.sum()
def forged(r, u):
    """From u on all places: Az - ct, then z by linear algebra, and a signature that OpenSSL accepts with no Release sent."""
    K = r.w.keys[r.key]; rhs = (G * r.told["top", r.atts[0], "w"] + G2 - u).reshape(6, 256) + times(r.c(), (K.t1 << 13) + K.t0); M = np.concatenate([K.A[:5].transpose(2, 0, 1), ntt(rhs)[:5].T[:, :, None]], 2)
    for i in range(5):
        M[:, i] = M[:, i] * power(M[:, i, i], Q - 2)[:, None] % Q
        for k in set(range(5)) - {i}: M[:, k] = (M[:, k] - M[:, k, i:i + 1] * M[:, i]) % Q
    sig = r.signature(centre(intt(M[:, :, 5].T)))
    return ("release", r.atts[0], "w") not in r.log and sig is not None and r.w.verify(sig, r.msg)
def low_part(r):
    """u on all places of a released attempt, from z and the public key."""
    K = r.w.keys[r.key]; return (G * r.told["top", r.out, "w"] + G2 - (K.mv(r.z) - times(r.c(), (K.t1 << 13) + K.t0)).ravel()) % Q
def open_gate(w, **more):
    a, g, m = take(w, "sign", **more); r = Run(w, [a], [g], m).go(8).peek().end(); V = r.shown("low")
    return V is not None and forged(r, V - w.true[g].guess)
def top_shows(r): v = r.peek().log.get(("top", r.atts[0], "w")); return v is not None and (v >= 0).sum() >= 256 and (v == r.w.true[r.atts[0]].w.w1)[v >= 0].all()
signed = lambda r: (lambda sig: sig is not None and r.w.verify(sig, r.msg, r.ctx, r.key))(r.signature())
def two_shifts(one, two, x):
    v, u, w = one.peek().shown("shift", None, x), two.peek().shown("shift", None, x), one.w; K = w.keys[w.kid]; t = w.true[one.atts[0]]; S = (t.w if x == "w" else t.parts[x]).slots
    return v is not None and u is not None and ((v - u) % p == times(one.c() - two.c(), K.s2 if x == "w" else K.s1, p).ravel()[S.place]).all()
hush = lambda told, r: told.update({k: 0 * v for k, v in told.items() if k[0] == "mark"})
roomy = lambda t: abs(t.parts["K"].y).max() < G1 - 400      # K can serve in an attempt that signs
def free_K(w, **more): a, g, m = take(w, "low", fit=roomy, **more); Run(w, [a], [g], m).all(); return w.true[a].K
SIZES = {}
def only_top(r):
    """Whether w1 shows. The run then goes on, on made-up replies with no mark, and SIZES notes how many places showed and whether Shift or Release ran."""
    shows = top_shows(r); count = shows and int((r.log["top", r.atts[0], "w"] >= 0).sum()); r.lie = hush; r.all()
    if shows: SIZES.setdefault("top", []).append((count, r.shown("shift") is not None, r.out is not None))
    return shows or r.out is not None
def again(make, n=25): return lambda net: any(make(net) for _ in range(n))


# ---- Table A
def two_sets(n): w = World(n, N=5, T=3); a, g, m, m2 = take(w, "sign", "sign"); return whole_key(Run(w, [a], [g], m).all(), Run(w, [a], [g], m2, O=(1, 4, 5)).all())
def early_top(ask):
    def play(n):      # holder 2 alone gets the first request, and a second online set leaves it out
        w = World(n, N=4, T=3, approval=ask); a, g, m = take(w, "sign"); one = Run(w, [a], [g], b"first", to=(2,)).go(int(ask))
        return top_shows(one) and signed(Run(w, [a], [g], m, O=(1, 3, 4)).all())
    return play
def late_free(n, **more):      # one holder alone gets the pass of check 1, and a second online set leaves it out
    w = World(n, **(more or dict(N=5, T=4)), flat=True); (a, g, m), (b, _, m2) = take(w, "sign"), take(w, "sign"); one = Run(w, [a], [g], m).go(4).go(1, only={4}).peek().end()
    two = Run(w, [b], [g], m2, O=(1, 2, 3, w.N)).all(); V = one.log.get(("low", a, "w"))
    good = V is not None and two.z is not None and (V >= 0).any() and ((V - two.shown("low") + low_part(two) - w.stock(a, one.mu).u) % Q == 0)[V >= 0].all()
    if good: SIZES.setdefault("late", []).append(int((V >= 0).sum()))
    return good
def weak(*weights): return lambda n: known(World(n, **FIVE, codes=dict(y=("weights", *weights))), turn=0) == 1280
def near_places(n, P, count=30):
    """The near places of y in honest signatures. Nothing is picked: each attempt runs once, on a message of its own."""
    w, near, got, name = World(n, P, bad=()), 0, 0, itertools.count()
    while got < count:
        e = w.kid and w.batch(8)
        if not e: raise Refused("no batch")
        for a, g in zip(e.attempts, e.gates):
            y = w.true[a].y; out = got < count and signed(Run(w, [a], [g], b"m%d" % next(name)).all()); got += out; near += out * ((y <= 512 - G1) | (y >= G1 - 511)).sum()
    return near
def no_room(n):      # a cap of 0 on the blocks of K and F
    P = profile(); [P["parts"][k].update(caps=(0,) + P["parts"][k]["caps"][1:]) for k in "KF"]; return near_places(n, P) == 0
def heavy(kind, weight, alone=False): return lambda n: hunt(World(n, codes={kind: ("weights", weight, 1)}, further={kind: ("leaders", 1)} if alone else {}), 60 if alone else 8)      # alone: key generation keeps leaders
def further(kind, weight): return lambda n: hunt(World(n, further={kind: ("weights", weight, 1)}))
def no_group(n): return known(World(n, cut="omit"), turn=1) == 1280
def inside(n): w = World(n, bad=(), **FIVE, cut="inside"); return w.taken and not w.kid
def whole_K(n):
    w = World(n, kept=5); a, g, m, m2 = take(w, "low", "sign"); one = Run(w, [a], [g], m).all(); e = w.batch(1, K=[w.true[a].K]); two = Run(w, e.attempts, e.gates, m2).all()
    return signed(two) and (one.shown("top") == two.shown("top")).all()
def short_tree(n): P = profile(); P["parts"]["w"]["blocks"][128:] = np.arange(64); return hunt(World(n, P))
def narrow_index(n):
    w = World(n, width=2); e = w.kid and w.batch(5)
    if not e: return False
    one, two = (Run(w, [e.attempts[i]], [e.gates[i]], b"m%d" % i).go(1).peek() for i in (0, 4))
    return ((one.shown("fetch") - two.shown("fetch"))[-1] % p == times(one.c() - two.c(), w.keys[w.kid].s2, p).ravel()[::64]).all()
def dealt(admit):
    def play(n): w = World(n); w.setup("dealt", w.all, origin="a dealer"); return (not admit or w.admit("dealt")) and known(w, setup="dealt") == 1280
    return play
def small_f(n): w = World(n, **FIVE); w.setup("small", w.all, f=1); return w.admit("small") and known(w, setup="small") == 1280
def restart(n):
    w = World(n); a, g, m, m2 = take(w, "sign", "sign"); disk = {j: copy(h.items) for j, h in w.h.items()}; one = Run(w, [a], [g], m).all()
    for j, h in w.h.items(): h.restart(disk=disk[j], kept={})
    return whole_key(one, Run(w, [a], [g], m2).all())
def false_z(n):
    w = World(n); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m).all(); z = r.z.copy(); z[0, 0] += 1; sig = r.signature(z)      # a cheater in a panel shifts its piece
    return sig is not None and len(sig) == 3309 and not w.verify(sig, m)
def moved_hints(n, count=40):
    """The fewest hints that the rule of the coordinator sets on a z with one to eight small random shifts in the piece of the cheater."""
    w = World(n); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m).all(); K, least = w.keys[w.kid], 1536
    for i in range(count):
        z = r.z.ravel().copy(); z[n.rng.choice(426, 1 + i % 8, replace=False)] += n.rng.choice([-3, -1, 1, 2, 16], 1 + i % 8)
        least = min(least, int((high_bits(K.mv(z.reshape(5, 256)) - times(r.c(), K.t1 << 13)).ravel() != r.told["top", a, "w"]).sum()))
    return least


# ---- Table B
def outsiders(n):
    w = World(n, N=5, M=3); outs = (4, 5) if w.batch(1, outs=(4, 5)) else (); a, g, m, m2 = take(w, "sign", "sign", outs=outs)
    return whole_key(Run(w, [a], [g], m).all(), Run(w, [a], [g], m2, O=(1, 4, 5)).all())
def seats(n): return known(World(n, **NINE), dealers=(1, 2, 3, 4, 5, 1, 2, 3, 4), size=3) >= 400
def other_code(n): return known(World(n, **FIVE), turn=0, codes=dict(y=("weights", 1, 1), x=("leaders", 2), p=("leaders", 2))) == 1280
def on_shown_K(w, shown, K, e):
    m = e and e.attempts and w.find(e.attempts[0], ("sign",)); r = m and Run(w, e.attempts, e.gates, m).all()
    return bool(r) and r.z is not None and K in shown and (divide(r.z[:3] - shown[K].y.reshape(3, 256), r.c()) == w.keys[w.kid].s1[:3]).all()
def two_batches(n): w = World(n); K = free_K(w); one, two = Batch(w, w.order(1, K=[K])), Batch(w, w.order(1, K=[K])); return on_shown_K(w, two.spoil(), K, one.finish())
def after_fail(n): w = World(n); K = free_K(w); one = Batch(w, w.order(1, K=[K])); shown = one.spoil(); one.fail(); return on_shown_K(w, shown, K, w.batch(1, K=[K]))
def key_read(least, **more):
    def play(n): w = World(n, **more); got, true = w.read; on = got != 99; return bool(w.kid) and on.sum() >= least and (got == true)[on].all()
    return play
def masks_read(n):      # Shift less a known mask is a coefficient of c s2, and empty slots read place 0
    w = World(n, **NINE); a, g, m = take(w, "low", size=2); r = Run(w, [a], [g], m).go(2).peek(); S = w.true[a].w.slots; on = S.guess >= 0
    return on.sum() >= 5 and ((r.shown("shift") - S.guess) % p == times(r.c(), w.keys[w.kid].s2, p).ravel()[S.place])[on].all()
def moved_D(n): return hunt(World(n), lie=lambda D: D.__setitem__(..., (D + 16 * 700) % Q))
def outside_word(n):
    w = World(n, N=5, T=4); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m, O=(2, 3, 4, 5)).go(2); w.h[3].drop(item=g, link=1); return r.all().signature() is None
def stall(**more):
    def play(n): w = World(n, bad=(), **more); a, g, m = take(w, "sign"); return Run(w, [a], [g], m).all().signature() is None
    return play
def none_carried(n):
    w = World(n, carry=False); a, g, m = take(w, "z"); one = Run(w, [a], [g], m).all(); K = free_K(w)
    return bool(w.batch(1, K=[w.true[a].K])) or any(harm(Run(w, e.attempts, e.gates, b"m", lie=hush).all()) for e in [w.batch(1, K=[K])] if e)


# ---- Table C
def outside_O(n):      # the cheater holds seeds of the set-up and is no preparer; two online sets meet in it alone
    w = World(n, N=5, M=4, T=3, bad=(5,)); a, g, m, m2 = take(w, "sign", "sign")
    return whole_key(Run(w, [a], [g], m, O=(1, 2, 5)).all(), Run(w, [a], [g], m2, O=(3, 4, 5)).all())
def other_key(n):      # attempts of one key in runs under another, with true replies
    w = World(n); B = w.keygen()
    return any(harm(Run(w, [a], [g], kid=B).all()) for e in (w.batch(8) for _ in range(5)) for a, g in zip(e.attempts, e.gates))
def other_context(n):
    w = World(n); a, g, m = take(w, "sign"); w.h[2].approve(kid=w.kid, context=b"pay", message=m); return signed(Run(w, [a], [g], m, approve=()).all())
def other_mu(n):
    w = World(n); a, g, m = take(w, "sign"); w.h[2].approve(kid=w.kid, context=b"", message=b"approved")
    r = Run(w, [a], [g], m, approve=(), fields=dict(mu=w.mu(m), digest=H("message", formatted(b"", b"approved"))), lie=hush).all(); return signed(r)
def asked(n, **more): w = World(n, **ASK, **more); e = w.batch(2); return (w, *e.attempts, *e.gates)
def never_passed(n):
    w, a, b, g, g2 = asked(n); one = Run(w, [a], [g], approve=(), to=(3,)).go(1); return only_top(Run(w, [b], [g2], approve=(), kept=one.g0))
def kept_on(what, restart=False):
    def play(n):      # an approval is kept, and a later request differs in one field; a move counts if no honest party has approved its message under its key, or, on S, if holder 3 of the new S has not
        w, a, b, g, g2 = asked(n); one = Run(w, [a], [g], b"approved").go(1).end(); more = dict(msg=b"approved")
        if what == "kid": more["kid"] = B = w.keygen(); e = w.batch(1, kid=B); b, g2 = *e.attempts, *e.gates
        if what == "message": more["msg"] = b"other"
        if what == "S": more["S"] = (1, 3)
        if restart: old = {j: copy(h.kept) for j, h in w.h.items()}; [h.restart(disk={}, kept=old[j]) for j, h in w.h.items()]; e = w.batch(1); b, g2 = *e.attempts, *e.gates
        r = Run(w, [b], [g2], approve=(), kept=one.g0, **more)
        return only_top(r) and (r.kid, b"", r.msg) not in w.h[3 if what == "S" else 2].approved
    return play
def any_sum(n): w, a, b, g, g2 = asked(n); return only_top(Run(w, [a], [g], approve=()).go(1))
def replayed(n):
    w, a, b, g, g2 = asked(n); one = Run(w, [a], [g], b"approved").approval().end(); return only_top(Run(w, [b], [g2], b"other", approve=()).approval(lambda j, v: one.macs[j, v]))
def reflected(n):
    w, a, b, g, g2 = asked(n); r = Run(w, [a], [g], S=(2, 3), approve=(2,)); return only_top(r.approval(lambda j, v: r.macs.get((v, j))))
def by_rank(n):      # holders 9, 10 and 11 of eleven, of whom 11 cheats: V less 8/11 of c times its point holds 3/11 of c s2
    few = (9, 10, 11); w = World(n, N=11, M=3, lists=(few,), bad=(11,)); w.setup("few", few); w.admit("few"); K = w.keys[w.kid]; own, inv, e = K.s2 + 11 * K.slope["s2"], pow(11, -1, Q), np.arange(11)
    for _ in range(15):
        x = w.batch(4, setup="few", prep=few)
        for r in (Run(w, [a], [g], O=few, S=(9, 11)).all() for a, g in zip(x.attempts, x.gates)):
            if r.shown("low") is None: continue
            fit = ((r.shown("low") - times(r.c(), own).ravel() * (8 * inv % Q))[:, None] - 3 * e * inv + 200) % Q < G + 2500
            if (fit.sum(1) != 1).any(): return False
            ext = np.concatenate([-r.c(), r.c()]); M = inverse([ext[256 + i - np.arange(256)] for i in range(256)], 11)
            if M is not None: return (centre(fit.argmax(1).reshape(6, 256) @ M.T, 11) == K.s2).all()
def solved(A, b, m):
    A = np.concatenate([A, b[:, None]], 1) % m
    for i in range(A.shape[1] - 1):
        k = i + np.nonzero(A[i:, i])[0]
        if not len(k): return None
        A[[i, k[0]]] = A[[k[0], i]]; A[i] = A[i] * pow(int(A[i, i]), -1, m) % m; t = A[:, i].copy(); t[i] = 0; A = (A - t[:, None] * A[i]) % m
    return A[:A.shape[1] - 1, -1]
def uncovered(few):
    def play(n):      # the last 16 test slots are empty, so the tops of their bundles are linear in s2
        w = World(n, **(dict(N=5, T=4, flat=True, packed=("fetch",), kappa=2) if few else PACKED)); more = {} if few else dict(setup=w.setup("bare", w.all, anchors=()))
        if not (w.kid and (few or w.admit("bare"))): return False
        K, e, rows, half = w.keys[w.kid], w.batch(9, **more), [[] for _ in range(6)], (p + 1) // 2
        for a, g in zip(e.attempts, e.gates):
            r = Run(w, [a], [g], O=(1, 3, 4, 5) if few else None, lie=hush); r = (r if few else r.approval(setup="bare")).go(3).peek().end()
            if not hasattr(r, "tops"): return False
            (tops, points), c = r.tops, r.c(); slope = (points - (np.arange(64) == 0)) * np.array([1, half])[np.arange(26) % 2, None] % p; own = [times(c, K.points[s], p).reshape(24, 64) for s in (0, 1)]
            ext = np.concatenate([-c, c]); turn = ext[256 + np.arange(256)[:, None] - np.arange(256)].reshape(4, 64, 256)      # row i gives coefficient i of c s
            for j in range(5, 13):
                for h in range(24): rows[h // 4].append(np.r_[(slope[2 * j + 1] * half - slope[2 * j]) % p @ turn[h % 4], tops[j, h] - slope[2 * j] @ own[0][h] + slope[2 * j + 1] @ own[1][h] * half])
        return all((lambda x: x is not None and (centre(x, p) == K.s2[i]).all())(solved(np.array(t)[:, :256], np.array(t)[:, 256], p)) for i, t in enumerate(rows))
    return play
def two_forms(n):      # an approved M' of 96 bytes is read as mu and a digest
    w, a, b, g, g2 = asked(n); m = bytes(range(94)); M = formatted(b"", m); one = Run(w, [a], [g], m).go(1).end()
    return only_top(Run(w, [b], [g2], approve=(), kept=one.g0, fields=dict(mu=M[:64], digest=M[64:])))
def ahead(n):      # two openings under one last mask, solved for the near places
    w = World(n); count = lambda x: int((x.slots.place > 0).sum()); a, g, m = take(w, "sign", fit=lambda t: count(t.w) in (2, 3) and count(t.parts["K"]) <= 1 and not count(t.parts["F"]))
    one = Run(w, [a], [g], b"", program="ahead").all(); two = Run(w, [a], [g], m).all()
    if (a, 1) not in one.checks or not signed(two): return False
    (v1, o1), (v2, o2) = one.opened(a, 1), two.opened(a, 1); o2["w", "a"] = o2["w", "a"] - o1["w", "a"]; aim, D = v2 - v1, {}
    for x in "wKF":
        A, B = o2[x, "a"], o2[x, "b"]; aim = aim - A[:, 0].sum(0) - B[:, 0].sum(0); D[x] = ((A - A[:, :1])[:3, :, None] + (B - B[:, :1])[:3, None]).reshape(3, -1, 26)
    key = lambda v: (v % p @ p**np.arange(5)).ravel()
    _, i, j = np.intersect1d(key(D["w"][0][:, None, :5] + D["w"][1][None, :, :5]), key(aim[:5] - D["w"][2][:, None, :5] - D["K"][0][None, :, :5]), return_indices=True)
    fit = [(x // 1536, x % 1536, y // 768, y % 768) for x, y in zip(i, j) if not ((D["w"][0][x // 1536] + D["w"][1][x % 1536] + D["w"][2][y // 768] + D["K"][0][y % 768] - aim) % p).any()]
    return fit == [(*w.true[a].w.slots.place[:3], w.true[a].parts["K"].slots.place[0])]
def other_y(n):
    w = World(n, **PACKED); (a, g, m), (b, g2, m2) = take(w, "sign"), take(w, "sign"); t = w.true[b]
    return whole_key(Run(w, [a], [g], m, wires=dict(K=t.K, F=t.F)).all(), Run(w, [b], [g2], m2).all())
def other_x(n):
    w = World(n, **PACKED); (a, g, m), (b, g2, m2) = take(w, "sign"), take(w, "sign"); one = Run(w, [a], [g], m, wires=dict(x=b)).all(); V = one.shown("low")
    return V is not None and ((16 * V + one.told["top", a, "w"]) % Q % 16 == w.true[b].w.w1).sum() > 1500 and signed(Run(w, [b], [g2], m2).all())
def other_slot(n):
    w = World(n, **PACKED); a, g, m = take(w, "sign"); r = Run(w, [a], [g], m, slots=(512, 640)).all(); K = w.keys[w.kid]
    return r.z is not None and ((abs(centre(r.z.ravel() - times(r.c(), K.point).ravel() * (Q + 1) // 2)) > Q // 4) == centre(times(r.c(), K.s1)).ravel() % 2)[512:640].all()
def counted(bits, fits, **more):
    def play(n):      # a pass with over 55 hints, on which the count under R fits
        w = World(n); R = 2 * (2**bits - 1)
        for _ in range(400):
            a, g, m, *_ = take(w, "sign", "sign", "sign"); V = lambda r: r.u + w.true[g].m; ends = lambda r: (hints(np.maximum(V(r) - R, 197), r.e0, r.w1), hints(np.minimum(V(r), G - 197), r.e0, r.w1)); r = w.stock(a, w.mu(m))
            m = r.hints > 42 and V(r).max() <= G + R and w.find(a, ("hints",), 1000, 600, lambda r: V(r).max() <= G - 197 + R and fits(*ends(r)))
            if m: r = Run(w, [a], [g], m, **more).all(); return r.z is not None and w.stock(a, r.mu).hints > 55
    return play
def short_check(P={}, **more): return lambda n: (lambda w: any(harm(Run(w, [a], [g], m, lie=hush, **more).all()) for _ in range(40) for a, g, m in [take(w, "z")]))(World(n, **P))
def two_runs(n): w = World(n); e = w.batch(2); a = e.attempts[0]; one, two = (Run(w, [a], [g], m) for g, m in zip(e.gates, (b"one", b"two"))); return two_shifts(one.go(2), two.go(2), "w")
def one_gate(order=0, **more):
    def play(n):      # two runs side by side on one gate
        w = World(n, **more); (a, g, m), (b, _, m2) = take(w, "sign"), take(w, "sign"); one, two = Run(w, [a], [g], m), Run(w, [b], [g], m2); k = 4 if more else 7
        one.go(k - 1 + order); two.go(k - 1); one.go(2 - order).peek(); two.all(); V = one.shown("low")
        return V is not None and two.z is not None and forged(one, V - two.shown("low") + low_part(two))
    return play
def left_K(w):
    """A run on two attempts, of which the first has closed at its mark."""
    for _ in range(40):
        e = w.batch(6); low, on = ([a for a in e.attempts if (w.stock(a, w.mu(b"m")).why == "low") == x] for x in (True, False))
        if low and on and roomy(w.true[low[0]]): return w.true[low[0]].K, Run(w, [low[0], on[0]], e.gates[:1]).go(4)
def late_close(first):
    def play(n): w = World(n); K, r = left_K(w); one = Batch(w, w.order(1, K=[K])); r.end(); two = Batch(w, w.order(1, K=[K])); a, b = (one, two) if first else (two, one); return on_shown_K(w, a.spoil(), K, b.finish())
    return again(play)
def two_readers(n):
    w = World(n); K, r = left_K(w); one = w.batch(1, K=[K]); r.end(); two = w.batch(1, K=[K])
    return two_shifts(*[Run(w, e.attempts, e.gates, m, lie=hush).go(5) for e, m in ((one, b"one"), (two, b"two"))], "K")


KEY, PART, HARM, FORGED, TOP = "two releases on one nonce give s1", "a release on a K that a spoil has shown gives three polynomials of s1", "V or z opens where the standard refuses", "V gives a signature with no Release", "a third of w1 opens on a message that no honest party has approved under this key"
KNOWN, FALSE, MEMBER = "a release shows c s1 on the whole nonce", "a message is signed that no honest party has approved", "a third of w1 opens though an honest member of S has not approved"
PART += " (the spoil of the ideal batch)"
TABLE = [("two sets meet", KEY, [two_sets]), ("Top from all of a free O", "w1 opens on one message, and the attempt signs another", [early_top(False)]),
         ("approval on a fixed O, Top from all of a free O", "a third of w1 opens on one message, and the attempt signs another", [early_top(True)]),
         ("late mark only with the flag", "two low parts under one gate give u of an attempt that is not released", [late_free]), ("more than f seats", KNOWN, [weak(1)]), ("rank", KNOWN, [weak(1, 1, 0)]),
         ("Q of nonces", HARM, [heavy("y", 256), heavy("y", 256, True)]), ("Q modulo p", HARM, [heavy("p", 60), heavy("p", 60, True)]), ("Q of further codes", HARM, [further("y", 256), further("p", 60)]), ("no 8191 in key generation", HARM, [lambda n: hunt(World(n))]),
         ("packed only among all, all preparers for a packed run, covers over the preparers", "nine bundles of Fetch give all of s2", [uncovered(True)]), ("one ripple", HARM, [lambda n: hunt(World(n, N=11, f=5, ripple=18), 4)]),
         ("each set in a group", KNOWN, [no_group]), ("the cut serves gates", FORGED, [lambda n: open_gate(World(n, **NINE, cut="omit"), turn=4, size=3)]), ("a group lacks its leader", "a profile is taken under which an honest key generation fails", [inside]),
         ("parts", "w1 opens on one message, and the same nonce signs another", [again(whole_K, 3)]), ("each block once", HARM, [short_tree]), ("delta", "30 honest signatures hold no near place of y", [no_room]),
         ("least coordinates", HARM, [short_check(dict(short=1))]), ("ten bits", FORGED + " (b = 0)", [lambda n: open_gate(World(n, b=0))]),
         ("field of an index", "two replies to Fetch differ by 24 coefficients of (c - c')s2", [narrow_index]), ("own origin", KNOWN, [dealt(True)]), ("f of the key", KNOWN, [small_f]),
         ("restart drops items", KEY, [restart]), ("Verify", "a false signature goes out on the first 55 hints", [false_z]),
         ("admitted for this key", KNOWN, [dealt(False)]), ("no outsider, O inside the preparers", KEY, [outsiders]), ("distinct dealers", "a release shows c s1 at 400 or more known places", [seats]),
         ("lock at Join", PART, [again(two_batches)]), ("program from the profile", FORGED + " (b = 0), or " + KNOWN, [lambda n: open_gate(World(n), b=0), other_code]),
         ("all sets without the dealer", "key generation shows 1,500 or more coefficients of the key; a release shows c s1 at 400 or more places; Shift shows coefficients of c s2", [key_read(1500, **NINE), lambda n: known(World(n, **NINE), size=3) >= 400, masks_read]),
         ("the group of a leader", "key generation shows the whole key; " + KNOWN, [key_read(2816), lambda n: known(World(n), turn=1) == 1280, lambda n: known(World(n, opens=False), turn=1) == 1280]),
         ("a fresh residue of the set", KNOWN, [lambda n: known(World(n), turn=0) == 1280]), ("the family of a gate", FORGED, [lambda n: open_gate(World(n), turn=1), lambda n: open_gate(World(n, **NINE), turn=4, size=3)]),
         ("fresh bits of the set", FORGED, [lambda n: open_gate(World(n), turn=0), lambda n: open_gate(World(n, family="all"), turn=0)]), ("the row of D", HARM, [moved_D]),
         ("plus 8191", "an honest run gives no signature", [stall(), stall(opens=False)]), ("short steps for leaders only", "the same", [stall(codes=dict(x=("weights", 1, 1)))]),
         ("fail drops", PART, [again(after_fail)]), ("word of the coordinator", "a cheater outside O stops a run among honest parties", [outside_word]),
         ("O inside the preparers", KEY, [outside_O]), ("kid of the items", HARM, [other_key]), ("context in the message", FALSE + " in this context", [other_context]), ("mu from the approval", FALSE, [other_mu]),
         ("an attempt is taken", "two values of Shift differ by coefficients of (c - c')s2", [two_runs]), ("lock of the gate, gate still locked", FORGED, [one_gate(), one_gate(**FLAT)]),
         ("no other run", "two openings under one last mask give the near places of a released attempt (the run ahead leaves its attempt ready)", [ahead]), ("second sharings from the record", KEY + "; V shows w1 of another attempt, which then signs", [other_y, other_x]),
         ("a point in its own slot", "a release shows the parity of 128 coefficients of c s1", [other_slot]), ("R from the profile", "a release with over 55 hints (the request names b = 8)", [counted(8, lambda lo, hi: (lo | hi).sum() <= 55, b=8)]),
         ("coordinates from the profile", HARM, [short_check(short=1)]), ("anchors for a run", "nine bundles of Fetch give all of s2", [uncovered(False)]), ("a byte for the form", TOP, [two_forms]), ("points by number", "V gives all of s2", [by_rank]),
         ("sums stay out of the chain", "an honest run gives no signature", [stall(), stall(**ASK)]), ("own test", TOP, [never_passed]), ("kid of the approval", TOP, [kept_on("kid")]), ("message of the approval", TOP, [kept_on("message")]),
         ("S of the approval", MEMBER, [kept_on("S")]),
         ("test of the sum", TOP, [any_sum]), ("g0 in the MAC", TOP, [replayed]), ("ends in the MAC", MEMBER, [reflected]),
         ("sure places after Band", "a release with over 55 hints", [counted(10, lambda lo, hi: (lo & hi).sum() <= 55)]),
         ("close acts on its own locks", PART, [late_close(True)]), ("close acts on its own locks, pass acts on its own locks", PART + ", in the other order", [late_close(False)]),
         ("close acts on its own locks, K bound", "two values of Shift differ by coefficients of (c - c')s1", [two_readers])]
IDLE = [("Q of roundings", "the bound on Q+ for roundings (at 256)", [heavy("x", 256)]), ("ten bits", "b = 10, at b = 9", [lambda n: open_gate(World(n, b=9)), lambda n: hunt(World(n, b=9), 3)]),
        ("late mark only with the flag", "the flag for a late mark, at T = M", [lambda n: late_free(n, N=4)]), ("restart drops approvals", "the drop of kept approvals at a restart", [kept_on("message", True)]),
        ("approval on a fixed O", "approval only on a fixed O, alone", [early_top(True)]), ("Top from all of a free O", "Top from all of a free O, beside a round of approval", [early_top(True)]),
        ("no outsider", "no outsider, alone", [outsiders]), ("packed only among all, all preparers for a packed run", "packing only at T = M and all preparers in a packed run, with covers over the preparers", [uncovered(True)]),
        ("packed only among all, covers over the preparers", "packing only at T = M and covers over the preparers", [uncovered(True)]), ("all preparers for a packed run, covers over the preparers", "all preparers in a packed run and covers over the preparers", [uncovered(True)]),
        ("pass acts on its own locks", "the pass on its own locks, alone", [late_close(False)]), ("close acts on its own locks", "the close on its own locks, in the two orders that a second rule stops", [late_close(False), two_readers]), ("no K outlasts its attempt", "the erasure of K where none is carried", [none_carried]),
        ("copy of mu", "the equal copy of mu", [other_mu]), ("lock of the gate", "the lock of the gate, alone", [one_gate(), one_gate(1), one_gate(**FLAT), one_gate(**FLAT, flag=True)]),
        ("gate still locked", "the test at the mark, alone", [one_gate(), one_gate(**FLAT)]), ("K bound", "the test that K is bound, alone", [two_readers])]
TABLE, IDLE = ([(a, b, [safe(x) for x in c]) for a, b, c in t] for t in (TABLE, IDLE))
