#!/usr/bin/env python3
"""Graupel's lock: noise, Renyi cost, decoding failure, samples and bytes of each form, and the traffic of the checked form.
Run: python3 code/calc/security/generator-lock-budget.py   (numpy; seconds). Expected: tables, controls, and PASS in the last line.
The part on a verdict under encryption (security/generator-lock.md, section 4) is a rough count on a form that is not specified. Levels keep
their size at degree 61,440, a ring bears the bits a dimension that Graupel's ring bears, and a word of a transform costs what it costs there.
Each polynomial is priced as the engine's odd look-up, scaled by its products and its terms, with the unit costs of _generator_work.py on
longer moduli than they were fitted to. Ten levels a digit are priced on the same polynomials, though an interleaved order takes more of them.
The steps that bring v into a slot and open the bit are left out."""
import math, re, sys
import numpy as np
import _generator_work as gw
np.seterr(over="ignore")
p, W = 769, 2048                     # lock modulus, wire modulus
lg = math.log2
N = 2.0**60                          # attempts
BL = 2.0**-101.492                   # bound on the error of the statistic v
SUMP = sum(p**k for k in range(4))
CELLS = [(3, 5), (17, 25), (67, 100), (128, 128)]

def dgauss(s, cut=20):
    x = np.arange(-cut, cut + 1); w = np.exp(-x * x / (2 * s * s)); return x, w / w.sum()
def uni(L):
    x = np.arange(-(L // 2) + 1 - (L % 2), L // 2 + 1); return x, np.full(L, 1.0 / L)

def signs(ws):
    d = np.array([1.0])
    for w in ws:
        k = np.zeros(w + 1); k[0] = k[w] = .5; d = np.convolve(d, k)
    return np.arange(len(d)) - len(d) // 2, d

def l1_bound(x, w, n, secrets, eps):   # Chernoff bound on |D|_1 for all secrets, but for eps
    best = 1e18
    for lam in np.concatenate([np.geomspace(1e-4, 0.01, 200), np.linspace(0.01, 6, 1200)]):
        m = math.log(float((w * np.exp(lam * np.abs(x))).sum()))
        best = min(best, (n * m + math.log(secrets / eps)) / lam)
    return best
def l2sq_bound(x, w, n, secrets, eps):
    best = 1e30; top = float(np.abs(x).max())
    for lam in np.geomspace(1e-8, 0.2, 1500):
        e = lam * x.astype(float) ** 2
        if e.max() > 600: continue
        m = math.log(float((w * np.exp(e)).sum()))
        best = min(best, (n * m + math.log(secrets / eps)) / lam)
    return min(best, n * top * top)

def renyi_worst(a, places, l1, sig, dup):     # nats; every matrix, in the worst case
    err = W * 384 * l1 * BL * SUMP * dup
    return a * N * places * (err / sig) ** 2
def renyi_tail(a, places, l2sq, sig, dup):    # nats; unstructured matrices, each query point fails with 2^-384
    x = 384 * math.log(2); v = (p * p - 1) / 12 * l2sq
    tot = v * places * (1 + 2 * math.sqrt(x / places) + 2 * x / places)
    return a * N * tot * (W * BL * SUMP * dup / sig) ** 2
def loss_bits(f, level=192):          # best order among the powers of 2 up to 16,384: RD/ln2 + level/a, RD linear in a
    return min((f(a) / math.log(2) + level / a, a) for a in [2**i for i in range(1, 15)])

def power(k, m):                      # the sum of m draws by direct convolution, which keeps the far cells accurate
    d = np.array([1.0])
    for _ in range(m): d = np.convolve(d, k)
    return d

def fail_place(x, w, sig_flood, m, bits, dither):
    """Chance that one coordinate decodes wrongly: m explicit noises (e + f) W/p, with f uniform on [0, 1) if dither, and m floods."""
    half = W / 2 ** (bits + 1)
    if x is None:
        return math.erfc(half / (sig_flood * math.sqrt(2 * m)))
    G = 8; whole = power(w, m); d = np.zeros(len(whole) * G); d[::G] = whole
    if dither: d = np.convolve(d, power(np.full(G, 1 / G), m))  # f on a grid of 1/8, which has 63/64 of its variance
    mean = G * float((np.arange(len(w)) * w).sum()) + dither * (G - 1) / 2; keep = d > 0
    c = (np.arange(len(d))[keep] - m * mean) / G * W / p; s = math.sqrt(m * (sig_flood**2 + dither * (W / p / G)**2 / 12)) * math.sqrt(2)
    er = np.vectorize(math.erfc)
    return float((d[keep] * 0.5 * (er((half - c) / s) + er((half + c) / s))).sum())

def pick(x, w, sig, m, grid, cap=0.011):       # the most bits a coordinate that lose at most 1.1% of attempts; the loss is printed
    for b in (4, 3, 2, 1):
        pl = -(-256 // b) * m; f = fail_place(x, w, sig, m, b, grid) * pl
        if f <= cap: return b, pl, f
    return 1, 256 * m, fail_place(x, w, sig, m, 1, grid) * 256 * m

tern = (np.array([-1, 0, 1]), np.array([.25, .5, .25]))
forms = [  # name, secret distribution, n, secrets, explicit noise distribution, flood, dup
 ("as specified: ternary, noise split from one flood", tern, 960, 5, None, 4.250945, 1),
 ("textbook, secrets exactly Gaussian 1.5 (a dealer), 5 secrets", dgauss(1.5), 960, 5, dgauss(1.5), 2.0, 1),
 ("textbook, secrets from 20 signs, 5 secrets (add the factor 0.24)", signs([1]*20), 960, 5, dgauss(1.5), 2.0, 1),
 ("textbook, secrets from 16 weighted signs, 5 secrets (add the factor 0.08)", signs([1]*6+[2]*7+[4]*3), 960, 5, dgauss(1.5), 2.0, 1),
 ("textbook, secrets from 20 signs, 10 secrets in pairs (add the factor 0.47)", signs([1]*20), 960, 10, dgauss(1.5), 2.0, 2),
 ("the generator's problem: secrets uniform on 16, noise a ramp on 16, n 767, 5 secrets", uni(16), 767, 5, (np.arange(16), np.arange(16, 0, -1) / 136.0), 2.0, 1),
 ("as specified, 10 secrets in pairs", tern, 960, 10, None, 4.250945, 2),
 ("uniform secrets mod p, torus noise", uni(769), 960, 5, None, 4.250945, 1),
]
ok = True
for name, (sx, sw), n, secrets, noise, sig, dup in forms:
    l1 = 729 if name.startswith("as specified") else l1_bound(sx, sw, n, secrets, 2.0**-195)
    l2 = 729 if name.startswith("as specified") else l2sq_bound(sx, sw, n, secrets, 2.0**-195)
    print(f"\n## {name}: |D|_1 <= {l1:.0f}, |D|^2 <= {l2:.0f}")
    print("| cell | bits | coordinates | bytes | wrong coordinates an attempt | RD at 4096, all B | loss bits, all B | loss bits, tail | shown | embedded | values of B |")
    for t, nn in CELLS:
        nx, nw = noise if noise else (None, None)
        if name.startswith("as specified"):
            b = 4 if t <= 8 else 3 if t <= 32 else 2; pl = -(-256 // b) * t; f = fail_place(None, None, sig, t, b, False) * pl
        else: b, pl, f = pick(nx, nw, sig, t, noise is not None)
        tot = pl
        rw = renyi_worst(4096, tot, l1, sig, dup)
        lw = loss_bits(lambda a: renyi_worst(a, tot, l1, sig, dup)); lt = loss_bits(lambda a: renyi_tail(a, tot, l2, sig, dup))
        print(f"| {t} of {nn} | {b} | {tot} | {math.ceil(tot*11/8)} | {f:.2e} | 2^{lg(rw):.2f} | {lw[0]:.2f} (a {lw[1]}) | {lt[0]:.3f} (a {lt[1]}) | 2^{lg(N*tot):.1f} | 2^{lg(N*tot*768):.1f} | {tot*n*secrets/1e6:.1f} M |")
# secrets as sums of pieces, one from each of t dealers, bounded by the check of key generation at 6.65 times the honest norm
print("\n## dealers' pieces (Gaussian, drawn at 2.4 so that hints leave 1.5), 10 secrets, tail bound")
for t, nn in CELLS:
    b, pl, f = pick(*dgauss(1.5), 2.0, t, True); l2 = 960 * 2.4**2 * t * (42200 / (4.53 * math.sqrt(15360 * 128)))**2
    lt = loss_bits(lambda a: renyi_tail(a, pl, l2, 2.0, 2)); print(f"| {t} of {nn} | |D| <= {math.sqrt(l2):.0f} | {lt[0]:.2f} (a {lt[1]}) |")
print("\n## 128 of 128 at 2 bits, textbook form: lost attempts by flood, and the ratio term of Sum at order 1024")
for s in (2.0, 1.9, 1.85, 1.8):
    chi = 2 * math.exp(-math.pi**2 * s * s)
    print(f"| flood {s} | {fail_place(*dgauss(1.5), s, 128, 2, True) * 16384:.4f} | 2^{lg(1024 * chi * chi / 2 * N * 16384):.1f} |")
print(f"| flood 2.0 on a wire of 12 bits | {fail_place(*dgauss(1.5), 1.0, 128, 2, True) * 16384:.4f} | bytes {math.ceil(16384 * 12 / 8)} |")
def traffic(t, g, att, gate, seeds):
    """Bytes up and down and rounds after the message for a later signature: the lock, the checked form, and the checked form
    with two attempts at once. g: chance of the accept bit; att: attempts a signature; gate: the gate on the view is sent;
    seeds: 'apart' (three commitments of 64 bytes, seeds of 48) or 'chain' (one commitment, three chained seeds of 64)."""
    b = 4 if t <= 8 else 3 if t <= 32 else 2; lock = math.ceil(-(-256 // b) * t * 11 / 8); coin = 112 / 7; gt = 32 * (t - 1) * gate; dig = 64 / 7 if gate else 64      # the digest goes once per batch in the specified form
    up0 = (2752 + 48 + dig + 6 + lock + 4960 + coin + gt) * att; dn0 = (2688 + 5 + (112 + coin) * t) * att
    L = 21; body1, body2 = 2 * math.ceil(L * 47 / 8), 3 * math.ceil(L * 18 / 8); lists = 3 * 64 + 3 * 48 if seeds == "apart" else 4 * 64
    one = 2688 + dig + 6 + body1 + body2 + lists + coin
    up1 = (one + gt + g * 4960) * att; dn1 = (2688 + 5 + body1 + body2 + (lists + coin) * t) * att
    r = 1 / att; w = 1 - (1 - r) ** 2; zs = g / r          # sets of two attempts; z is sent for one accepted attempt at a time
    return (up0, dn0, 3 * att, up1, dn1, (4 + g) * att, (2 * one + gt) / w + 4960 * zs, 4 / w + zs, 2 * dn1 / att / w,
            (2 * (up0 / att - gt) + gt) / w, 2 * dn0 / att / w, 3 / w)
for title, g, ATT, gate in (("own key distribution, no gate", .5605, {3: 1.790, 17: 1.785, 67: 1.827, 128: 2.069}, 0), ("stock key, with the gate", .5048, {3: 1.9841, 17: 1.9867, 67: 2.028, 128: 2.2972}, 1)):
    for seeds in ("apart", "chain"):
        print(f"\n## kB up, kB down, rounds for a later signature; {title}; seeds {seeds}")
        for t, nn in CELLS:
            v = traffic(t, g, ATT[t], gate, seeds)
            print(f"| {t} of {nn} | lock {v[0]/1e3:.1f}, {v[1]/1e3:.1f}, {v[2]:.1f} | checked {v[3]/1e3:.1f}, {v[4]/1e3:.1f}, {v[5]:.1f} | two at once: lock {v[9]/1e3:.1f}, {v[10]/1e3:.1f}, {v[11]:.1f}; checked {v[6]/1e3:.1f}, {v[8]/1e3:.1f}, {v[7]:.1f} |")
print("\nerror on 43 opened values that costs 2^-5 nat at order 4,096: 2^%.1f" % ((-5 - 12 - 60 - lg(43) + 2) / 2 - 8 - 4 * lg(p)))
print("false pass: 2^%.1f a check, 2^%.1f over 2^60 attempts and two checks" % (-21 * 9.496, 61 - 21 * 9.496))
cb = all(abs(traffic(t, .5605, a, 0, "apart")[0] / 1e3 - v) < .1 for t, a, v in ((3, 1.790, 14.5), (17, 1.785, 17.6), (67, 1.827, 35.9), (128, 2.069, 62.8)))
print("control: the lock's row gives the 14.5, 17.6, 35.9 and 62.8 kB sent of graupel/costs.out within 0.1:", cb); ok &= cb
cb = abs(traffic(17, .5605, 1.785, 1, "apart")[0] / 1e3 / 17.6 - 1) > .01; print("plant: with the gate's bytes the control misses:", cb); ok &= cb
print("\n## verdict computed wholly under encryption: three digits removed, then one window")
start = max(i for i, c in enumerate(gw.CALLS) if c["op"] == "rescale" and c["lvl"] == "28") + 1
odd = gw.CALLS[start:next(i for i, c in enumerate(gw.CALLS) if c["op"] == "widen")]      # the engine's look-up of degree 767, from level 28 to 18
products, built = lambda d: 2 * math.sqrt(d) + lg(d), sum(len(gw.counts.pairs(c)) for c in odd if c["op"] == "mulsum")
turns = [(e, d, math.ceil(lg(d))) for e, d in ((4, 3 * (p - 1) + 1), (3, 2 * (p - 1) + 1), (2, p), (1, p - 1))]      # power of p, degree, levels
tens = [(e, d, math.ceil(lg(p))) for e, d, _ in turns]
widest = lambda l, cuts: max(sum(gw.BITS[a:b]) for a, b in zip(cuts, [*cuts[1:], l]))
def chain(step, stages):              # primes with the stages above level 6, at step bits a level for each further power; degree, first prime and primes of each stage
    bits, spans = gw.BITS[:6], []
    for e, d, depth in reversed(stages):
        width = depth * (gw.LEVEL + step * (e - 1)); m = max(depth, math.ceil(width / max(gw.BITS[:29])))
        spans.append((d, len(bits), m)); bits = bits + [width / m] * m
    assert [low for _, low, _ in spans] + [len(bits)] == [6] + [low + m for _, low, m in spans]      # the stages fill the new primes in turn
    return bits + gw.BITS[6:29], spans
def keys(bits, s):                    # level, special primes and digits of each dealt key, at s special primes on top
    more = len(bits) - 29
    return {k: (l + more, sp + s - 5, gw.digits(bits[:l + more], widest(l, cuts) + (s - 5) * gw.SPECIAL)) if l > 6 else (l, sp, cuts)
            for k, (_, l, sp, cuts) in gw.counts.SHAPES.items() if k in gw.model["dealt"]}
def table(bits, s, n):                # bytes
    more, row = len(bits) - 29, lambda l, sp, part=1: n / part * (sum(map(math.ceil, bits[:l])) + 30 * sp) / 8
    return (32 + 4 * row(6, 0, 4) + 20 * row(6, 2, 4) + sum(len(cuts) * row(l, sp) for l, sp, cuts in keys(bits, s).values())
            + 3 * row(29 + more, 0) + 5 * row(8 + more, 0) + row(6 + more, 0))
def after(bits, spans, s, n):         # seconds on one core
    secs, cuts = 0, keys(bits, s)["rk"][2]
    for d, low, m in spans:
        at = lambda l: low + round((l - 18) * m / 10)
        for c in odd:
            l, top = at(int(c["lvl"])), at(int(c["lvl"]) + int(c.get("drop", 0)))
            c = dict(c, lvl=l, drop=top - l, sp=gw.special(bits, cuts, s, top, top - l)) if "key" in c else dict(c, lvl=l)
            secs += gw.seconds([c], lambda k: (cuts, s)) * (products(d) / products(767) if "key" in c else d / 767) * n / gw.DEGREE
    return secs
added, base, grows = lambda bits: sum(bits) - sum(gw.BITS[:29]), table(gw.BITS[:29], 5, gw.DEGREE), True
lift = (sum(gw.BITS[9:18]) / 7 - gw.LEVEL) / 3      # the lift of the maps is seven products deep at the fourth power, on q_9 to q_17
print("degrees %s; products about %.0f; the largest ring with slots of degree 2 has degree %d"
      % (", ".join(str(d) for _, d, _ in turns), sum(products(d) for _, d, _ in turns), sum(math.gcd(a, p * p - 1) == 1 for a in range(p * p - 1))))
print("a level takes %.1f bits, and for each further power %.1f more as the lift of the maps spends them, or %.1f as generator-forms.py counts" % (gw.LEVEL, lift, gw.POWER))
for name, stages in (("one digit after another", turns), ("ten levels a digit, as generator-forms.py counts", tens)):
    print("%s, %d levels: bits a power | special primes | bits added | modulus | degree | table in GB, times the specified | seconds after c" % (name, sum(x[2] for x in stages)))
    for step in (lift, gw.POWER):
        for s in (5, 10, 15):
            bits, spans = chain(step, stages); modulus = sum(bits) + s * gw.SPECIAL; n = gw.DEGREE * modulus / gw.MODULUS; size = table(bits, s, n)
            print("| %.1f | %d | %.0f | %.0f | %.0f | %.1f, %.1f | %.0f |" % (step, s, added(bits), modulus, n, size / 1e9, size / base, after(bits, spans, s, n)))
            if s == 5: grows &= size / base > (n / gw.DEGREE) ** 2 > table(gw.BITS[:29], 5, n) / base
known = float(re.search(r"769\^2: \d+ levels, (\d+) bits", (gw.CODE / "calc/security/generator-forms.out").read_text())[1]) - gw.MODULUS - gw.POWER
same = lambda a, b, by: abs(a / b - 1) < by
for text, cb in (("the count of products gives %.0f for the %d of the engine's look-up; plant, the root of the degree" % (products(767), built), same(products(767), built, .1) and not same(math.sqrt(767), built, .1)),
                 ("one digit modulo p^2 adds the %.0f bits of generator-forms.out; plant, one power more" % known, same(added(chain(gw.POWER, turns[2:3])[0]), known, .01) and not same(added(chain(gw.POWER, [(3, p, 10)])[0]), known, .01)),
                 ("with no stage the table has its specified 268,738,592 bytes; plant, one stage", round(base) == 268738592 != round(table(chain(0, turns[3:])[0], 5, gw.DEGREE))),
                 ("at five special primes the table grows faster than degree times modulus; plant, rows at their old levels", grows),
                 ("at its own levels the look-up takes the %.2f s of the engine's list; plant, at level 6" % gw.seconds(odd, gw.SHAPE),
                  same(after(gw.BITS[:29], [(767, 18, 10)], 5, gw.DEGREE), gw.seconds(odd, gw.SHAPE), .01) and not same(after(gw.BITS[:29], [(767, 6, 10)], 5, gw.DEGREE), gw.seconds(odd, gw.SHAPE), .1))):
    print("control: %s:" % text, cb); ok &= cb
print("control:", gw.control())
# why the dither f is needed: distance from uniform of a uniform residue on the grid W/p under a flood of 2.0, by its first Fourier coefficient
print("\nwith no dither the shut sum keeps a Fourier coefficient of 2^%.1f at the grid's frequency; with it, 0" % lg(math.exp(-2 * math.pi**2 * (2.0 * p / W)**2)))
# controls: the known figures for the specified form, and plants that must miss
c1 = lg(renyi_worst(4096, 2**14, 729, 4.250945, 1)); c2 = lg(W * 384 * 729 * BL * SUMP)
c3 = fail_place(None, None, 4.250945, 128, 2, False) * 16384; c4 = lg(N * 2**14 * 768)
print("\ncontrols: RD 2^%.2f (known -5.43), shift 2^%.3f (known -43.632), lost at 128 %.4f (known <= 0.002), embedded 2^%.2f (known 83.6)" % (c1, c2, c3, c4))
ok &= abs(c1 + 5.43) < 0.02 and abs(c2 + 43.632) < 0.005 and c3 <= 0.002 and abs(c4 - 83.6) < 0.05
x, w = dgauss(1.5); g = fail_place(x, w, 2.0, 128, 2, False); h = fail_place(None, None, math.hypot(2.0, 1.5 * W / p), 128, 2, False)
print("control: exact convolution against one normal distribution: %.3e %.3e" % (g, h)); ok &= abs(g / h - 1) < 0.02
plant = lg(renyi_worst(4096, 2**14, 729, 2.0, 1)); print("plant (flood 2.0 in the specified form) gives 2^%.2f, must miss -5.43:" % plant, abs(plant + 5.43) > 0.02); ok &= abs(plant + 5.43) > 0.02
# the tail bound against a sample: it must lie above every sampled value, and a bound without the variance of B must not
rng = np.random.default_rng(1); D = rng.choice(x, 960, p=w); s = []
for _ in range(40): B = rng.integers(-384, 385, (1486, 960)); s.append(float(((B @ D) ** 2).sum()))
v = (p*p-1)/12 * float((D**2).sum()); xx = 384*math.log(2); bd = v*1486*(1+2*math.sqrt(xx/1486)+2*xx/1486)
print("control: sampled |BD|^2 / mean in [%.3f, %.3f], bound / mean %.3f; plant (bound 0.9 mean) exceeded: %s" % (min(s)/(v*1486), max(s)/(v*1486), bd/(v*1486), max(s) > .9*v*1486))
ok &= max(s) < bd and max(s) > .9*v*1486
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
