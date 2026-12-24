#!/usr/bin/env python3
# A toy of the tags of key generation in Nunatak on oblivious transfer, with and without the test on the pad, and the terms of Lemma 3.
# The 27 trees and the product of step 7 are taken as ideal, and a share has 18 values.
# Run: python3 pad_check.py   (standard library, about ten seconds)
import hashlib, itertools, math, random

q, rnd = 8380417, random.Random(1)
r = next(g for g in range(2, q) if all(pow(g, (q - 1) // p, q) != 1 for p in (2, 3, 11, 31)))   # X^9 - r is irreducible
add = lambda x, y: [(a + b) % q for a, b in zip(x, y)]
scale = lambda k, x: [k * a % q for a in x]
sub = lambda x, y: add(x, scale(q - 1, y))
def mul(x, y):
    c = [0] * 18
    for i, a in enumerate(x):
        for j, b in enumerate(y): c[i + j] += a * b
    return [(c[i] + r * c[i + 9]) % q for i in range(9)]
draw = lambda n=9: [rnd.randrange(q) for _ in range(n)]
unit = lambda a, k=1: [k % q if i == a else 0 for i in range(9)]
TREES = [(a, b) for a in range(9) for b in range(3)]
size = lambda p: 127 if p[1] == 2 else 256
key = lambda d: [sum(d[a, b] << 8 * b for b in range(3)) for a in range(9)]
H = lambda x: hashlib.sha3_256(repr(x).encode()).digest()

def tag(d, x, err=None):
    """one value x, with err[p] added in tree p; gives the owner's tag M and the partner's key K"""
    K = draw()
    return [(K[a] + sum((d[a, b] << 8 * b) * (x + (err or {}).get((a, b), 0)) for b in range(3))) % q for a in range(9)], K
def mix(w, T):
    out = [0] * 9
    for k, t in zip(w, T): out = add(out, scale(k, t))
    return out
def pack(T):
    out = [0] * 9
    for a, t in enumerate(T): out = add(out, mul(unit(a), t))
    return out
def offset(err, guess, k=1):
    """what errors err, weighted by k, add to a tag if the digits are as guessed"""
    out = [0] * 9
    for (a, b), e in err.items(): out[a] = (out[a] + k * e * (guess[a, b] << 8 * b)) % q
    return out
def tested(d, xs, tags, combos, masked, err=None, guess=None):
    """combinations of xs on fresh weights, each under a tagged mask if masked; an owner with errors on xs[0] takes off what its guess gives"""
    for _ in range(combos):
        w = draw(len(xs)); m = rnd.randrange(q) if masked else 0; Mm, Km = tag(d, m) if masked else ([0] * 9, [0] * 9)
        shown = add(Mm, mix(w, [t[0] for t in tags]))
        if err: shown = sub(shown, offset(err, guess, w[0]))
        if shown != add(add(Km, mix(w, [t[1] for t in tags])), scale((m + sum(a * b for a, b in zip(w, xs))) % q, key(d))): return False
    return True

def keygen(d, err, check_pad, guess=None):
    """steps 4 to 6 for one pair, with errors on the pad's first value; gives what the two parties store, or None if a test fails"""
    s, pad = draw(18), draw()
    ts, tp = [tag(d, x) for x in s], [tag(d, x, err if k == 0 else None) for k, x in enumerate(pad)]
    if check_pad and not tested(d, pad, tp, 7, True, err, guess): return None
    if not (tested(d, s, ts, 7, True) and tested(d, s, ts, 9, False)): return None
    blocks = [ts[:9], ts[9:], tp]
    return [s[:9], s[9:], pad], [pack([t[0] for t in b]) for b in blocks], [pack([t[1] for t in b]) for b in blocks]
def step7(d, stored, lie):
    """the owner's tag and the tag that its partner expects, for a first block of the share that is off by lie"""
    x, M, K = stored; nu, Knu, chi = draw(), draw(), [draw(), draw()]
    v = add(add(mul(chi[0], add(x[0], lie)), mul(chi[1], x[1])), add(x[2], nu))
    own = add(add(mul(chi[0], M[0]), mul(chi[1], M[1])), add(M[2], add(Knu, mul(key(d), nu))))
    want = add(add(mul(chi[0], K[0]), mul(chi[1], K[1])), add(K[2], add(Knu, mul(key(d), v))))
    return own, want, chi[0]
digits = lambda: {p: rnd.randrange(size(p)) for p in TREES}

print('1. No test on the pad: 14 corrupt parties, errors in two trees each (one for the last)')
d, known, calls = digits(), {}, 0
for i in range(0, 27, 2):
    err = {p: rnd.randrange(1, q) for p in TREES[i:i + 2]}; stored = keygen(d, err, False); assert stored
    own, want, _ = step7(d, stored, [0] * 9); target = H(want)
    for g in itertools.product(*[range(size(p)) for p in err]):
        calls += 1; guess = dict(zip(err, g))
        if H(sub(own, offset(err, guess))) == target: known.update(guess); break
lie = draw(); own, want, chi = step7(d, stored, lie)
print('   all pass key generation; digits found: %d of 27 right, in 2^%.1f hash calls' % (sum(known.get(p) == d[p] for p in TREES), math.log2(calls)))
print('   a false share passes step 7:', add(sub(own, offset(err, known)), mul(key(known), mul(chi, lie))) == want)
print('   control, a false share with no digit known passes:', own == want)
keys = (256**2 * 127)**9
print('   one corrupt party, best split of the trees into two searches: 2^%.1f calls at most, against 2^%.1f keys'
      % (min(math.log2(x + keys / x) for x in (256**i * 127**j for i in range(19) for j in range(10))), math.log2(keys)))

print('2. With the test on the pad')
print('   honest parties pass: %d of 50' % sum(bool(keygen(digits(), None, True)) for _ in range(50)))
for trees, runs in ((1, 4000), (2, 4000)):
    passed = right = 0
    for _ in range(runs):
        d = digits(); err = {p: rnd.randrange(1, q) for p in TREES[:trees]}; guess = {p: rnd.randrange(256) for p in err}
        ok = bool(keygen(d, err, True, guess)); passed += ok; right += ok and all(guess[p] == d[p] for p in err)
    print('   errors in %d tree(s) and a guess of the digits: %d of %d pass, %d on a right guess, %.2f expected' % (trees, passed, runs, right, runs / 256**trees))

print('3. The terms of Lemma 3 and Theorem 4')
shares = 511**2 * 253 / (256**2 * 127); q7 = float(q)**-7
one, two, lone = 9 * (1 + (q + 1) / 127) * q7, 36 * 8**2 * q7, 1 / (256**2 * 127)**9
print('   sum of the largest shares in a coordinate: %.2f; one coordinate 2^%.2f, two coordinates 2^%.2f, one key left 2^%.2f; sum 2^%.2f'
      % (shares, math.log2(one), math.log2(two), math.log2(lone), math.log2(one + two + lone)))
worst = max(math.log2((one + two + lone) / 2 + 72**2 * q7 / 4 + (72 * q7 + lone) / N) for N in range(2, 129))
print('   all pairs and relations: at most N^2 2^%.2f' % worst)
print('   bytes for an ordered pair: %d' % -(-(7 * 27 * 23 + 7 * 23 + 7 * 9 * 23) // 8))
