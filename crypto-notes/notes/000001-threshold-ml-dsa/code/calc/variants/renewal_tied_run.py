"""A tied renewal at full size (proofs/glaze-renewal.md): both parts of the key modulo q, exactly T dealers, screens, images and a projection.

Run: python3 renewal_tied_run.py   (from code/calc/variants; needs numpy, scipy, numba and a stock ML-DSA verifier; about two minutes)
It takes committees, rests and signing from renewal_run.py, with q for p'. A dealer shares the key of generation 0 at 17 of 25 on fours. It moves to 13 of 19 on triples and on to 17 of 25 on fives.
Ideal: what is ideal there, and the commitments and tags of a pass. There is no probe, and P reads the coins alone. Points go as values with no cover, and section 10 of proofs/glaze-renewal.md counts their bytes.
All places read one list, with the true values at honest places, so the tests are those of (T3) on degree, image and size. There is no Kept or trigger.
"""
import os

source = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "renewal_run.py")).read().replace("2 ** 20 - 3", "_mldsa.Q")
exec(source[:source.index("# The field of P^11")] + source[source.index("KEM, SIGNERS = {}, {}"):source.index("print(\"The field:")])
SCREEN, BAR, WHOLE = 2500, 23500, {}
image_of = lambda f: (_mldsa.mat_vec(ahat, f[:1792] % Q, ZETAS) + f[1792:]) % Q
centred = lambda v: (v + Q // 2) % Q - Q // 2


def spread(value, n, t, near):
    """The values at all n points of the polynomial of degree t - 1 through the value at zero and the derived points."""
    at = [0] + [j + 1 for j in near]
    values = np.array([value % Q] + list(near.values()))
    return np.array([lagrange(at, j + 1) @ values % Q for j in range(n)])


def project(coins):
    bits = stream("project", coins).integers(0, 2, (2, 256, 3840))
    return bits[0] - bits[1]


def tied(new, old, kid, dealers, lie=0, bend=None, aim=None, cheats=(), force=False, tests=("image", "degree", "size")):
    """One pass. It gives the new name or None, the size, and the tests that refused. The first dealer adds lie to its share, or bend to one point.
    With aim, place 0 takes the projection of lie off its screen, under the matrix from the coins that aim gives.
    The places in cheats list values that fit T' others or, with force, the first T' - 1 others and the wanted values at zero."""
    n, t, weights, share = new.n, new.t, lagrange([i + 1 for i in dealers], 0), 0
    for a, i in enumerate(dealers):
        links = [encaps(ek) for ek in new.ek]
        near = {j: below(3840, "point", new.did, kid, i, j, *links[j]) for j in range(n) if (j - i) % n < t - 1}
        g = spread(WHOLE[kid][i] + (lie * pow(int(weights[0]), -1, Q) % Q if a == 0 else 0), n, t, near)
        if a == 0 and bend:
            g[bend[0]] = (g[bend[0]] + bend[1] * pow(int(weights[0]), -1, Q)) % Q
        share = (share + weights[a] * g) % Q
    coins, veil = [rng.bytes(64) for _ in range(n)], 0
    for j in range(n):
        chi = np.rint(rng.standard_normal(256) * SCREEN).astype(np.int64) + (-project(aim(coins)) @ lie if j == 0 and aim else 0)
        veil = (veil + spread(chi, n, t, {l: below(256, "veil", new.salt, j, l, H("later", coins[j]), new.pair(j, l)) for l in range(n) if 0 < (l - j) % n < t})) % Q
    matrix = project(coins)
    listed = np.array([np.r_[image_of(f), (matrix @ f + x) % Q] for f, x in zip(share, veil)])
    good = [j for j in range(n) if j not in cheats]
    if cheats:
        wanted = np.r_[image, np.zeros(256, np.int64)] if force else lagrange([j + 1 for j in good[:t]], 0) @ listed[good[:t]]
        listed[list(cheats)] = spread(wanted, n, t, {j: listed[j] for j in good[:t - 1]})[list(cheats)]
    zero = lagrange(range(1, t + 1), 0) @ listed[:t] % Q
    size = sqrt((centred(zero[2048:]).astype(float) ** 2).mean())
    verdict = dict(image=(zero[:2048] == image).all(), size=size <= BAR, degree=all((lagrange(range(1, t + 1), j + 1) @ listed[:t] % Q == listed[j]).all() for j in range(t, n)))
    if not all(verdict[x] for x in tests):
        return None, size, [x for x in tests if not verdict[x]]
    made = H("id", new.did, new.sid, listed.tobytes(), new.salt)
    WHOLE[made], new.shares[made] = share, share[:, :1792]
    return made, size, []


def stored_false(new, made):
    """A pass ended, and the shares of the last T' places do not interpolate to the key."""
    last = range(new.n - new.t, new.n)
    return made is not None and (lagrange([j + 1 for j in last], 0) @ WHOLE[made][last] % Q != secret % Q).any()


def stops(test, new, *a, **how):
    """This test is the only one that refuses the pass, and without it a false sharing is stored."""
    return tied(new, *a, **how)[2] == [test] and stored_false(new, tied(new, *a, tests=[x for x in ("image", "degree", "size") if x != test], **how)[0])


old, seed = Committee(17, 25, 4), rng.bytes(32)
ahat = _mldsa.expand_a(ps, seed)
secret, image, kid = old.first(seed, ahat)
WHOLE[kid] = spread(secret, 25, 17, {j: rng.integers(0, Q, 3840) for j in range(16)})
old.shares[kid] = WHOLE[kid][:, :1792]
t1, t0 = _mldsa.power2round(image)
pk = _mldsa.pk_encode(seed, t1)
x = rng.integers(-2, 3, 1792)
kernel, one = np.r_[x, -image_of(np.r_[x, np.zeros(2048, np.int64)])] % Q, np.eye(1, 3840, 5, np.int64)[0]
check("the key has the norm %.0f, and the planted vector has the image zero" % np.linalg.norm(secret), not image_of(kernel).any())
for e, size in enumerate(((13, 19, 3), (17, 25, 5)), start=1):
    new = Committee(*size, old)
    sets, few = draw(new), sorted(rng.choice(old.n, old.t, replace=False).tolist())
    print("Generation %d: %d of %d on groups of %d, from %d dealers" % (e, *size, len(few)))
    made, seen, _ = tied(new, old, kid, few)
    check("the pass ends at a root mean square of %.0f under the bar %d, and each set interpolates to both parts" % (seen, BAR),
          made and all((lagrange([i + 1 for i in s], 0) @ WHOLE[made][list(s)] % Q == secret % Q).all() for s in sets))
    cheats, j = tuple(range(new.n - new.t)), new.n - 1
    fitted = tied(new, old, kid, few, cheats=cheats)[0]
    check("a pass with no lie also ends beside %d places that fit their values to the other %d" % (len(cheats), new.t), fitted and not stored_false(new, fitted))
    for what, how, alone, beside in (("a short shift of one share", dict(lie=one), "image", "image"), ("a vector of the kernel in one share", dict(lie=kernel), "size", "size"),
                                     ("this vector in one point", dict(bend=(j, kernel)), "degree", "size"),
                                     ("this vector under a screen aimed with all coins but the last", dict(lie=kernel, aim=lambda coins: coins[:-1] + [rng.bytes(64)]), "size", "size")):
        check("control, %s fails only on the test of %s, beside these places only on that of %s, and is stored without the test" % (what, alone, beside),
              stops(alone, new, old, kid, few, **how) and stops(beside, new, old, kid, few, cheats=cheats, **how))
    check("control, aimed with all coins this vector passes all tests and is stored", stored_false(new, tied(new, old, kid, few, lie=kernel, aim=lambda coins: coins)[0]))
    check("control, beside %d places that force the wanted values at zero it fails only on the test of degree, and is stored without it" % len(cheats),
          stops("degree", new, old, kid, few, lie=kernel, cheats=cheats, force=True))
    check("control, beside one such place more it passes all tests and is stored", stored_false(new, tied(new, old, kid, few, lie=kernel, cheats=cheats + (len(cheats),), force=True)[0]))
    held = lambda k: (k, new.shares[k])
    true = {"a second pass, from all old places, gives the same signature": held(tied(new, old, kid, list(range(old.n)))[0])}
    false = {"the vector of the kernel with no test of size": held(tied(new, old, kid, few, lie=kernel, tests=("image", "degree"))[0]),
             "the short shift with no test of the image": held(tied(new, old, kid, few, lie=one, tests=("degree", "size"))[0])}
    old.seeds.clear(), old.shares.clear(), old.root.cache_clear(), WHOLE.pop(kid)
    signing(new, sets, made, true, false, 5)
    old, kid = new, made
print("all checks and controls hold" if ok else "FAILED")
