# Identities and noise bounds of the chain scheme and the ratchet, and attacks on them without and with the rule that
# stops each.
# Where the rule is the relation Form, the second count says how often Form accepts the attacker's key.
from math import log2
from label_model import *

random.seed(2)
RUNS, attacks = 5, {}


def score(name, without, with_rule):
    r = attacks.setdefault(name, [0, 0])
    r[0] += bool(without)
    r[1] += bool(with_rule)


include = lambda sets, k, places: [x + [tau(k, j)] * (j in places) for j, x in enumerate(sets)]
sign = lambda col: arr([1 if z > 0 else -1 for z in col])

released = tried = flips = held = tight = trees = trees_ok = 0
worst = worst_sim = 0
for run in range(RUNS):
    k, k2 = H(run, 'position', 1), H(run, 'position', 2)
    s = secret(k, 0)
    s_list = [int(x) for x in s]
    sets = [[t for t in random.sample(range(1 << ell), 6) if t not in (tau(k, i), tau(k2, i))] for i in range(g)]
    clean = Dig(0, sets)
    rk = [Rel(k, 0, i, clean[i]) for i in range(g)]
    yhat = zero(m)
    for i in range(g):
        # Lemma 5 without the W layer: empty subtrees have the value V.
        for S in (sets[i], sets[i] + [tau(k, i)]):
            V = clean[i]['V']
            Rt, D = tree(A(0, i), S, V)
            trees += 1
            trees_ok += norm(eta(*rk[i][:2], D, m + w) - s.dot(Rt if tau(k, i) in S else Rt - V)) <= ell * B * delta0
        # The recursion of hybrid H2.
        full = (
            yhat.dot(clean[i]['Z'])
            + eta(*rk[i][:2], clean[i]['D']).dot(clean[i]['W'])
            + s.dot(clean[i]['V'] - G0)
            + noise(H(run, i), m + w, B)
        ) % q
        worst_sim = max(worst_sim, norm(full - s.dot(clean[i]['PL'] - G0)) / ((2 * gamma**i - 1) * beta))
        yhat = full[:m]
        # Release, with the noise of y chosen against one coordinate of the label.
        spent = Dig(0, include(sets, k, [i]))
        Zs = spent[i]['Z']
        for last in range(i, g):
            if last > i:
                Zs = Zs[:, :m].dot(spent[last]['Z'])
            e = phi(i) * max(sum(abs(int(x)) for x in Zs[:, j]) for j in range(m, m + w)) + beta * gamma ** (last - i)
            for j in range(4):
                a = push(Rel(k, 0, i, spent[i], f=phi(i) * (-1) ** j * sign(Zs[:, m + j])), i, last, spent)
                tried += 1
                released += listed(Lab(s, spent[last]), Der(a, spent[last]))
                worst = max(worst, norm(a - s.dot(spent[last]['PL'])) / E)
                # with almost no margin, one rounding often misses the label, and the list still holds it
                if i:
                    step = 1 << (2 * e).bit_length()
                    label = Lab(s, spent[last], step)
                    tight += 1
                    held += listed(label, Der(a, spent[last], step, e))
                    flips += label != [rnd(x, step) for x in a[m:] + spent[last]['r']]
    spent = Dig(0, include(sets, k, [1]))
    Form = lambda u, i, node: norm(u[2] - s.dot(node['P'] - G)) <= phi(i) and all(
        norm(c - s.dot(a - (u[0] >> j & 1) * Gt)) <= B for j, (c, a) in enumerate(zip(u[1], A(0, i)))
    )
    missed = lambda u, last: not listed(Lab(s, spent[last]), Der(push(u, 1, last, spent), spent[last]))
    score(
        'release after inclusion, by a second note with the same key: s found',
        from_gadget(push(rk[1], 1, 2, spent)[:m] - Rel(k, 0, 3, spent[3])[2]) == s_list,
        close(push(rk[1], 1, 2, spent)[:m] - Rel(k2, 0, 3, spent[3])[2] - s.dot(G)),
    )
    junk = (rk[1][0], [uniform(H(run, j), 1, mt)[0] for j in range(ell)], uniform(H(run), 1, m)[0])
    score(
        'nullifier of a dropped version included with a junk key: s found',
        missed(junk, 1) and from_gadget(push(rk[1], 1, 1, spent)[:m] - Rel(k, 0, 2, spent[2])[2]) == s_list,
        Form(junk, 1, spent[1]),
    )
    Z2 = clean[1]['Z'].copy()  # other digits of the same matrix
    for c in range(m):
        j = random.randrange(d) * digits + random.randrange(digits - 1)
        sg = 1 if Z2[j, c] < 0 else -1
        Z2[j, c] += sg << log_base
        Z2[j + 1, c] -= sg
    P2 = clean[1]['P'].dot(Z2)[:, :m] % q
    f0 = noise(1, m, phi(2))
    dZ = (clean[1]['Z'] - Z2)[:, :m]
    score(
        'noise f not bound to P: s found',
        solve(clean[2]['P'] - P2, Rel(k, 0, 2, clean[2], f=f0)[2] - Rel(k, 0, 2, clean[2], f=f0, P=P2)[2]) == s_list,
        solve(clean[2]['P'] - P2, rk[2][2] - Rel(k, 0, 2, clean[2], P=P2)[2]) == s_list,
    )
    canonical = clean[1]['P'].dot(ginv(G.dot(Z2), log_base))[:, :m] % q
    score(
        'digits not canonical: keys link',
        close(rk[2][2] - Rel(k, 0, 2, clean[2], P=P2)[2] - rk[1][2].dot(dZ)),
        close(rk[2][2] - Rel(k, 0, 2, clean[2], P=canonical)[2] - rk[1][2].dot(dZ)),
    )
    dA = A(0, 1)[0] - A(1, 1)[0]
    score(
        'secret and noise not bound to pp: s found',
        solve(dA, Rel(k, 0, 1, clean[1], noise_seed='e')[1][0] - Rel(k, 1, 1, clean[1], noise_seed='e', s=s)[1][0])
        == s_list,
        solve(dA, rk[1][1][0] - Rel(k, 1, 1, clean[1])[1][0]) == s_list,
    )
    score(
        'false digest P = 2G: s found',
        from_gadget(Rel(k, 0, 2, clean[2], P=2 * G)[2]) == s_list,
        from_gadget(rk[2][2]) == s_list,
    )
    A1 = A(0, 0)[0] - (rk[0][0] & 1) * Gt
    r = uniform(run, 1, w)[0]
    probe = lambda node: Lab(s, node) == [rnd(x) for x in rk[0][1][0][:w] + node['r']]
    score(
        'false digest Lambda from A: a dropped key predicts the probe',
        probe(dict(PL=np.concatenate([zero(d, m), A1[:, :w]], 1), r=r)),
        probe(clean[0]),
    )
    other = Rel(k, 0, 1, Dig(0, sets, aux=1)[1])
    score('y from another fork: label missed', missed(other, 3), Form(other, 1, spent[1]))
    other = Rel(k, 0, 1, clean[1], s=secret(k, 9))
    score('s not derived from k: label missed', missed(other, 3), Form(other, 1, spent[1]))
    X = Dig(0, sets, broken='V is G')
    score(
        'V equal to the gadget: keys link',
        close(push(Rel(k, 0, 1, X[1]), 1, 1, X)[:m] - Rel(k, 0, 2, X[2])[2]),
        close(push(rk[1], 1, 1, clean)[:m] - rk[2][2]),
    )
    score('an old P used again: keys link', close(Rel(k, 0, 3, clean[2])[2] - rk[2][2]), close(rk[3][2] - rk[2][2]))
    fork = [x[:-1] if j == 1 else x for j, x in enumerate(sets)]

    def two_forks(broken):
        X, Y = Dig(0, sets, broken=broken), Dig(0, fork, broken=broken)
        u = Rel(k, 0, 1, X[1])
        return close(Rel(k, 0, 2, X[2])[2] - Rel(k, 0, 2, Y[2])[2] - push(u, 1, 1, X)[:m] + push(u, 1, 1, Y)[:m])

    score('one V for two forks: keys link', two_forks('V by place'), two_forks(None))
    last = Dig(0, include(sets, k, [g - 1]))
    aligned = sign(last[g - 1]['Z'][:, m])
    over = (
        lambda bound: norm(
            push(Rel(k, 0, g - 1, last[g - 1], f=bound * aligned), g - 1, g - 1, last) - s.dot(last[g - 1]['PL'])
        )
        > E
    )
    score('flooding wider by gamma: noise exceeds E', over(phi(g)), over(phi(g - 1)))
    doubled = lambda r: all(len(x) == 2 for x in Der(zero(m + w), {'r': r}))
    score('no shift r: s = 0 doubles every coordinate of the list', doubled(zero(w)), doubled(last[2]['r']))
    # The ratchet, on the right-hand columns of L.
    step = 1 << (beta * w << 20).bit_length()

    def forward(nodes, sigma, first, end):
        for x in range(first, end):
            sigma = H(
                nodes[x]['omega'], [rnd(z, step) for z in secret(sigma, 0).dot(nodes[x]['L'][:, m:]) + nodes[x]['r']]
            )
        return sigma

    sigma = forward(clean, k, 0, 1)
    u = Rel(k, 0, 1, clean[1], s=secret(sigma, 0), noise_seed=sigma)
    derived = lambda nodes: forward(
        nodes,
        H(nodes[1]['omega'], [rnd(z, step) for z in eta(*u[:2], nodes[1]['D']).dot(nodes[1]['W'])[m:] + nodes[1]['r']]),
        2,
        g,
    )
    s2 = secret(k, 7)
    M = A(0, 1)[0] - (rk[1][0] & 1) * Gt
    diff = [int(x) % q for x in s - s2]
    score(
        'ratchet, noise not from the state: difference of secrets found',
        solve(M, rk[1][1][0] - Rel(k, 0, 1, clean[1], s=s2)[1][0]) == diff,
        solve(M, rk[1][1][0] - Rel(k, 0, 1, clean[1], s=s2, noise_seed='other')[1][0]) == diff,
    )
    score(
        'ratchet, start not fixed: label missed',
        derived(spent) != forward(spent, k, 1, g),
        derived(spent) != forward(spent, k, 0, g),
    )
    score(
        '*chain: the label is listed from an included key, and from a dropped key',
        not missed(rk[1], 1),
        listed(Lab(s, clean[1]), Der(push(rk[1], 1, 1, clean), clean[1])),
    )
    score(
        '*ratchet: the last state follows from an included key, and from a dropped key',
        derived(spent) == forward(spent, k, 0, g),
        derived(clean) == forward(clean, k, 0, g),
    )

print('Lemma 5 without the W layer: %d of %d' % (trees_ok, trees))
print(
    'release under the worst noise: %d of %d; largest noise 2^%.1f E; in hybrid H2, 2^%.1f N_i'
    % (released, tried, log2(worst), log2(worst_sim))
)
print(
    'with almost no margin, of %d: one rounding misses the label %d times, the list holds it %d times'
    % (tight, flips, held)
)
for name, (a, b) in attacks.items():
    if name[0] == '*':
        print('%s: %d and %d of %d' % (name[1:], a, b, RUNS))
print('attacks that succeed in %d runs, without the rule and with it' % RUNS)
for name, (a, b) in attacks.items():
    if name[0] != '*':
        print('  %s: %d, %d' % (name, a, b))
