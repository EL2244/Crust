#!/usr/bin/env python3
"""The bounds of Theorem M (logged-ledger-theorems.md) and Lemma S9.2 at total work T, and the work at which they reach 1/2 and 2^-20.

Every charge of Theorem M has the form A + B T. prep() computes the pairs (A, B) for one choice of the theorem's
free parameters, err() evaluates the bound at T, and best() searches over the free parameters.
JOBS sets the number of processes."""

import os
from math import log2 as lg, lgamma, log
import numpy as np

# lg of a binomial coefficient
lC = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def wf(B):
    """Work factor of a collision on B bytes: the generic cost, at most 2^255.5, over sqrt 2."""
    return min(2.0 ** (4 * B), 2.0**255.5) / 2**0.5


W = wf(64)  # work factor on 64 bytes; job() lowers it when a smaller cost is assumed
# Round errors in bits: the group proof (its last round is computed from the agreement), the approval proof
E6 = (119.5, 125, 119.7, 120.7, 115.6, 116)
EA = (133.2, 125.4, 125.8)


def leaf(nm, kbar, t, A, e, b, sig, l=65536, head=1, xs=None):
    """A leaf proof (group or approval): margin kbar of (K), or 0 under (S); t columns opened of l; agreement A;
    round errors e; grinding bits b; digests of sig bytes. opt lists the choices (v, w-hat), one for each x in xs."""
    last = ((A - 1) / l) ** t
    opt = (
        [(kbar + 2 * x, 1 + (kbar + 2 * x) / (x + 1)) for x in xs or (28, 80, 150, 300, 600, 1200)]
        if kbar
        else [(0, 1)]
    )
    return dict(
        nm=nm,
        r=len(b),
        l=l,
        t=t,
        e=list(e) + ([-lg(last)] if kbar else []),
        b=list(b),
        opt=opt,
        W=[wf(sig)] * len(b),
        head=head,
    )


def node(nm, cb, G, t, b, mu, k=1640, M=245, l=65536):
    """A merge proof with cb slots, grid side j = G, t columns opened and rows of length mu k (Theorem S2.3 of logged-ledger-theorems-soundness.md, and S10).
    The one-slot proof has six rounds and is charged for eight. M is at least the number of gates."""
    m2 = 4 * G + 3
    r, f = {1: (194, 63), 2: (696, 31)}[mu]
    kk = mu * k
    e1 = f * (r + 1) - lC(l, kk + 2 * r + 1) + lC(kk + 2 * r - 1, kk + r)
    e = [
        e1,
        128 - lg(3),
        128 - lg(5 * 63),
        128 - lg(5 * (m2 - 1)),
        128 - lg(2 * M - 2),
        128 - lg(4 * max(cb - 1, 1)),
        128 - lg(k + 16 * r - 1),
        t * lg(l / (kk + 3 * r - 1)) - lg(1 + 2**-10),
    ]
    return dict(nm=nm, cb=cb, r=8, l=l, t=t, k2=13 * G, e=e, b=list(b), rb=r)


def read(k1, k2, al, x, s, q):
    """(n_c, zeta_c) for reading a k1 x k2 block at alpha_c = al: l_j is about x_j k_j, and stage j takes the share s_j of al."""
    n = z = 0
    for kj, xj, sj in zip((k1, k2, k1 * k2), x, s):
        l = max(int(xj * (kj - 1)), kj)
        p = l / (l - kj + 1)
        nu = np.maximum(6, np.ceil(0.84 * p / (sj * al)) + 3)
        z = z + p * nu * nu / 2 / q
        n = n + l * nu
    return n, z


SH = [
    ((4, 2, 1.5), (0.05, 0.1, 0.85)),
    ((4, 2, 2), (0.06, 0.12, 0.82)),
    ((8, 4, 2), (0.08, 0.12, 0.8)),
    ((8, 4, 2), (0.12, 0.16, 0.72)),
    ((16, 8, 2), (0.16, 0.2, 0.64)),
    ((16, 8, 3), (0.22, 0.24, 0.54)),
    ((32, 16, 4), (0.28, 0.29, 0.43)),
    ((64, 32, 8), (0.31, 0.32, 0.37)),
    ((128, 64, 32), (0.33, 0.33, 0.34)),
]  # the (x, s) tried
J = 32  # a slot's weight is rounded up to a multiple of 1/J of the cap


def prep(P, aL, io):
    """The charges at alpha_0 = aL / 8 and the choice io of (v, w-hat)."""
    q, Ws = 2.0 ** P['q'], wf(P['om'])
    own, chosen, out = {}, [], []
    for L in P['L']:
        v, wh = L['opt'][min(io, len(L['opt']) - 1)]
        chosen.append((L, v, wh))
        for i in range(L['r']):
            c = 2.0 ** -L['b'][i] * (8 if L['head'] else 1)
            own[L['nm'], i + 1] = (
                c * 2 ** -L['e'][i],
                c * (1 / L['W'][i] + 2 / W + (i == 0) * wh * (L['l'] + 1) / W + (i == L['r'] - 1) * (v + 2) / Ws),
            )
    own['block proof', 0] = (2.0 ** -P['eps'], 0)
    child = max([(n['r'] + n['t'] + 3) / W for n in P['nodes']] + [0])
    F, a, de = 4, aL / 8, 1 / 32  # a group weighs 8, and each merge adds 1/32
    for n in P['nodes']:
        e2, Pm, k1 = 2 ** -n['e'][1], a * P['S0'], n.get('k1', 64)
        fine = np.concatenate(
            (aL * max(Pm / J / aL, 1) ** (np.arange(25) / 24), np.maximum(aL, Pm * np.arange(2, J + 1) / J))
        )
        prev = np.concatenate(([fine[0]], fine[:-1]))
        al, ww = np.maximum(a / (1 + fine), de * prev / (1 + prev)), 1 + a + (1 + de) * fine
        # round 2, a slot over a merge proof, by the weight below it
        N = [
            (ww * e2 + (1 + fine) * z, ww / W + nn * (F + fine) * child)
            for nn, z in (read(k1, n['k2'], al, x, s, q) for x, s in SH)
        ]
        HL = []
        for grp in P['lists']:  # round 2, a slot over a content: the leaf types that share it
            X = 1 / Ws
            for L, v, wh in [chosen[i] for i in grp]:
                X += (
                    (L['r'] + 1) / min(L['W'])
                    + L['head'] / min(min(chosen[i][0]['W']) for i in grp)
                    + wh * (L['t'] + 2) / W
                    + v / Ws
                )
            HL.append(
                np.array(
                    [
                        ((1 + aL) * e2 + z, (1 + aL) / W + X * nn)
                        for nn, z in (read(k1, n['k2'], aL, x, s, q) for x, s in SH)
                    ],
                    dtype=float,
                )
            )
        out.append((n, N, HL, n['cb'] + Pm))
    return own, out, J, sum(1 / w for L in P['L'] for w in L['W'])


def err(T, P, pr, parts=None):
    """The bound at work T0. Terms over a work factor take T = ct T0, the time of a rerun."""
    own, out, J, sW = pr
    T0, T = T, T * P['ct']
    ch = {k: A + B * T for k, (A, B) in own.items()}
    for n, N, HL, sw in out:
        H = np.min([A + B * T for A, B in N], 0)
        hl = max((C[:, 0] + C[:, 1] * T).min() for C in HL)
        H = np.maximum(np.maximum.accumulate(np.concatenate(([H[:25].max()] * 2, H[25:]))), hl)
        cur, I = H.copy(), np.arange(J + 1)
        ix = I[:, None] - I[None, :]
        for _ in range(n['cb'] - 1):  # the worst header: spread the cap on weight over the slots
            cur = np.where(ix >= 0, cur[None, :] + H[np.clip(ix + 1, 0, J)], 0).max(1)
        for i in range(8):
            ch[n['nm'], i + 1] = 2.0 ** -n['b'][i] * (
                cur[-1] if i == 1 else sw * (2 ** -n['e'][i] + T / W + (i == 0) * n['l'] * T / W)
            )
    if parts is not None:
        parts['ch'] = sorted(((float('%.3g' % (T * b)), a) for a, b in ch.items()), reverse=True)[:5]
    privacy = T / 2.0**127 + 7 * T / wf(P['om']) + 55 * T0 * T0 / 2.0**256 + 2.0**-46
    return (
        P['xb'] * privacy
        + (P['ct'] > 1) * 2.0**-69
        + 4.25 * T0 * T0 / 2.0**256
        + T * 2.0 ** -P['goal'] / 2.0**127
        + 2.0**47 * T * (sW + 2.0**25 / W)
        + 2 * T / wf(P['om'])
        + T0 * max(ch.values())
    )


def best(P):
    """(lg T, lg 8 alpha_0, io) at 1/2 and at 2^-20. goal is the lg of a factor on all terms but the one for names."""
    found = {0.5 * 2.0 ** -P['goal']: (0, 0, 0), 2.0 ** (-20 - P['goal']): (0, 0, 0)}
    for io in P.get('io') or ((3, 4, 5) if W < 2.0**250 or not P['nodes'] else (0, 2, 4)):
        for aL in [2.0 ** (-i / 4) for i in range(-12, 30)]:
            pr = prep(P, aL, io)
            for g in found:
                if err(2.0 ** (found[g][0] + 0.005), P, pr) > g:
                    continue
                a, b = 40, 130
                for _ in range(15):
                    m = (a + b) / 2
                    a, b = (m, b) if err(2.0**m, P, pr) <= g else (a, m)
                found[g] = (a, lg(aL), io)
    return tuple(found.values())


def mk(
    sig=60,
    om=62,
    ap=60,
    b=(10, 20, 14, 14, 14, 9, 18, 17),
    one=(10, 19, 14, 14, 14, 9, 17, 20),
    q=128,
    j=36,
    S0=2**14,
    eps=133,
    ct=1,
    goal=0,
    xb=0,
    nonode=0,
):
    """The parameters. sig, om, ap: bytes of the groups' digests, of note commitments and of the approvals' digests
    (0: no approval proof is selected). b, one: grinding bits of the merge proofs with four slots and one. q: lg of the
    field. j: grid side. S0: cap on sizes (V7). eps: the block proof's error in bits. ct: time of a rerun over T (1 for
    ideal oracles, 4 for bridged ones). goal: lg of the number of keys guessed among. xb: add the terms of Theorem B.
    nonode: the first stage."""
    L = [leaf('group', 6593, 40, 9493, E6, (18,) * 6 + (20,), sig)]
    if ap:
        L.append(leaf('approval', 0, 37, 2, EA, (0, 0, 0), ap, l=1024, head=0))
    nodes = [] if nonode else [node('merge, four slots', 4, j, 32, b, 2), node('merge, one slot', 1, j, 23, one, 1)]
    return dict(om=om, q=q, L=L, lists=[range(len(L))], nodes=nodes, eps=eps, S0=S0, ct=ct, goal=goal, xb=xb)


def job(kw):
    global W
    k = dict(kw)
    W = wf(k.pop('Wb', 64))  # Wb: the bytes whose generic cost is charged for 64-byte collisions
    return best(mk(**k))


def run(jobs):
    """jobs: (label, parameters)."""
    import multiprocessing as mp

    with mp.Pool(int(os.environ.get('JOBS', os.cpu_count()))) as p:
        for (s, _), (a, b) in zip(jobs, p.imap(job, [k for _, k in jobs])):
            print(
                '%-58s %.2f; %.2f (lg 8 alpha_0 %.1f; %.1f)'
                % (s, int(a[0] * 100) / 100, int(b[0] * 100) / 100, a[1], b[1]),
                flush=True,
            )


def flat(
    d,
    om,
    ct,
    ap,
    cap=999,
    cg=8,
    eps=133,
    nm=127,
    e=(119.5, 125, 119.7, 120.7, 115.6, 116, 111.5),
    b=(18,) * 6 + (20,),
    kap=0,
):
    """Lemma S9.2. d: bytes of the groups' digests (sig in mk); om, ap, ct, eps as in mk; cap: lg of the largest collision cost assumed; cg: groups that share a stub;
    nm: lg of the work factor of names; kap: add the block proof's error to the largest charge."""
    w = lambda B: min(wf(B), 2.0**cap / 2**0.5)

    def f(T):
        R = ct * T
        c = [
            2.0**-bb * ((cg if i < len(b) - 1 else 1) * 2**-x + R / w(d) + (i == 0) * 65537 * R / w(om))
            for i, (x, bb) in enumerate(zip(e, b))
        ]
        if ap:
            c += [2**-x + R / w(ap) + (i == 0) * 1025 * R / w(64) for i, x in enumerate(EA)]
        return (
            T * (max(c) + 2.0 ** -eps if kap else max(c + [2.0**-eps]))
            + 4.25 * T * T / 2.0**256
            + R / 2.0**nm
            + 3 * len(b) * R / w(d)
            + 2 * R / w(om)
            + (ct > 1) * 2.0**-69
        )

    o = []
    for g in (0.5, 2.0**-20):
        lo, hi = 40, 130
        for _ in range(30):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if f(2.0**m) <= g else (lo, m)
        o.append('%.2f' % (int(lo * 100) / 100))
    return o
