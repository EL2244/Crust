"""Models for tests in turn on kept pieces: the size of a proof of verdicts, trees, lanes and a simulation of lanes.
Rounds take it that spare commitments wait for the repeats of failed sessions."""
import math
from functools import lru_cache
from math import exp, log

import numpy as np
from scipy.stats import binom

from _rime_capped import live

# ---- SmallWood, counted as in glaze_proof_size.py ----
def lb(n, k):
    if k < 0 or k > n: return float("-inf")
    if n > 1e9: return sum(math.log2(n - i) for i in range(k)) - math.lgamma(k + 1)/log(2)
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1))/log(2)
@lru_cache(None)
def nodes(q, n):
    total, whole = 0.0, lb(n, q)
    for j in range(1, int(math.log2(n)) + 1):
        sub = 2**(j - 1); none = 2**(lb(n - sub, q) - whole) if n - sub >= q else 0.0; both = 2**(lb(n - 2*sub, q) - whole) if n - 2*sub >= q else 0.0
        total += (n >> j)*2*(none - both)
    return total
def argument(lam, P, blocks, post, D, quad, s, beta, log_n, grind=12, salt=24, digest=0):
    """Bytes of a proof on rows of s entries, with post entries sent masked, constraints of degree D on entries and linear or quadratic sums.
    Also its counts, and log2 of the errors for a hash call: degree test, combinations, points, positions, and the positions of the party's own proof."""
    logp = math.log2(P); rows = sum(-(-b//s) for b in blocks); rho = math.ceil(lam/logp); lp = 1; gl = lambda lp: 3*s + 2*lp - 3 if quad else 2*s + lp - 2
    while lb(P - 2**20, lp) - lb(max(D*(s + lp - 1), gl(lp)), lp) < lam: lp += 1
    dw, d1, dgl = s + lp - 1, D*(s + lp - 1) - s, gl(lp); nu = sum(-(-max(1, d + 1 - lp)//s) for d in [dw]*rows + [d1]*rho + [dgl]*rho); nc, n, q = -(-nu//beta), 2**log_n, 1
    while lb(n, q) - lb(nc + q, q) + grind < lam:
        q += 1
        if nc + q >= n/2: return 1e9, (), ()
    eta = 1
    while eta*logp - lb(n, nc + q + 1) < lam: eta += 1
    hb, sb = digest or math.ceil(2*lam/8), salt; fe = eta*(nc + q) + post + rho*(d1 + 1) + rho*dgl + lp*(nu + beta*q) + q*beta*s
    errors = lb(n, nc + q + 1) - eta*logp, -rho*logp, lb(max(D*(s + lp - 1), dgl), lp) - lb(P - 2**20, lp), lb(nc + q, q) - lb(n, q) - grind, -lb(n, q) - grind
    return fe*math.ceil(logp)/8 + nodes(q, n)*hb + q*sb + hb + 10, (s, beta, log_n, q, lp, rho, eta), errors
FIELD, RANGE, RULE = 2013265921, 29, 257
@lru_cache(None)
def best(n, lam=192, logs=(12, 13, 14), digest=0, block=128):
    """The shortest proof for n slots of 257 entries, 128 entries for the block (none in the short form) and a range of 29 bits for each verdict."""
    return min(argument(lam, FIELD, [RULE*n + block, RANGE*n], RANGE*n, 2, False, s, beta, k, salt=32, digest=digest) for s in (8, 11, 16, 22, 32, 44, 64, 96, 128, 192) for beta in (1, 2, 3, 4, 6, 8) for k in logs)
SLOTS = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384)
def proof(n, block=128): return exp(np.interp(log(n), np.log(SLOTS), np.log([best(k, block=block)[0] for k in SLOTS]))) if n <= SLOTS[-1] else best(SLOTS[-1], block=block)[0]*(n/SLOTS[-1])**.6
LEAF, SLACK = RULE*31/8 + 32, 2.0**-15
SUM, REPLY = 4416, 50      # what a first that turns receives at a call (a sum modulo q - 1) and sends (a value and a pointer)
# ---- a tree of stages: a[s] signers test in stage s, and a node of stage s + 1 has b[s] children ----
def tree(g, filt, a, b):
    """The chance that a top node passes, the nodes of each stage, and the mean verdicts that each stage proves for a pass."""
    G = len(a); n = [int(np.prod(b[s:])) for s in range(G)]; u, pk, e, A, D, P = filt, np.zeros(G), np.eye(G), 0, 0, 0
    for s in range(G):
        if s: k = np.arange(b[s - 1]); w = (1 - P)**k*P; u = w.sum(); pk = (k @ w)/u*D + A
        ga = g**a[s]; Pn = u*ga; A = pk + a[s]*e[s]; D = ((1 - u)*(b[s - 1]*D if s else 0) + u*(1 - ga)*(pk + e[s]))/(1 - Pn); P = Pn
    return P, n, pk
@lru_cache(None)
def groups(T, G, most=8):
    """Sizes of G groups that do not fall, with one signer in the first."""
    out = []
    def rec(a, left):
        if len(a) == G - 1:
            if left >= a[-1]: out.append(tuple(a) + (left,))
            return
        for x in range(a[-1], min(left, most + 1)): rec(a + [x], left - x)
    rec([1], T - 1); return out
def branchings(g, filt, a):
    res = [()]
    for s in range(len(a) - 1): res = sorted({b + (max(1, round(x/tree(g, filt, a[:s + 1], b)[0])),) for b in res for x in (.35, .5, .7, 1, 1.4, 2)})
    return res
def tree_price(T, G, g, filt, c, att, resp, fixed, lim, most, memo={}):
    """The first signer is on the coordinator's machine. Bytes of a remote signer, rounds, challenges, releases, and a description."""
    key = (T, G, round(g, 3))
    if key not in memo:
        cand = sorted((sum(a[s]*n[s] for s in range(1, G))/P, a, b) for a in groups(T, G) for b in branchings(g, filt, a) for P, n, _ in [tree(g, filt, a, b)]); memo[key] = cand[:40] + [x for x in cand if max(x[2]) <= 3][:20]
    best = None
    for _, a, b in memo[key]:
        P, n, pk = tree(g, filt, a, b); pieces = sum(a[s]*n[s] for s in range(1, G))/(T - 1); pf = [proof(n[s]) + LEAF*pk[s]/a[s] for s in range(G - 1)] + [0]
        up = sum(a[s]*pf[s] for s in range(1, G))/(T - 1); dn = sum(a[s]*(sum(a[r]*pf[r] for r in range(s)) + att*(1 + pk[:s].sum())) for s in range(1, G))/(T - 1)
        for x in np.arange(.1, 3.3, .1):
            k = max(1, round(x/P))
            for ask in (1, 2, 4):
                if ask > min(k, most): continue
                j = np.arange(ask + 1); pm = live(P, k, ask); s = 1/(1 - float(pm @ (1 - c)**j)); sent = float(pm @ ((1 - (1 - c)**j)/c))
                by, rd = s*(fixed + 128*(G > 2) + (att + .25)*k*pieces + (resp + up)*sent), s*(G + (1 + (G > 2))*sent)
                if rd <= lim and (best is None or by < best[0]): best = (by, rd, s*k*n[0], s*sent, k*n[0], ask, s, dict(a=a, b=b, pieces=s*k*pieces, down=s*(56*k*pieces + T*224 + dn*sent)/1e3, first=pf[0]/1e3))
    return best
# ---- lanes ----
LATE, SPAN, PARTS = 1.04, 2.5, 8      # restarts of lanes whose pieces wait too long; a session ends after SPAN times the mean search; a release closes one part of the lanes
slow = lambda c: sum((1 - c)**i/(1 - i/PARTS) for i in range(PARTS - 1))/sum((1 - c)**i for i in range(PARTS - 1))
def lane_form(T, a, x, lm, filt, c, att, resp, fixed, lim, host):
    """host = 1: the first signer is on the coordinator's machine. host = 0: the first place turns, takes a round and receives a sum."""
    G, A = len(a), np.array(a); l = lm/np.sqrt(x); ga = np.exp(-l*A); q = ga[0]*filt; reach = np.concatenate([[1], np.cumprod(ga)[:-1]])/ga[0]; n1 = 1/(ga[1:].prod()*c)
    by1 = att - 96*np.log2(x) + 40; use = LATE*A*reach; pi, rho = use[1:].sum(), LATE*reach[1:].sum() + 1 - host; lead = G - host; who = T - host; more = 1/(1 - exp(-SPAN))
    c *= exp(-2*SLACK*min(lim/rho, 1/reach[-1] + 1)*(1 + (A*reach)[1:-1].sum())); n1 = 1/(ga[1:].prod()*c); room = lim - more*(lead + 1) - 2/c
    if room <= 1: return None
    L, took, per = slow(c)*n1*rho/room, lim, (use*by1)[1:].sum()
    if L < PARTS:      # few lanes: a spare lane starts after a release that fails
        L = next((k for k in range(1, PARTS + 1) if (n1*rho + (1/c - 1)*(lead + 1))/k <= room), PARTS); took = lim - room + (n1*rho + (1/c - 1)*(lead + 1))/L; room = n1*rho/L; more += (1/c - 1)/L
    sent = (n1*per + more*L*((A*by1)[1:].sum() + lead*per/rho))/who; pieces = (n1*pi + more*L*(T - 1 + lead*pi/rho))/who
    cyc = min((room + lead)/rho, 1/reach[-1] + 1); far = min((SPAN*room + lead)/rho, 3.5/reach[-1]); need = np.array([cyc/q] + [cyc*r for r in reach[1:]]); slots = np.array([far/q] + [far*r for r in reach[1:]])*.7 + 3
    pf = [proof(slots[s]) + LEAF*need[s]*(1 if s == 0 else ga[s] + (1 - ga[s])/a[s]) + 1000 for s in range(G - 1)] + [1000]
    up = (sum(a[s]*pf[s] for s in range(1, G)) + (1 - host)*(pf[0] + by1[0]*need[0]))/who
    wait = [min(cyc, 1/reach[s] + 1) for s in range(G)]
    past = [att*(T - 1 + wait[s]*(1/q + use[1:s].sum())) + pf[0] + sum(a[r]*pf[r] for r in range(1, G - 1)) for s in range(G)]
    down = (56*pieces + (1 - host)*SUM*(n1 + more*L*lead/rho)/T + sum(a[s]*past[s] for s in range(1, G))/who/c)/1e3
    return more*(fixed + 700) + sent + (1 - host)*REPLY*(n1 + more*L*lead/rho)/who + (resp + up)/c, took, (n1 + more*L*lead/rho)/q, 1/c, round(L), 1, more, dict(a=a, x=tuple(round(v, 2) for v in x), lanes=round(L), pieces=pieces, proofs=up/c/1e3, down=down, first=pf[0]/1e3, room=room, slots=tuple(int(v) for v in slots[:-1]))
def lane_price(T, Gs, lm, filt, c, att, resp, fixed, lim, host, skew=True):
    best = None
    for G in Gs:
        for a in groups(T, G):
            A = np.array(a); mid = np.cumsum((0,) + a[:-1]) + A/2
            for x0, pw in ([(x0, pw) for x0 in (1, .7, .5) for pw in (0, .1, .2)] if skew else [(1, 0)]):
                x = mid**pw; x[1:] *= (T - x0)/(A[1:] @ x[1:]); x[0] = x0
                if x.min() < .5: continue
                r = lane_form(T, a, x, lm, filt, c, att, resp, fixed, lim, host)
                if r and (best is None or r[0] < best[0]): best = r
    return best
def simulate(T, a, x, lm, filt, c, L, span, host, runs, seed=1, keep=True):
    """Mean rounds and pieces sent by a remote signer for one signature. keep = False: every refusal throws all pieces of the lane away."""
    rng = np.random.default_rng(seed); G, A = len(a), np.array(a); ga = np.exp(-lm/np.sqrt(np.array(x))*A); rounds = pieces = 0
    for _ in range(runs):
        done = False
        while not done:
            at = np.full(L, int(host)); part = np.arange(L) % PARTS; rounds += 1; pieces += L*(T - 1)
            for _ in range(span):
                rounds += 1; ok = (at == 0) | (rng.random(len(at)) < ga[at]); pieces += (A[at]*(at > 0)).sum()*LATE
                if not keep: pieces += sum(A[s + 1:].sum() for s in at[~ok])
                won = ok & (at == G - 1); at = np.where(ok & ~won, at + 1, int(host))
                for z in set(part[won]):
                    rounds += 2
                    if rng.random() < c: done = True; break
                    if L < PARTS: pieces += T - 1
                    else: at, part = at[part != z], part[part != z]
                if done or not len(at): break
    return rounds/runs, pieces/runs/(T - host)
# ---- the host first, on Rime with accept bits first ----
def host_first(T, M, c, b, K, ask, s2=.006, cell=1920, resp=3680, ct=48):
    """A remote signer's bytes sent and received and the rounds, for sessions of K attempts with b pieces of the host each and ask sets of slots."""
    g = 1/M; gh = g*exp(s2); some = 1 - (1 - gh)**b; p = some*exp(-s2)*g**(T - 1); j = np.arange(ask + 1); pm = live(p, K, ask); fail = float(pm @ (1 - c)**j); want = float(pm @ j)
    k = np.arange(1, b + 1); leaves = float(k @ ((1 - gh)**(k - 1)*gh))/some; path = 64*math.ceil(math.log2(K*b*2 + 1))
    sent = 128 + cell*K + 48 + (K + 7)//8 + resp*want; down = 96 + 67 + 64*T + 128 + 64 + ct*K + (1 - pm[0])*(64 + 48*T + proof(ask*b, 0)) + want*(cell + 2*path + leaves*(cell + 32 + LEAF))
    return sent/(1 - fail), down/(1 - fail), (3 - pm[0])/(1 - fail), fail, K*b
def plain(T, M, c, K, cell=1920, resp=3680, ct=48):
    """Suite 2 as built, and with sent challenges: bytes sent, received, received with sent challenges, rounds with spare commitments."""
    p = M**-T; j = np.arange(K + 1); pm = binom.pmf(j, K, p); w = np.minimum(j, 4); fail = float(pm @ (1 - c)**w); want = float(pm @ w)
    return ((128 + cell*K + 48 + (K + 7)//8 + resp*want)/(1 - fail), (96 + 67 + 64*T + cell*K + 128 + 48*T)/(1 - fail), (96 + 67 + 64*T + 192 + ct*K + 48*T + want*(cell + 64*math.ceil(math.log2(K))))/(1 - fail), (3 - pm[0])/(1 - fail))
def two_leaves(T, M, c, K, cell=1920, resp=3680, ct=48):
    """The host tries two pieces with no proof, and opens the one at which it stops."""
    p = (1 - (1 - 1/M)**2)*M**(1 - T); j = np.arange(K + 1); pm = binom.pmf(j, K, p); w = np.minimum(j, 4); fail = float(pm @ (1 - c)**w); want = float(pm @ w)
    return ((128 + cell*K + 48 + (K + 7)//8 + resp*want)/(1 - fail), (96 + 67 + 64*T + 256 + ct*K + 48*T + want*(2*cell + 32 + 64*math.ceil(math.log2(K)) + 64*math.ceil(math.log2(2*K))))/(1 - fail), (3 - pm[0])/(1 - fail), K)
