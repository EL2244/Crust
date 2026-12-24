#!/usr/bin/env python3
"""One hash call with T guesses of the challenge, on the open cells of Glaze (proofs/glaze-guess.md, section 6; the move of proofs/pingo-adaptive.md, section 9).

Run: python3 adaptive-glaze-guesses.py   (about two minutes on four cores)

Keys, nonces, cells and masked responses have the sizes of specs/glaze.md at 8 of 8 and 12 of 12. The set of challenges is cut to 64, so that hits can be counted, and the verifier is that of
FIPS 204 on this set. Stand-ins: rounded normal values for pieces and nonces, cells as Reveal opens them, and steering by the expected count of hints. Scores, proofs and the choice among 64
neighbours are left out, so each attempt is answered. The forger is the coordinator. It records releases on approved messages, adds the cells of signer r from release r, and hashes. After a hit on
the challenge of release r it reads the stores (share and pair keys) of the other T - 1 signers. Each call counts as a game of its own on shared releases, and corruptions do not carry over.
"""
from multiprocessing import get_context

import numpy as np
from scipy.special import ndtr

import _mldsa65 as stock
from _adaptive_plays import H, Q, uniform
from _mldsa65 import BETA, GAMMA1, GAMMA2, OMEGA

M, ROWS = 64, {8: (115000, 20500), 12: (122500, 22000)}
CUT = [stock.sample_in_ball(H("challenge", i, size=48)) for i in range(M)]


def index(mu, w1): return int.from_bytes(H(mu, w1, size=8), "little") % M
def turned(a, e): return np.concatenate([-a[..., 256 - e % 256:], a[..., :256 - e % 256]], -1) * (1 if e < 256 else -1)


class Group:
    def __init__(g, T, veils, seed):
        g.T, g.veils, g.rng, g.signed = T, veils, np.random.default_rng(seed), []
        piece = [np.rint(g.rng.normal(0, 1, (11, 256)) * np.array([7.2] * 5 + [1.475] * 6)[:, None]).astype(np.int64) for _ in range(T)]
        g.key, pair = stock.Key(g.rng, sum(piece)[:5], sum(piece)[5:]), {(i, j): g.rng.bytes(32) for i in range(T) for j in range(i)}
        g.store = [dict(share=piece[i][:5], pair={j: pair[max(i, j), min(i, j)] for j in range(T) if j != i}) for i in range(T)]
        g.dev = np.array([ROWS[T][0] / T ** .5] * 5 + [(ROWS[T][1] ** 2 / T - 8184 ** 2 / 12) ** .5] * 6)[:, None]
        column = stock.intt(g.key.A)
        g.first, g.second = np.array([turned(column[:, 0], e) for e in range(512)]), np.array([turned(column[:, 1], b) for b in range(8)])

    def steer(g, cells, known=()):
        """The offset U and the high bits with the fewest expected hints. known holds c t0 for the challenges that the forger guesses."""
        w, wide, best = 8184 * cells + 4092 * g.T + (sum(known) // g.T if known else 0), (ROWS[g.T][1] ** 2 + 49 * 2 ** 26 / 12) ** .5, []
        for b in range(8):
            cost = ndtr((np.abs(stock.centre((w + g.second[b] + g.first) % Q, 2 * GAMMA2)) - GAMMA2) / wide).sum((1, 2))
            best += [(cost[e], b, e) for e in np.argsort(cost)[:8]]
        if known:
            gap = lambda x, c: np.abs(stock.centre(x + c - sum(known) // g.T - 2 * GAMMA2 * stock.high(x)))
            best = [(sum(ndtr((gap(w + g.second[b] + g.first[e], c) - GAMMA2) / ROWS[g.T][1]).sum() for c in known), b, e) for _, b, e in best]
        _, b, e = min(best)
        U = np.zeros((5, 256), dtype=np.int64)
        U[0], U[1] = turned(np.eye(1, 256, dtype=np.int64)[0], e), turned(np.eye(1, 256, dtype=np.int64)[0], b)
        return U, stock.high(w + g.second[b] + g.first[e])

    def release(g, name):
        """Commit, Reveal and Answer on one attempt. Returns what the coordinator sees: the cells of each signer, the challenge and the masked responses."""
        y = [np.rint(g.rng.normal(0, 1, (11, 256)) * g.dev).astype(np.int64) for _ in range(g.T)]
        veil = lambda i: zero_share(g.store[i], i, (6, 256), "veil", name) if g.veils else 0
        cells = [(stock.apply(g.key.A, x[:5]) + x[5:] + veil(i)) % Q // 8184 for i, x in enumerate(y)]
        U, w1 = g.steer(sum(cells) % 1024)
        c = index(H("approved", name), w1)
        sent = [(x[:5] + stock.zmul(CUT[c], g.store[i]["share"]) + zero_share(g.store[i], i, (5, 256), "mask", name)) % Q for i, x in enumerate(y)]
        g.signed.append(g.verify(H("approved", name), c, stock.centre(U + sum(sent)), w1))
        return cells, c, sent

    def verify(g, mu, c, z, w1):
        v = (stock.apply(g.key.A, z) - stock.mul(CUT[c], g.key.t1 << 13)) % Q
        h = (stock.high(v) != w1).astype(np.int64)
        return bool(np.abs(z).max() < GAMMA1 - BETA and h.sum() <= OMEGA and index(mu, stock.use_hint(h, v)) == c)


def zero_share(store, i, shape, *label): return sum((1 if j > i else -1) * uniform(shape, k, *label) for j, k in store["pair"].items())


def world(T, mode, seed, calls=160):
    g, seen, n = Group(T, mode == "veils", seed), {}, 0
    while len(seen) < T:      # releases with distinct challenges
        n += 1
        r = g.release(n)
        seen.setdefault(r[1], (n, r))
    order = list(seen)
    U, w1 = g.steer(sum(seen[c][1][0][r] for r, c in enumerate(order)) % 1024, [stock.zmul(CUT[c], g.key.t0) for c in order])
    hits = wins = 0
    for k in range(calls):
        mu = H("never approved", k)
        c = index(mu, w1)
        if c not in seen:
            continue
        r = order.index(c)
        left = {"wrong": (r + 1) % T, "ahead": 0}.get(mode, r)
        read = {j: g.store[j] for j in range(T) if j != left}      # the corruptions
        z = U.copy()
        for j, cj in enumerate(order):
            name, (_, _, sent) = seen[cj]
            if j in read:      # the nonce of j in release j, and its response to c
                z += sent[j] - zero_share(read[j], j, (5, 256), "mask", name) + stock.zmul(CUT[c] - CUT[cj], read[j]["share"])
            else:              # the response of the signer that is left; its masks cancel against those of the others
                z += sent[j] + sum(zero_share(s, i, (5, 256), "mask", name) for i, s in read.items())
        hits, wins = hits + 1, wins + g.verify(mu, c, stock.centre(z), w1)
    return hits, wins, sum(g.signed), n


if __name__ == "__main__":
    good = True
    with get_context("fork").Pool(4) as pool:
        for T in ROWS:
            for mode, text in (("late", "the victims are chosen after the hit"), ("ahead", "control, the victims are fixed ahead"), ("wrong", "control, the signer of the hit is corrupted and another is left"),
                               ("veils", "control, veils from pair keys on the images (rule A1 for Pingo)")):
                hits, wins, signed, made = np.sum(pool.starmap(world, [(T, mode, s) for s in range(8)]), 0)
                print(f"{T} of {T}, {text}: 1280 calls, {hits} hits, {wins} forgeries; one guess gives {1280 // M}, and T guesses {1280 * T // M}; {signed} of {made} releases signed", flush=True)
                good &= signed > made / 2 and (wins > 0.5 * T * 1280 / M if mode == "late" else wins < 2 * 1280 / M if mode == "ahead" else wins == 0)
    raise SystemExit(not good)
