"""The ring in the positions of a deal, on the moduli q and q' = 2^20 - 3, for seed_dealt_inputs.py.

Four holders on pair keys, one of them corrupt, send the lists and inputs of key generation (proofs/seed-engine-dealt.md, sections 2 and 5).
Each deals masks that it owns modulo q and modulo q', and enters its piece of s1, of width 64/sqrt(3), under both (proofs/secret-rounding.md, section 4, step 4).
A value modulo m is the next string of ceil(log2 m) bits under m (proofs/seed-engine.md, section 1). With the ring dropped from the positions, both rings read the same bits.
Two layouts run: each deal starts at a position of its own, or the values of a ring follow in order from the start of the stream.
"""
from functools import cache
from itertools import combinations, product
from math import pi, sqrt

from _dealt_inputs_keys import forms
from _inputs_kit import Party, flow, step

Q, Q2, COUNT, RANGE = 8380417, (1 << 20) - 3, 32, range(-96, 97)


def stream(net, key, rid, p, m, apart):
    bits, raw = (m - 1).bit_length(), int.from_bytes(flow(32 * COUNT, key, "deal", rid, p, m if forms(net, "ring in deal") else 0), "little")
    values = lambda start, n: [x for i in range(n + 8) if (x := raw >> start + bits * i & (1 << bits) - 1) < m][:n]
    return [values(256 * t, 1)[0] for t in range(COUNT)] if apart else values(0, COUNT)


def line(x, a, wa, b, wb, m): return (wa * (x - b - 1) - wb * (x - a - 1)) * pow(a - b, -1, m) % m


class Owner(Party):
    def __init__(s, net, j, pair, apart):
        super().__init__(net, j)
        s.j, s.pair, s.apart, s.piece = j, pair, apart, [round(x) for x in net.rng.normal(0, 64 / sqrt(3 * 2 * pi), COUNT)]

    @step("rid")
    def send(s, rid):
        """The first receiver subtracts, and the stream values of the other two are points. Gives the listed value of each deal, and the piece less the mask."""
        (u, a, b), out = sorted(s.pair), {}
        for m in (Q, Q2):
            w = {l: stream(s.net, k, rid, s.j, m, s.apart) for l, k in s.pair.items()}
            for t in range(COUNT):
                out[m, t] = (w[u][t] - line(u + 1, a, w[a][t], b, w[b][t], m)) % m, (s.piece[t] - line(0, a, w[a][t], b, w[b][t], m)) % m
        return out


def pieces(apart):
    """Holder 3 is corrupt. A value of a piece fixes both hidden stream values in each ring. It keeps the values on which the strings of the two rings agree where they overlap.
    Where both strings start together, a quarter of the values stay, those that equal the true one modulo 4. In order this is the first place only, and a refused string spoils the places after it.
    The move works if this quarter, or in order the true value alone, is left at 30 or more of 32 places, for two or more of the three honest holders."""
    def play(n):
        keys, rid, won = {c: n.rng.bytes(32) for c in combinations(range(4), 2)}, n.rng.bytes(32), 0
        for p in range(3):
            owner = Owner(n, p, {l: keys[min(p, l), max(p, l)] for l in range(4) if l != p}, apart)
            sent, (u, a, b), left = owner.send(rid=rid), (j for j in range(4) if j != p), []
            own = {m: stream(n, keys[p, b], rid, p, m, apart) for m in (Q, Q2)}

            @cache
            def hidden(m, t, x):
                wa = (x - sent[m, t][1] - line(0, a, 0, b, own[m][t], m)) * pow(line(0, a, 1, b, 0, m), -1, m) % m
                return wa, (sent[m, t][0] + line(u + 1, a, wa, b, own[m][t], m)) % m

            def agree(t, x):
                low, at = (23 * t, [t]) if apart else (20 * t, range(20 * t // 23, (20 * t + 19) // 23 + 1))
                return any(all(sum(hidden(Q, k, y)[i] << 23 * k for k, y in zip(at, pick)) >> low & (1 << 20) - 1 == hidden(Q2, t, x)[i] for i in (0, 1))
                           for pick in product(*[[x] if k == t else left[k] for k in at]))

            for t in range(COUNT):
                left.append([x for x in RANGE if agree(t, x)])
            won += sum(x == ([z for z in RANGE if (z - y) % 4 == 0] if apart else [y]) for x, y in zip(left, owner.piece)) >= COUNT - 2
        return won >= 2
    return play
