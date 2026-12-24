# schedules.py: random schedules of branches that move timing; citable anchors with and without the anchor rule
import random, bisect


def ep(ends, h):
    return bisect.bisect_right(ends, h)  # ends = first heights of epochs 1,2,..


def idx(r, l):
    return ep(r[2], max(l - r[0], 0))


def mk(rng):
    H = 90
    g, L = rng.randint(0, 4), rng.randint(1, 6)
    E = g + L + rng.randint(0, 4)
    rules = [(g, L, list(range(E, 400, E)))]
    hs = [0]
    for _ in range(rng.randint(1, 3)):
        h0 = hs[-1] + rng.randint(1, 25)
        og, oL, oe = rules[-1]
        if rng.random() < 0.2:
            rules.append(rules[-1])
            hs.append(h0)
            continue
        g, L = rng.randint(0, 6), rng.randint(1, 8)
        keep = [x for x in oe if x < h0]
        last = keep[-1] if keep else 0
        nxt = max(h0, last + g + L) + rng.randint(0, 4)
        ends = keep[:]
        while nxt < 400:
            ends.append(nxt)
            nxt += g + L + rng.randint(0, 3)
        rules.append((g, L, ends))
        hs.append(h0)
    return hs, rules, H


def run(rule, seed, N):
    rng = random.Random(seed)
    bad = win = tot = worlds = 0
    for _ in range(N):
        hs, R, H = mk(rng)
        b = 0
        br = lambda h: bisect.bisect_right(hs, h) - 1
        for h in range(H):
            j = br(h)
            for l in range(max(0, h - R[j][1] + 1), h + 1):
                ok = True
                if rule:
                    for i in range(1, j + 1):
                        if R[i] is R[i - 1]:
                            continue
                        f0 = ep(R[i - 1][2], hs[i] - 1)
                        if idx(R[i - 1], l) < f0 or idx(R[i], l) < f0:
                            ok = False
                        if l < hs[i] and not all(hs[i] < l + R[k][1] for k in range(i)):
                            ok = False
                if not ok:
                    continue
                tot += 1
                e = idx(R[j], l)
                if e != idx(R[br(l)], l):
                    bad += 1
                    b = 1
                p = 1 if ep(R[j][2], l + R[j][1] - 1) > e else 0
                if not (e <= ep(R[-1][2], h) <= e + p):
                    win += 1
        worlds += b
    return tot, bad, worlds, win


if __name__ == '__main__':
    for rule in (1, 0):
        print('anchor rule', rule, 'citable pairs, header index differs, worlds, window fails:', run(rule, 11, 6000))
