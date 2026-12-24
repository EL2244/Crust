"""Builder capacity. Time in epochs after closing; work in epoch-loads; preemptive scheduling (earliest deadline or shortest job first) at constant capacity C.
Unit tiles are built natively and cost the builders nothing. LAM = build lag: time from the start of proving for epoch f-1 until frontier f is due."""

from schedule import Schedule
import heapq

LAM = 2432 / 4096


def sim(Wi, Ki, m, C, pol, X):
    # pol: edf | size (shortest job first). X: the frontier may trail the unit tiles by X epochs to wait for whole tiles
    S = Schedule(Wi, Ki)
    P = S.P
    K = Ki + m
    Tn = (m + 2) * P
    # (release = node, work)
    J = [(v, v - S.node(v).a) for v in range(1, Tn + P + 1) if v - S.node(v).a > 1]
    work = sum(j[1] for j in J) / (Tn + P)
    t = 0
    i = 0
    h = []
    done = [(v, v - 1, v) for v in range(1, Tn + P + 1)]
    while i < len(J) or h:
        if not h:
            t = max(t, J[i][0])
        while i < len(J) and J[i][0] <= t:
            v, L = J[i]
            heapq.heappush(h, [L if pol == "size" else v, L, v])
            i += 1
        nx = J[i][0] if i < len(J) else 1e18
        j = h[0]
        if t + j[1] / C <= nx:
            t += j[1] / C
            heapq.heappop(h)
            done.append((t, S.node(j[2]).a, j[2]))
        else:
            j[1] -= (nx - t) * C
            t = nx
    done.sort()
    best = {}
    i = 0
    H = 1e9
    bad = 0
    have = set()
    fetch = cnt = 0
    lat = max(x[0] - x[2] for x in done)
    got = set()
    f = grow = 0
    for fu in range(1, Tn):
        while i < len(done) and done[i][0] <= fu + LAM + 1e-9:
            _, a, b = done[i]
            i += 1
            got.add((a, b))
            for p in range(a + 1, b + 1):
                if p not in best or (a, b) < best[p]:
                    best[p] = (a, b)
        f = max([f, fu - X] + [y for y in range(max(1, fu - X), fu + 1) if all((n.a, n.b) in got for n in S.canon(y))])
        grow = max(grow, fu - f)
        p = f
        cov = []
        while p > 0:
            cov.append(best[p])
            p = best[p][0]
        new = [x for x in cov if x not in have]
        if fu >= (m + 1) * P:
            r = f - cov[min(K, len(cov)) - 1][0]
            H = min(H, r)
            bad += r < m * P
            cnt += 1
            fetch += len(new)
        have |= set(new)
    return dict(H=H, bad=bad, work=work, lat=lat, grow=grow, fetch=fetch / cnt)


def least(Wi, Ki, m, X):
    lo, hi = 1, 2048
    while hi / lo > 1.001:
        c = (lo * hi) ** 0.5
        if any(sim(Wi, Ki, m, c, p, X)["bad"] == 0 for p in ("edf", "size")):
            hi = c
        else:
            lo = c
    return hi


if __name__ == "__main__":
    print("A. least capacity with every note of age <= 2P spendable in one slot; c per tx = 2 entries x 1.25 c x C")
    for X in (0, 1, 2, 3, 4):
        c = least(4, 5, 2, X)
        print("(4,5) K=7 X=%d C=%.1f c per tx %.0f" % (X, c, 2.5 * c))
    print("B. by schedule: w0 k0 P K | mean load | C at X=0, X=2")
    for Wi, Ki in [(3, 7), (4, 5), (5, 4), (7, 3), (14, 2), (3, 4), (4, 4)]:
        print(
            Wi,
            Ki,
            Schedule(Wi, Ki).P,
            Ki + 2,
            "| %.2f | %.0f %.0f" % (sim(Wi, Ki, 2, 64, "edf", 0)["work"], least(Wi, Ki, 2, 0), least(Wi, Ki, 2, 2)),
        )
    print(
        "C. (4,5), K=7: C X policy; H worst one-slot horizon, bad = epochs per era with H<2P, lag of whole tiles, grow = extra window epochs, fetch = new tiles per epoch"
    )
    for C in (6, 8, 16, 32, 64, 128):
        for X, pol in ((0, "size"), (1, "size"), (2, "size"), (99, "edf")):
            r = sim(4, 5, 2, C, pol, X)
            print(
                C,
                X,
                pol,
                "H=%d bad=%d lag=%.2f grow=%d fetch=%.2f" % tuple(r[k] for k in "H bad lat grow fetch".split()),
            )
