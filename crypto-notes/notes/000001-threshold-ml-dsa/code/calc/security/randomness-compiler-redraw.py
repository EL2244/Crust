"""Fresh coins in later rounds do harm: copies redraw a rejection coin until each response leaves, or a noise until its mean is known.

Run: python3 randomness-compiler-redraw.py   (about two minutes on four cores)
Models: the narrow signer of _compiler.py under the compiler, with party 0 corrupt, party 1 copied before round 3 and party 2
good. Part 1 plays the move on messages: copies take the true input and the true tags, and the source is sound. Part 2 counts
what the released responses give. It draws nonces, challenges and coins from seeded generators in place of hashes, applies
the same test, and estimates the secret polynomial by least squares. With redraws each session gives y + c s, so after n
sessions the estimate errs by 1400 / sqrt(49 n) in each coefficient.
Control: the coin comes from the node, so all copies give one verdict and what leaves does not depend on s.
Part 1 also plays a base that sends A y + e in round 3, for its nonce y and an e of deviation 4. There the judge tells when the mean suffices.
"""
from multiprocessing import Pool

from _compiler import *

M, BASE, BLOCK = b"approved", Narrow(), 1 << 14


def sessions(echo, drop, count=30, tries=250):
    """The number of sessions in which a response of party 1 left, and the number of copies that ran."""
    left = ran = 0
    for seed in range(count):
        g = Game(seed, Form(BASE, echo, drop=drop))
        net = Net(g)
        P = {0: net.corrupt(0), 1: g.start(1), 2: g.start(2)}
        g.approve(M, 1, 2)
        net.begin(P, M)
        seen = net.session(P, until=2)
        net.round({2: P[2]}, 3, seen[2])
        for _ in range(tries):
            ran += 1
            if net.round({1: g.copy(P[1])}, 3, seen[2])[1]:
                left += 1
                break
    return left, ran


def averaged(seed, echo, drop, count=2048):
    """The least number of copies, in steps of 128, whose mean gives the nonce, or 0."""
    g = Game(seed, Form(Flooded(), echo, drop=drop))
    net = Net(g)
    P = {0: net.corrupt(0), 1: g.start(1), 2: g.start(2)}
    g.approve(M, 1, 2)
    net.begin(P, M)
    seen, got = net.session(P, until=2), []
    net.round({2: P[2]}, 3, seen[2])
    for n in range(1, count + 1):
        got.append(rows(net.round({1: g.copy(P[1])}, 3, seen[2])[1]))
        if n % 128 == 0:
            image = ntt(got[0] + np.rint(centre(np.array(got) - got[0]).mean(0)).astype(np.int64))
            if g.is_nonce(P[1], centre(intt(np.array([solve(g.A[:, :, t], image[:, t])[0] for t in range(N)]).T))):
                return n
    return 0


TWIST = np.exp(1j * np.pi * np.arange(N) / N)
there = lambda a: np.fft.fft(a * TWIST)
back = lambda a: (np.fft.ifft(a) / TWIST).real


def block(job):
    """Sums for least squares over all responses and over those that pass on the first coin, and the number of draws."""
    seed, s = job
    rng = np.random.default_rng(seed)
    c = np.zeros((BLOCK, N))
    np.put_along_axis(c, np.argpartition(rng.random((BLOCK, N), dtype=np.float32), TAU, axis=1)[:, :TAU], rng.integers(0, 2, (BLOCK, TAU)) * 2 - 1, 1)
    fc = there(c)
    v = np.rint(back(fc * there(s)))
    z = gauss(rng, BASE.width, BLOCK) + v
    draws = rng.geometric(BASE.chance(z, v))  # the place of the first coin that passes
    fz, first = there(z), draws == 1
    return [((fc[k].conj() * fz[k]).sum(0), (abs(fc[k]) ** 2).sum(0), k.sum()) for k in (draws > 0, first)], draws.sum()


def estimate(parts, s):
    n, e = sum(x[2] for x in parts), back(sum(x[0] for x in parts) / sum(x[1] for x in parts))
    return n, np.std(e - s), np.corrcoef(e, s)[0, 1], int((np.rint(e) == s).sum())


if __name__ == "__main__":
    for echo in ("wait", "seal"):
        for kind, drop in (("the coin from the source", "coins from the node"), ("the coin from the node", ())):
            left, ran = sessions(echo, drop)
            print(f"{echo}: {kind}: a response left in {left} of 30 sessions, {ran} copies ran", flush=True)
            assert (left == 30) == bool(drop)
            with Pool(4) as pool:
                counts = pool.starmap(averaged, [(seed, echo, drop) for seed in range(4)])
            print(f"{echo}: {kind.replace('coin', 'noise')}: copies until the nonce shows, or 0 if 2048 do not suffice: {counts}", flush=True)
            assert all(counts) if drop else not any(counts)
    for seed in (0, 1):
        s = np.random.default_rng(seed).integers(-ETA, ETA + 1, N)
        with Pool(4) as pool:
            out = pool.map(block, [([seed, k], s) for k in range(256)])
        for blocks in (4, 16, 64, 128, 256):
            n, error, _, right = estimate([x[0][0] for x in out[:blocks]], s)
            print(f"seed {seed}: {n} sessions with redraws: error {error:.3f}, rule {BASE.width / np.sqrt(TAU * n):.3f}, {right} of 256 coefficients right")
        whole = 1 + max(k for k in range(1, 257) if estimate([x[0][0] for x in out[:k]], s)[3] < N)
        print(f"seed {seed}: {sum(x[1] for x in out) / (256 * BLOCK):.1f} draws a session; all 256 right from {whole * BLOCK} sessions on, in steps of {BLOCK}")
        report("event", f"seed {seed}, redraws, {256 * BLOCK} sessions: the polynomial", right == N)
        n, error, fit, right = estimate([x[0][1] for x in out], s)
        even = estimate([x[0][0] for x in out[:round(n / BLOCK)]], s)
        print(f"seed {seed}: one coin: {n} responses, correlation with s {fit:.3f}, {right} right; {even[0]} responses with redraws: correlation {even[2]:.3f}, {even[3]} right")
        report("control", f"seed {seed}, one coin, the same sessions: a correlation above 0.25", abs(fit) > 0.25)
