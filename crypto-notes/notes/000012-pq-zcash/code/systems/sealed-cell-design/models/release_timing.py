"""When a payment is mined (C.8, F.3 and F.4 of the sealed-cell design).

The lag t - h runs from a payment's anchor to the block that mines it. We compute its law for
several kinds of payment, and its statistical distance from that of a prompt payment.

Blocks arrive as a Poisson process with mean spacing 75 s, and a payment is mined in the first
block after it is sent. A prompt payment is requested at a uniform time, so its tip is h + 10
plus a phase that is uniform in 0..7. It is then signed and sent. The process has no memory,
so the number of blocks in a wait of d seconds is Poisson with mean d/75, whenever the wait
starts. We average that law over SAMPLES draws of the wait.

  fast signers    2 s
  mixed signers   exponential, with a mean of 10, 30, 120 or 300 s, each with probability 1/4
  a delay         uniform in [0, 600) s (A.7)
  a peer's answer exponential with the stated mean; a round ends with the last peer's answer
  a joint session three rounds (Agree, Draft, Part) and the slowest party's signing before it
                  is ready, and one round for the handover at Send

The last part checks some figures on simulated block times, with no use of the Poisson law.
"""
from math import exp, factorial
import numpy as np
from scipy.stats import poisson

SPACING, DELAY, SAMPLES, TOP = 75.0, 600.0, 200_000, 160
rng = np.random.default_rng(1)


def blocks_in(wait):
    """Law of the number of blocks in a random wait."""
    hist, edges = np.histogram(wait, bins=np.arange(0, wait.max() + 1.0, 0.5))
    mean = (edges[:-1] + 0.25)[hist > 0] / SPACING
    if np.ptp(wait) == 0:
        return poisson.pmf(np.arange(TOP), wait[0] / SPACING)
    return (hist[hist > 0] / len(wait)) @ poisson.pmf(np.arange(TOP)[None, :], mean[:, None])


def point(k):
    return np.eye(TOP)[k]


def add(*laws):
    out = point(0)
    for x in laws:
        out = np.convolve(out, x)[:TOP]
    return out


def distance(p, q):
    return 0.5 * np.abs(p - q).sum()


def signing(kind, parties=1):
    if kind == "fast":
        return np.full(SAMPLES, 2.0)
    means = rng.choice([10.0, 30.0, 120.0, 300.0], (SAMPLES, parties))
    return rng.exponential(means).max(axis=1)


def delay(parties=1):
    return rng.uniform(0, DELAY, (SAMPLES, parties)).max(axis=1)


def round_trip(parties, mean):
    return rng.exponential(mean, (SAMPLES, parties - 1)).max(axis=1)


PHASE = np.array([1 / 8] * 8 + [0] * (TOP - 8))


def prompt(kind):
    return add(point(11), PHASE, blocks_in(signing(kind)))


def post_dated(wait):
    return add(point(11), blocks_in(wait))


def retry(kind, phase, when):
    """A retry whose refusal ends as a block of the given phase arrives."""
    sign = blocks_in(signing(kind))
    if when == "no delay":
        return add(point(11 + phase), sign)
    waited = add(point(phase), blocks_in(delay()))
    if when == "built before the delay":
        return add(point(11), waited, sign)
    folded = np.zeros(TOP)
    np.add.at(folded, np.arange(TOP) % 8, waited)
    return add(point(11), folded, sign)


def joint(kind, parties, mean, ahead, send):
    """Anchor h0 + ahead. The session sends from block h + 10, or when it is ready if that is later."""
    ready = sum(round_trip(parties, mean) for _ in range(3)) + signing(kind, parties)
    at_ready = add(PHASE, blocks_in(ready))  # tip - (h0 + 10) when the session is ready
    start = np.zeros(TOP)
    np.add.at(start, np.maximum(np.arange(TOP) - ahead, 0), at_ready)
    handover = round_trip(parties, mean)
    wait = {"beside": lambda: np.maximum(delay(), handover),  # the delay is drawn at h + 10 and runs beside the handover
            "after": lambda: delay() + handover,              # one follows the other
            "every": lambda: delay(parties) + handover,       # every party delays before it hands over
            "none": lambda: handover}[send]()
    return add(point(11), start, blocks_in(wait))


def main():
    base = {k: prompt(k) for k in ("fast", "mixed")}
    pair = lambda f: " / ".join(f"{distance(f(k), base[k]):.2f}" for k in base)
    t = 8 ** 8 * exp(-8) / factorial(8)
    uniform = post_dated(delay())
    print("Proposition T")
    print(f"  8^8 e^-8 / 8! = {t:.4f}; two windows, 1 - (1 - that)^2 = {1 - (1 - t) ** 2:.3f}")
    print(f"  lag >= 19 after a uniform delay: {uniform[19:].sum():.3f}; at least once in 20: {1 - (1 - uniform[19:].sum()) ** 20:.2f}")
    print("distance of the lag from a prompt payment's, fast signers / mixed signers")
    print(f"  the two prompt populations are {distance(base['fast'], base['mixed']):.2f} apart")
    print(f"  post-dated, after a delay      {pair(lambda k: uniform)}")
    print(f"  post-dated, no delay           {pair(lambda k: point(11))}")
    for when in ("built after the delay", "no delay", "built before the delay"):
        for phase, name in ((0, "on other notes (tip h0 + 10)"), (7, "on the same notes (tip h0 + 17)")):
            print(f"  retry {name:32} {when:24} {pair(lambda k: retry(k, phase, when))}")
    print("joint payments, for 2, 4, 8 and 16 parties")
    for ahead, send, name in ((16, "beside", "anchor h0 + 16, delay beside the handover"),
                              (16, "after", "anchor h0 + 16, delay and handover in turn"),
                              (16, "every", "anchor h0 + 16, every party delays"),
                              (0, "none", "anchor h0, no delay"),
                              (0, "beside", "anchor h0, delay beside the handover")):
        print(f"  {name}")
        for mean in (4, 30, 120):
            print(f"    answers in {mean:3} s   " + "    ".join(pair(lambda k: joint(k, n, mean, ahead, send)) for n in (2, 4, 8, 16)))
    print("prompt payments whose signing ends at tip h + 19 or later, so that Release needs the user")
    for s in (30, 120, 300, 600):
        print(f"  signing in {s:3} s: {100 * add(point(10), PHASE, blocks_in(np.full(1, float(s))))[19:].sum():.0f}%")
    check()


def check():
    """Simulated chain: block i arrives at time[i], and heights that are 2 modulo 8 open a window."""
    time = np.cumsum(rng.exponential(SPACING, 4_000_000))
    tip = lambda x: np.searchsorted(time, x, side="right") - 1
    law = lambda lag: np.bincount(lag, minlength=TOP)[:TOP] / len(lag)
    ask = rng.uniform(time[100], time[-400], 2_000_000)
    h0 = 8 * ((tip(ask) - 10) // 8)
    base = law(tip(ask + 2) + 1 - h0)
    h = 8 * rng.integers(20, len(time) // 8 - 50, len(ask))
    wait = rng.uniform(0, DELAY, len(ask))
    print("check on simulated block times, fast signers")
    print(f"  post-dated, after a delay: {distance(law(tip(time[h + 10] + wait) + 1 - h), base):.3f}")
    for n in (2, 16):
        answer = lambda: rng.exponential(30, (len(ask), n - 1)).max(axis=1)
        hj = h0 + 16
        start = np.maximum(time[hj + 10], ask + answer() + answer() + answer() + 2)
        lag = tip(start + np.maximum(wait, answer())) + 1 - hj
        print(f"  joint, {n} parties, answers in 30 s, delay beside the handover: {distance(law(lag), base):.3f}")
    # an observer of window lengths accepts "post-dated" when the offset exceeds the window or the earlier window is long
    window = lambda a: time[a + 8] - time[a]
    late = (wait > window(h + 10)).mean()
    print(f"  a uniform delay outlasts its window with probability {late:.3f}")
    bins = np.arange(0, 4000, 25.0)
    biased, plain = np.histogram(window(h0 + 10), bins)[0] / len(ask), np.histogram(window(h + 10), bins)[0] / len(ask)
    print(f"  window of a request at a uniform time, against a window fixed in advance: {distance(biased, plain):.3f}")


if __name__ == "__main__":
    main()
