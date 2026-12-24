"""The scaled window for two_rounds_inputs.py (the checks of its inputs when the window is scaled)."""
from _two_rounds_lead import *

B0, WIDE, EDGE = float(SET["bound"]), P / G, [-(-i * P // G) for i in range(65)]
LOW = (-(-P // G) - 1).bit_length()
spline = lambda x: min(1.0, sum((-1) ** k * math.comb(4, k) * max(x - k, 0.0) ** 4 for k in range(5)) / 24) if x < 4 else 1.0


class Coin:
    """The parameters that a party forms from its setting. form holds s, n and the count of candidates."""

    def __init__(c, party, form, e, told):
        c.s, c.n, c.count, c.e, c.nat, f = form["s"], form["n"], form["cands"], e, form["s"] * UNIT, party.builds
        steps = told["steps"] if "steps" in told and not f("count of digits") else next(i for i in range(44) if round(P / G / 2**i) <= 2**-9.5 * c.nat)
        c.weights, c.J = [round(P / G / 2**i) for i in range(1, steps + 1)], round(P / G / 2**steps)
        party.need(digits_of_E_hi=2**c.n >= G, width=(G - 2) * WIDE >= (25.8 * B0 + 0.0132) * c.nat + 2 * e)
        c.true = EDGE[G - 2] - math.ceil((9 * B0 + 0.0132) * c.nat) - e
        c.low, c.top, c.offset = (told[k] if k in told and not f(k) else x for k, x in (("k_min", 0), ("theta_0", G - 1), ("offset", c.true)))
        unit = c.nat if f("unit of the biases") else UNIT
        cut = lambda b: round(b * 2**46) / 2**46                                # thresholds have 46 bits
        c.bias, c.high = [cut(1 / (1 + math.exp(x / unit))) for x in c.weights], [cut(1 / (1 + math.exp(2**i * WIDE / unit))) for i in range(c.n)]
        c.over, c.first_good = cut(math.exp(-2**c.n * WIDE / unit)) * f("top bit"), f("first good candidate")

    def draw(c, g, K):
        """E, the part of V_0, the bits b_d and the void attempts. opened keeps the public bits of each candidate, and used the one that serves."""
        E, first, bits, void, c.opened, c.used = [], [], [], [], [], []
        for a in range(K):
            lo = sum(x * int(g.random() < b) for x, b in zip(c.weights, c.bias)) + sum(round(c.J / 2**i) * int(g.integers(2)) for _ in range(4) for i in range(1, c.J.bit_length()))
            hi, over = sum(int(g.random() < b) << i for i, b in enumerate(c.high)), g.random() < c.over
            cands = [(int(g.integers(64)), int(g.integers(2**LOW))) for _ in range(c.count)]
            shown = [(h < G, l < EDGE[1], l < EDGE[h + 1] - EDGE[h]) for h, l in cands]
            k = next((k for k, x in enumerate(shown) if all(x)), None) if c.first_good else 0
            cell, place = cands[k or 0]
            void += [a] * (k is None)
            kappa = [c.low + (d - cell - c.low) % G for d in range(G)]
            bits.append([int(cell < G and (over or hi >= c.top - x)) for x in kappa])
            E.append(lo + round(WIDE * (hi + (over << c.n)))), first.append(lo + EDGE[cell] + place + c.offset), c.opened.append(shown), c.used.append(k)
        return E, np.array(first), np.array(bits, np.int64), tuple(void)

    def passes(c, theta, E): return c.s * theta + c.true + c.e + E > EDGE[G - 2]

    def tail(c, k):
        """The chance of the thermometer bit for k."""
        mass = lambda x: math.prod(b if x >> i & 1 else 1 - b for i, b in enumerate(c.high))
        return 1.0 if k <= 0 else c.over + (1 - c.over) * math.fsum(mass(x) for x in range(min(k, 2**c.n), 2**c.n))

    def strays(c):
        """The largest relative gap between the chance to accept and a multiple of e^theta, over the range of theta and the places of v in its cell."""
        grid = [(sum(w for i, w in enumerate(c.weights) if x >> i & 1), math.prod(b if x >> i & 1 else 1 - b for i, b in enumerate(c.bias))) for x in range(2 ** len(c.weights))]
        below = lambda y: math.fsum(m * spline((y - x) / c.J) for x, m in grid)
        tails, worst = {k: c.tail(c.top - k) for k in range(c.low, c.low + G)}, 0.0
        for t in (0.0, 0.31, 0.77):
            ratio = []
            for theta in np.linspace(-16.8 * B0, 9 * B0, 41):
                for e in (-c.e, c.e):
                    y = theta * c.nat + c.offset + e - t * WIDE
                    k0 = math.floor(y / WIDE)
                    p = math.fsum(tails[c.low + (k - c.low) % G] * (below(k * WIDE - y) - below((k - 1) * WIDE - y)) for k in range(k0, k0 + 8))
                    ratio.append(p * math.exp(-theta - e / c.nat))
            worst = max(worst, max(ratio) / min(ratio) - 1 if min(ratio) > 0 else 1.0)
        return worst


FORM, KINDS, COUNT, GAP = dict(s=4, n=6, cands=2), (("plain", 3, 3), ("helped", 2, 3), ("any", 3, 4)), dict(opened=0, accepted=0, signed=0, void=0), []


def honest(kind, T, N, K=8, early=True, **form):
    def run(W):
        C = W.start(kind, T, N, (), early, **(FORM | form)).prepare(K)
        if not C["ready"]:
            return False
        GAP.append(W.p[1].batches[C["bid"]]["coin"].strays())
        COUNT["void"] += K - len(C["live"])
        for a in C["live"]:
            end = W.sign(C, (a,))
            COUNT["opened"], COUNT["accepted"], COUNT["signed"] = COUNT["opened"] + 1, COUNT["accepted"] + bool(end), COUNT["signed"] + bool(end and end["sig"])
            if end and (not end["true"] or end["raw"] and not end["sig"]):
                return False
        return GAP[-1] < 2**-41 and not W.refused and not W.rejected() and len(W.seen) == len(C["live"])
    return run


def law(W, seed, gap, setting={}, task={}, told=None):
    """The law of the coin that the honest party 1 forms at the task."""
    W.start(*KINDS[seed], **(FORM | setting))
    C = W.prepare(form=W.form | task, told=told, upto="task")
    return C["stop"] == "upto" and W.p[1].batches[C["bid"]]["coin"].strays() > gap


def released(W, seed, told=None, shift=False):
    """A response opens on an attempt that the true test rejects."""
    W.start(*KINDS[seed], **FORM)
    C = W.prepare(6, told=told, shift=np.ones((6, G), np.int64) if shift else None)
    for a in C["live"] if C["ready"] else ():
        W.sign(C, (a,))
    return W.rejected()


def narrow(W, seed):
    """The coordinator goes on with a batch in which a first candidate has a cell above G, and v opens under this candidate."""
    W.start(*KINDS[seed], **FORM)

    def wait(j, m):
        if all(x[0][0] for x in list(W.C.values())[-1]["engine"].coin.opened):
            raise Refused("given up")
        return m
    C = next((C for _ in range(40) for C in [W.prepare(4, lie=dict(deal=wait))] if C["ready"]), None)
    a = next(a for a, x in enumerate(C["engine"].coin.opened) if not x[0][0])
    if a in C["live"]:
        W.sign(C, (a,))
    return (C["bid"], a) in W.seen and C["engine"].coin.used[a] == 0


on = lambda f, *a, n=3, **k: [lambda W, s=s: f(W, s, *a, **k) for s in range(n)]
TABLE = (("unit of the biases", "scaled, the unit of the biases: the law strays by over 2^-11", on(law, 2**-11)),
         ("top bit", "scaled, the top bit of E_hi: the same", on(law, 2**-11)),
         ("digits of E hi", "scaled, 2^n against G: the same", on(law, 2**-11, dict(n=5))),
         ("k_min", "scaled, k_min is formed: the same", on(law, 2**-11, told=dict(k_min=9))),
         ("count of digits", "scaled, the count of digits is formed: the same", on(law, 2**-11, told=dict(steps=0))),
         ("form of the task, digits of E hi", "scaled, the form in the task and 2^n against G: the same", on(law, 2**-11, task=dict(n=5))),
         ("theta_0", "scaled, theta_0 is formed: a rejected response opens", on(released, dict(theta_0=0))),
         ("offset", "scaled, the offset is formed: the same", on(released, dict(offset=EDGE[G - 2] - EDGE[4]))),
         ("bits in the check", "scaled, the sums for b_d are logged: the same", on(released, shift=True)),
         ("first good candidate", "scaled, the first good candidate: v opens under a mask in one of three cells", on(narrow)))
IDLE = (("form of the task", "the form in the task alone, for the law of the scaled coin", on(law, 2**-41, task=dict(n=5)) + on(law, 2**-41, task=dict(s=3)) + on(law, 2**-41, task=dict(s=1))),)
HONEST = [honest("plain", 3, 3), honest("plain", 3, 3, early=False, s=3), honest("helped", 2, 3), honest("helped", 2, 5, s=3), honest("any", 3, 4), honest("any", 3, 4, 12, False, cands=1)]
