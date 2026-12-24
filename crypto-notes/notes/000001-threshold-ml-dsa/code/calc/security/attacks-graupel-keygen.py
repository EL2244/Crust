"""Graupel's key generation with one check or rule dropped, and its limit beside N - T + 1 cheaters.

Run: python3 attacks-graupel-keygen.py   (about three minutes on four cores)
Parties: those of _graupel_keygen.py. The coordinator acts with the cheaters that a line names.
  1. The false row. A cheater adds a multiple of q_3 q_4 q_5 to the gamma row, which moves the Gamma_0 that signing
     reads by five of the 32 ranges. It projects its true errors alone. The gain is a stored and marked table on which
     attempts sign that the true test rejects.
  2. False replies of the coordinator alone: single values, and a move of Gamma_0 with row and projection mended.
  3. The tie on two primes. Cheaters draw no mask for K3. One adds q_0 q_1 / 2^24 to its part of Gamma_0, and takes
     q_0 q_1 off the value that it projects for the tie.
  4. Masks of the claims on shares are lowered like the others.
  5. Cheaters list values that fit a false share.
"""
from fractions import Fraction
from multiprocessing import Pool

from _graupel_keygen import *

SHIFT, LOW, HIGH = -5 * P4 // 32, QS[0] * QS[1] * QS[2], QS[3] * QS[4] * QS[5]
EXCESS = HIGH * round(Fraction(Q * SHIFT, P4 * HIGH))


def reduced(basis):
    """The integral LLL algorithm on independent rows."""
    b = [[int(x) for x in r] for r in basis]
    n, dot = len(b), lambda x, y: sum(u * v for u, v in zip(x, y))
    d, lam, k, top_ = [1] + [0] * n, [[0] * n for _ in range(n)], 0, -1

    def cut(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q_ = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [u - q_ * v for u, v in zip(b[k], b[l])]
            lam[k][l] -= q_ * d[l + 1]
            for i in range(l):
                lam[k][i] -= q_ * lam[l][i]
    while k < n:
        if k > top_:
            top_ = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        if k:
            cut(k, k - 1)
            if 4 * d[k + 1] * d[k - 1] < 3 * d[k]**2 - 4 * lam[k][k - 1]**2:
                b[k], b[k - 1] = b[k - 1], b[k]
                for j in range(k - 1):
                    lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
                m = lam[k][k - 1]
                new = (d[k - 1] * d[k + 1] + m * m) // d[k]
                for i in range(k + 1, top_ + 1):
                    t = lam[i][k]
                    lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                    lam[i][k - 1] = (new * t + m * lam[i][k]) // d[k + 1]
                d[k], k = new, max(k - 1, 1)
                continue
            for l in range(k - 2, -1, -1):
                cut(k, l)
        k += 1
    return b


def fitted(public, coin, places=16):
    """A short change of the tie's projection that cancels the false row in the 15 claims at q_0, q_1 and q_2, if the
    claims read this coin. The five claims of each prime are joined into five equations modulo the product."""
    Pi, lift = public.projection(coin), [LOW // p * pow(LOW // p, -1, p) for p in QS[:3]]
    rows = [[0] * (places + 1) for _ in range(5)]
    for c in range(15):
        (alpha, beta), p = public.draws(coin, c, 3), PRIME[c]
        line = [alpha[TIE] * int(x) % p for x in beta[:places]] + [alpha[6] * int(beta @ Pi[:, 0]) * EXCESS % p]
        rows[c % 5] = [(x + lift[c // 5] * y) % LOW for x, y in zip(rows[c % 5], line)]
    for c in range(5):
        rows[c] = [x * pow(rows[c][c], -1, LOW) % LOW for x in rows[c]]
        rows = [r if n == c else [(x - r[c] * y) % LOW for x, y in zip(r, rows[c])] for n, r in enumerate(rows)]
    unit, weight = lambda n, size: [int(t == n) for t in range(size)], 2**26
    basis = [[LOW * x for x in unit(c, places)] + [0] for c in range(5)]
    basis += [[-r[t] % LOW for r in rows] + unit(t - 5, places - 5) + [0] for t in range(5, places)]
    basis += [[r[places] for r in rows] + [0] * (places - 5) + [weight]]
    short = next(r for r in reduced(basis) if abs(r[-1]) == weight)
    return np.array([x * short[-1] // weight for x in short[:-1]] + [0] * (512 - places), dtype=object)


class FalseRow(Maker):
    fits = False

    def round24(self, tags=None):
        sent = super().round24(tags)
        sent["rows"][24][:, 0, 0] = (sent["rows"][24][:, 0, 0] + rns([EXCESS])[:, 0]) % MODS[:, 0, 0]
        return sent

    def projections(self, Pi):
        out = super().projections(Pi)
        if self.fits:
            self.change = fitted(self.pub, self.omega[2])
            out[TIE] = out[TIE] + self.change
        return out


class Fitter(FalseRow):
    fits = True


def false_row(kind, drop, mend_sums=False):
    engine = Engine(2, 3, "false row")
    parties = {i: engine.party(i, kind if i == 1 else None, drop=drop) for i in (1, 2, 3)}

    def mend(number, back):
        """The coordinator moves the digit sums of round 28 until they meet the public totals."""
        if number == 28 and mend_sums:
            me, sums = parties[1], back[1]["sum"].copy()
            for c, total in enumerate(engine.public.totals(me.claims, me.pr, me.rows, me.t)):
                at = slice(START[c], START[c + 1])
                sums[at] = (sums[at] + balanced(total - joined(centred(sums[at], PM), PRIME[c]), PRIME[c])) % PM
            for reply in back.values():
                reply["sum"] = sums

    stop = outcome(parties, on_replies=mend)
    if stop:
        return False, f"the run stops at {stop}"
    S, co, gamma = signers(engine, parties, [2, 3])
    rejected = signed = 0
    for batch in range(3):
        prepare(co, S, 2)
        blocks = S[2].b["block"]
        v, sent = session(co, S, range(14), b"a message")
        for j in v:
            if not block.accepts((v[j] + SHIFT) % P4, blocks[j // 7]["attempts"][j % 7]["cell"]):
                rejected += 1
                signed += bool((sig := co.finish(j, sent)) and stock_accepts(parties[2].stored["pk"], b"a message", sig))
    moved = int(gamma[0]) - int(W[0] * int(engine.secret["a"][0]) >> 24)  # against the centre that the key gives
    how = f", change of norm 2^{math.log2(math.hypot(*parties[1].change)):.1f}" if kind.fits else ""
    return signed > 0 and abs(moved - SHIFT) < 100, f"{signed} of {rejected} attempts that the true test rejects sign{how}"


dropped = lambda *rules: "dropped: " + "; ".join(KG_RULES[r] for r in rules) if rules else "all rules"
print("1. a false gamma row is stored and marked, 2 of 3, 6 components, uploader 1 corrupt")
for kind, text, play in (
        ("control", "", (FalseRow, [])), ("play", "", (FalseRow, ["K4"])),
        ("control", "; the coordinator mends the digit sums", (FalseRow, [], True)),
        ("play", "; the coordinator mends the digit sums", (FalseRow, ["K6"], True)),
        ("control", "; the cheater fits the tie's projection to claims on the second coin", (Fitter, [])),
        ("play", "; the cheater fits the tie's projection to claims on the second coin", (Fitter, ["claims coin"]))):
    got, how = false_row(*play)
    report(kind, f"{dropped(*play[1])}{text} ({how})", got)


def changed(back, field, change):
    for reply in back.values():
        reply[field] = change(copy.deepcopy(reply[field]))


def moved_gamma(engine, party):
    return int(engine.loaded(party.stored)[1][0]) - int(W[0] * int(engine.secret["a"][0]) >> 24)


def single(number, place):
    engine = Engine(2, 3, "false reply")
    move = lambda x: (x + (np.arange(len(x)) == place)) % PM
    return outcome({i: engine.party(i) for i in (1, 2, 3)}, on_replies=lambda at, back: at == number and changed(back, "sum", move)) or "the store"


def mended(k, drop):
    engine = Engine(2, 3, "false reply")
    parties, place = {i: engine.party(i, drop=drop) for i in (1, 2, 3)}, engine.layout["Gamma"].start

    def row(rows):
        rows[24][:, 0, 0] = (rows[24][:, 0, 0] + rns([k * ((2 * Q + P4) // (2 * P4))])[:, 0]) % MODS[:, 0, 0]
        return rows

    def tie(pr):
        pr[TIE] += k * 2**24 * engine.public.projection(parties[1].omega[2])[:, 0].astype(np.int64)
        assert np.abs(pr[TIE]).max() < 2**38  # the sum of two projections has 39 bits
        return pr

    moves = {23: ("sum", lambda x: (x - k * (np.arange(len(x)) == place)) % PM), 24: ("rows", row), 26: ("pr", tie)}
    stop = outcome(parties, on_replies=lambda at, back: at in moves and changed(back, *moves[at]))
    return stop is None and abs(moved_gamma(engine, parties[1]) - k) < 20, f"the run ends at {stop or 'the store'}"


print("2. false replies, 2 of 3, 6 components, nobody corrupt")
L = Layout(Ring(6))
print("   the first value of a range of o or d moved by 1, all rules, ends at:",
      ", ".join(f"{name} {single(23, L[name].start)}" for name in ("sk", "ok", "g", "gok", "s", "a", "m", "m2", "m3", "n", "Gamma")),
      f"and the last value of n at {single(23, L['n'].stop - 1)}")
ends = [single(*at) for at in ((23, L.size), (25, 0), (27, 0), (29, 0))]
report("control", f"all rules, one of the four coins moved by 1 (the runs end at {', '.join(ends)}); a run stores", "the store" in ends)
assert mended(400, [])[0]
print(f"   the proof allows Gamma a drift of 2^13.5 sqrt(T/128) = {2**13.5 / 8:.0f}; under all rules a move of Gamma_0 by 400 is stored, and at 600 {mended(600, [])[1]}")
for kind, k, drop in (("control", 14000, []), ("play", 14000, ["K1"])):
    got, how = mended(k, drop)
    report(kind, f"{dropped(*drop)}; Gamma_0 moved by {k} is stored ({how})", got)

WRAP = round(Fraction(QS[0] * QS[1], 2**24))


class Quiet(Maker):
    def draw(self, stream):
        super().draw(stream)
        self.own[self.pub.L["m3"]] = 0
        self.own[self.pub.L["Gamma"].start] += WRAP * (self.i == 1)

    def tie(self, gamma, a):
        out = super().tie(gamma, a)
        out[0] -= QS[0] * QS[1] * (self.i == 1 and gamma[0] == self.own[self.pub.L["Gamma"].start])
        return out


def wrapped(T, cheaters, drop, trial):
    engine = Engine(T, T, f"tie {T} {trial}", 1)
    parties = {i: engine.party(i, Quiet if i <= cheaters else None, drop=drop) for i in range(1, T + 1)}
    stop = outcome(parties)
    return stop or ("stored" if abs(moved_gamma(engine, parties[T]) - WRAP) < 100 else "stored, not moved")


print(f"3. Gamma_0 moved by 2^{math.log2(WRAP):.1f} is stored and marked, T of T, 1 component")
TWO, ends = ["three primes"], {}
with Pool(4) as pool:
    for T, cheaters, drop, runs in ([(T, T - 1, TWO, 20) for T in (6, 7, 8, 9, 17)] + [(T, 1, TWO, 6) for T in (17, 25, 32)]
                                    + [(T, T - 1, [], 20) for T in (9, 17)] + [(32, 1, [], 6)]):
        end = ends[T, cheaters, bool(drop)] = pool.starmap(wrapped, [(T, cheaters, drop, n) for n in range(runs)])
        print(f"   T = {T}, cheaters {cheaters}, {'two' if drop else 'three'} primes:", ", ".join(f"{x} {end.count(x)}" for x in sorted(set(end))))
report("play", f"{dropped(*TWO)}; each run stores at T = 9 and 17 with T - 1 cheaters, and at T = 32 with one",
       set(ends[9, 8, True] + ends[17, 16, True] + ends[32, 1, True]) == {"stored"})
report("control", f"{dropped(*TWO)}; a run stores at T = 6", "stored" in ends[6, 5, True])
report("control", "all rules; one of these runs stores", "stored" in ends[9, 8, False] + ends[17, 16, False] + ends[32, 1, False])
SCALE, COVERED = 2**35.877, 6.117467e-5  # L, and the bound on theta_Gamma in Theorem 3 of proofs/graupel.md
print(f"   the move gives theta_Gamma = {WRAP / SCALE:.4f}, which is {WRAP / SCALE / COVERED:.0f} times the bound of the rejection theorem")

print("4. the joined digit sums of claims on shares are <beta, ok> modulo their primes, 2 of 3, 60 components, nobody corrupt")
for kind, drop in (("play", ["plain masks"]), ("control", [])):
    engine = Engine(2, 3, "lowered", 60)
    parties = {i: engine.party(i, drop=drop) for i in (1, 2, 3)}
    log = run(parties)
    J, ok = centred(log[28][1][3]["sum"], PM), engine.secret["ok"].ravel()
    exact = sum(joined(J[START[c]:START[c + 1]], PRIME[c]) == int(parties[3].claims[c][3] @ ok) % PRIME[c] for c in range(ON_SHARES, len(CLAIMS)))
    report(kind, f"{dropped(*drop)} ({exact} of 60 equations hold, on {ok.size} unknowns)", exact == 60 if drop else exact)


class Lister(Maker):
    def round30(self, reply):
        self.listed = reply["listed"][self.i]
        return super().round30(reply)


def false_share(T, N, cheaters, drop=()):
    """Party 2 is honest, and the point of uploader 3 travels to it."""
    engine = Engine(T, N, "false share", 1)
    parties = {i: engine.party(i, Lister if i in cheaters else None, drop=drop) for i in range(1, N + 1)}
    honest = [i for i in parties if i not in cheaters]

    def shift(number, back):
        if number == 24:
            back[2]["points"][3] = (back[2]["points"][3] + np.arange(back[2]["points"][3].shape[1])) % MODS[:, 0]

    def fit(number, sent):
        if number == 29:
            points = {0: parties[cheaters[0]].at_zero(), **{i: sent[i]["listed"] for i in honest[:T - 1]}}
            for i in cheaters:
                sent[i]["listed"] = np.array([sum(w * int(points[a][k]) for w, a in zip(weights_at(list(points), i, p), points)) % p
                                              for k, p in enumerate(PRIME[ON_SHARES:])])

    stop = outcome(parties, on_sent=fit, on_replies=shift)
    if stop:
        return False, f"the run stops at {stop}"
    opens = lambda S: all((sum(w * parties[i].ok[k] % p for w, i in zip(weights_at(S, 0, p), S)) % p == engine.secret["ok"].ravel() % p).all()
                          for k, p in enumerate(QS[:6]))
    turns = [[(i + k) % N + 1 for k in range(T)] for i in range(N)]
    with_two, others = [opens(S) for S in turns if 2 in S], [opens(S) for S in turns if 2 not in S]
    return (parties[2].mark and not any(with_two) and all(others),
            f"sets of T neighbours that give the opening key: {sum(with_two)} of {len(with_two)} with party 2, {sum(others)} of {len(others)} without")


print("5. honest party 2 marks a false share, 1 component; the coordinator shifts a point that travels to it, and cheaters fit their lists")
for kind, T, N, cheaters, drop in (("play", 3, 4, [1, 4], []), ("control", 3, 4, [1], []), ("play", 3, 4, [1], ["K5"]),
                                   ("play", 17, 25, list(range(17, 26)), []), ("control", 17, 25, list(range(18, 26)), [])):
    got, how = false_share(T, N, cheaters, drop)
    report(kind, f"{T} of {N}, cheaters {len(cheaters)}, {dropped(*drop)} ({how})", got)
