"""Numbers for proofs/atlas-estimates.md: what a test on local pieces can save when keys are renewed.

Run:  python3 renewed-keys.py              prints the figures and checks them
      python3 renewed-keys.py --controls   changes one input of each figure; each check must then fail

Nilas: a session with its failures and with no new key (code/calc/short-keys/rows.out over the rates of ideas/test-skipped/nilas.md),
a new key and the signatures per key (ideas/test-skipped/nilas.md, ideas/test-skipped/nilas-root.md). Prices of roots: ideas/test-skipped/nilas-root.md and ideas/test-opened/nunatak-ot.md.
A partial test on Nilas's own key: the model of code/calc/rime/partial.py, at the widths of specs/nilas.md, Table 1.
A full test on stock pieces, priced kindly: T of T sign; each attempt sends a commitment as in Nilas (112 bytes and w
rounded to some bits), and only the last one sends a response; second parts and rounding share a deviation of 24,500, the
room under heavy steering, where Nilas takes 11,800; a response of b bits holds a first part of deviation 2^(b-1) / 10, as
in Nilas, up to 124,000 in all; no attempt fails at the verifier. The test is the plain cut. On a pass its density lies under
that of the simulator, which passes with chance g, so a refusal loses at most log2((1 - p) / (1 - g)) bits, and a key retires
when these add up to 1.5 bits. Only attempts that all others pass are charged. The script takes the best bits and life.
No test in the same room: Nilas's key and posterior widths, its budget at these nonce widths, and a life of n - 4 sqrt(n) for
n = budget / 49, which lies just under the lives of short-keys/lives.out.
Committees on a key of exactly 17 signers: f + 1 disjoint committees, whose members split the sending and add a tag of 32 bytes
for each other signer in each attempt (ideas/test-split/committee-signers.md). With no test a member tags its view for its own committee.
Beyond three corrupt a committee has f members or fewer, so it commits as a signer of Nilas does. An attempt then takes 112
bytes and a tag on the view to each fellow member, and a signature takes one tag of approval to each other holder. Committees
differ in size, so these rows are means over keys on which the roles change. With helpers, T committees among 2T - 1 holders
bear T - 1 corrupt. Nilas in turns: a key has as many makers as there would be committees, and they answer on the same tags.
The lasting form is the count of security/committee-costs.py on its row for two committees.
A test on the sum alone: given z, the f known pieces of T equal ones still read the shift.
"""
from functools import lru_cache
from math import ceil, erfc, exp, log1p, log, sqrt

from _plain_cut import CONTROLS, check, close, cut_attempts

Q, TAU, NEW_KEY, STOCK, ROOM, TAG = 8380417, 49, 7837, 20 / 3, 24500, 32
SESSION, LIFE = {2: 4722, 3: 4733, 5: 4927, 7: 5119, 9: 5119, 17: 5144}, {2: 4470, 3: 4470, 5: 4470, 7: 4470, 9: 4470, 17: 2220}
MOULIN, FRESH = 3_440_000, 11_808_000  # unaided Moulin at 17 of 25: a later signature, and a new key on a fresh batch
SIZES = (2, 3, 5, 9, 17)

share = lambda key, served: key / served / (SESSION[17] + key / served)
day = 720 if CONTROLS else 1440
vouched, rooted, fresh = share(NEW_KEY, 200 if CONTROLS else LIFE[17]), share(NEW_KEY + MOULIN, day), share(FRESH, day)
outages = share(NEW_KEY, 1 / (1 - exp(-0.34 if CONTROLS else -0.17)))
print(f"share of new keys in the bytes at 17 of 25: {100 * vouched:.2f}% under vouches at the full life, {100 * outages:.0f}% under "
      f"outages; unaided Moulin as root, keys of a day: {100 * rooted:.0f}%, or {100 * fresh:.0f}% on a fresh batch")
check("0.07% under vouches, and 19% under outages", (round(100 * vouched, 2), round(100 * outages)) == (0.07, 19))
check("32% under unaided Moulin, and 61% on a fresh batch", (round(100 * rooted), round(100 * fresh)) == (32, 61))

longer = 4 if CONTROLS else 2
partial = cut_attempts(3, sqrt((1 - 1 / longer) * TAU * (1280 * 26**2 / 12945**2 + 1536 * 7.5**2 / 3602**2)), 2.0**-10 / (longer * LIFE[3]))
print(f"a life {longer} times as long: the test hides {100 * sqrt(1 - 1 / longer):.0f}% of the shift, in {partial:.2g} attempts at T = 3")
check("to double a life the test hides 71% of the shift", round(100 * sqrt(1 - 1 / longer)) == 71)
check("that takes over 1,000 attempts at T = 3 on Nilas's key", 1000 < partial < 1300)

tail = lambda x: erfc(x / sqrt(2)) / 2


@lru_cache(None)
def attempts(t, shift, life, bits=1.5):
    """Mean attempts for a signature at the loosest cut that loses at most these bits over the life of the key."""
    def at(k):
        g = exp(-k * shift - shift * shift / 2)
        clipped = g * tail(k) - tail(k + shift)
        p = g - clipped
        return p**-t, life / p * (1 - p) * log1p(clipped / (1 - g)) / log(2)
    low, high = -shift / 2, 9.0  # the simulator's rate g is under 1 from -shift / 2 on
    for _ in range(40):
        middle = (low + high) / 2
        low, high = (middle, high) if at(middle)[1] > bits else (low, middle)
    return at(high)[0]


def formats(t):
    for bits_w in range(7, 13):
        second = ROOM**2 / t - (Q / 2**bits_w) ** 2 / 12
        for bits_z in range(14, 21):
            if second > 0:
                yield bits_w, bits_z, min(2 ** (bits_z - 1) / 10, 124000 / sqrt(t)) ** 2, second


def tested(t, key, holders=1, fixed=112):
    """The least bytes per signature over formats and lives, with attempts, bits of w, bits of z and log2 of the life."""
    rows = []
    for bits_w, bits_z, first, second in formats(t):
        shift = sqrt(TAU * STOCK * (1280 / first + 1536 / second)) * (0.1 if CONTROLS else 1)
        for log_life in range(25) if shift < 1 else ():
            tries = attempts(t, round(shift, 6), 2**log_life)
            rows.append((tries * (fixed + 192 * bits_w / holders) + 160 * bits_z / holders + key / 2**log_life, tries, bits_w, bits_z, log_life))
    return min(rows)


def life_of(budget):
    return budget / TAU - 4 * sqrt(budget / TAU) if budget > 16 * TAU else 0


def untested(t, key, holders=1, fixed=112):
    rows = []
    for bits_w, bits_z, first, second in formats(t):
        for s1 in (90.5, 60, 45, 38, 32):
            for s2 in (65.3, 40.5, 28.6):
                life = life_of(min((first - TAU * s1**2) * (1 / 26**2 - 1 / s1**2), (second - TAU * s2**2) * (1 / 7.5**2 - 1 / s2**2)))
                if life >= 1:
                    rows.append((fixed + (192 * bits_w + 160 * bits_z) / holders + key / life * (30 if CONTROLS else 1), bits_w, bits_z, round(life)))
    return min(rows)


lives = [life_of(b * (2 if CONTROLS else 1)) for b in (227400, 115500, 13600)]
print("lives by the rule for Nilas's budgets at T = 3, 17 and 128: " + ", ".join(f"{x:.0f}" for x in lives))
check("the rule lies within 11% under 4,470, 2,230 and 235", all(0.89 < x / y < 1 for x, y in zip(lives, (4470, 2230, 235))))

table = {}
for name, key in (("vouches", NEW_KEY), ("root at 3.4 MB", NEW_KEY + MOULIN)):
    for t in SIZES:
        best, nilas, plain = tested(t, key), SESSION[t] + key / (20 if CONTROLS else LIFE[t]), untested(t, key)
        table[name, t] = [float(f"{x / 1e3:.2g}") for x in (best[0], nilas, plain[0])]
        print(f"{name}, T = {t}: tested {best[0] / 1e3:.2f} kB ({best[1]:.2f} attempts, w {best[2]} bits, z {best[3]} bits, life 2^{best[4]}), "
              f"Nilas {nilas / 1e3:.2f} kB, no test {plain[0] / 1e3:.2f} kB (w {plain[1]} bits, z {plain[2]} bits, life {plain[3]})")
column = lambda name, j: [table[name, t][j] for t in SIZES]
check("tested: 4.8, 5.0, 5.5, 6.5, 9.4 and 5.4, 6.2, 8.3, 17, 60 kB",
      column("vouches", 0) + column("root at 3.4 MB", 0) == [4.8, 5.0, 5.5, 6.5, 9.4, 5.4, 6.2, 8.3, 17, 60])
check("Nilas: 4.7, 4.7, 4.9, 5.1, 5.1 and 5.5, 5.5, 5.7, 5.9, 6.7 kB",
      column("vouches", 1) + column("root at 3.4 MB", 1) == [4.7, 4.7, 4.9, 5.1, 5.1, 5.5, 5.5, 5.7, 5.9, 6.7])
check("no test: 4.2, 4.2, 4.2, 4.4, 4.4 and 4.9, 4.9, 5.0, 5.1, 5.4 kB",
      column("vouches", 2) + column("root at 3.4 MB", 2) == [4.2, 4.2, 4.2, 4.4, 4.4, 4.9, 4.9, 5.0, 5.1, 5.4])

dear = {}
for t, root in ((5, 48e6), (7, 75e6)):
    issuer = SESSION[t] + (NEW_KEY + SESSION[t]) / LIFE[t] + (NEW_KEY + root) / LIFE[t] ** (1 if CONTROLS else 2)
    dear[t] = [float(f"{x / 1e3:.2g}") for x in (tested(t, NEW_KEY + root)[0], SESSION[t] + (NEW_KEY + root) / LIFE[t], untested(t, NEW_KEY + root)[0], issuer)]
    print(f"Nunatak on oblivious transfer as root, T = {t}: tested, Nilas, no test, Nilas under an issuer: {dear[t]} kB")
check("at T = 5: 9.8, 16, 6.4 and 4.9 kB; at T = 7: 17, 22, 7.9 and 5.1", dear == {5: [9.8, 16, 6.4, 4.9], 7: [17, 22, 7.9, 5.1]})

m, k, fail = (1.614, 5, 0.106)
lasting = lambda holders: (((1920 + TAG) * k + (3200 + TAG) * k / m) / holders + ceil(k / 8) + 16 * TAG) / (1 - fail)
print(f"lasting committees beside one corrupt: {lasting(4) / 1e3:.1f} kB at 17 of 25, {lasting(4 if CONTROLS else 8) / 1e3:.1f} kB at 17 of 17")
check("3.3 kB at 17 of 17, by the count that gives the note's 6 kB at 17 of 25", round(lasting(4 if CONTROLS else 8) / 1e3, 1) == 3.3 and round(lasting(4) / 1e3) == 6)
committees = {}
for f in range(1, 4):
    holders = 17 // (f + 1)
    committees[f] = [round(x[0] / 1e3, 1) for x in (tested(f + 1, NEW_KEY, holders, 16 * TAG), untested(f + 1, NEW_KEY, holders, 112 + TAG * (holders - 1)))]
    print(f"renewed committees, {f} corrupt of 17, {holders} holders: tested and with no test {committees[f]} kB")
check("tested committees: 1.2, 1.7 and 2.0 kB beside one to three corrupt", [committees[f][0] for f in (1, 2, 3)] == [1.2, 1.7, 2.0])
check("with no test: 0.9 to 1.3 kB beside one to three", [committees[f][1] for f in (1, 2, 3)] == [0.9, 1.1, 1.3])


def nilas_of(t, key=NEW_KEY, served=None):
    """A signer of Nilas on the first row of its table that serves t signers."""
    row = min(x for x in (3, 5, 9, 17) if x >= t)
    return SESSION[row] + key / (20 if CONTROLS else served or LIFE[row])


def committed(count, parties, key=NEW_KEY):
    """kB in the mean over keys: tested committees, the same with no test, and Nilas in turns on the same tags of approval."""
    holders, approval = parties / count, (parties - 1) * TAG
    each = 112 + TAG * (ceil(holders) - 1)
    return [x / 1e3 for x in (tested(count, key, holders, each)[0] + approval, untested(count, key, holders, each + approval)[0],
                              nilas_of(count, key) / holders + approval)]


tenths = lambda values: [round(x, 1) for x in values]
majority = {f: committed(f + 1, 17) for f in range(4, 9)}
for f, row in majority.items():
    print(f"committees that commit, {f} corrupt of 17: tested {row[0]:.2f}, no test {row[1]:.2f}, Nilas in turns {row[2]:.2f} kB")
check("2.5 to 4.3 kB beside four to eight corrupt of 17", tenths(majority[f][0] for f in majority) == [2.5, 2.9, 3.3, 3.8, 4.3])
check("2.0 to 3.0 kB with no test", tenths(majority[f][1] for f in (4, 8)) == [2.0, 3.0] and all(b < a for a, b, _ in majority.values()))

helped = {t: committed(t, 2 * t - 1) + [nilas_of(t) / 1e3] for t in range(3, 18)}
for t, row in helped.items():
    print(f"helped, {t} of {2 * t - 1}: tested {row[0]:.2f}, no test {row[1]:.2f}, Nilas in turns {row[2]:.2f}, a signer of Nilas {row[3]:.2f} kB")
shown = lambda j: tenths(helped[t][j] for t in (3, 5, 9, 13, 17))
check("tested: 3.3, 3.5, 4.3, 5.2 and 6.6 kB at 3 of 5, 5 of 9, 9 of 17, 13 of 25 and 17 of 33", shown(0) == [3.3, 3.5, 4.3, 5.2, 6.6])
check("no test: 2.8, 2.7, 3.0, 3.2 and 3.4 kB", shown(1) == [2.8, 2.7, 3.0, 3.2, 3.4])
check("Nilas in turns: 3.0, 3.0, 3.2, 3.4 and 3.7 kB", shown(2) == [3.0, 3.0, 3.2, 3.4, 3.7])
check("a signer of Nilas: 4.7, 4.9, 5.1, 5.1 and 5.1 kB", shown(3) == [4.7, 4.9, 5.1, 5.1, 5.1])
under = [t for t, row in helped.items() if row[0] < row[3]]
print(f"tested committees lie under a signer of Nilas at T = {under[0]} to {under[-1]}")
check("under a signer of Nilas up to 12 signers, and 1% above it at 13", under == list(range(3, 13)) and round(100 * (helped[13][0] / helped[13][3] - 1)) == 1)
retuned = [t for t, row in helped.items() if row[0] < untested(t, NEW_KEY)[0] / 1e3]
print(f"and under its session retuned to the same room at T = {retuned[0]} to {retuned[-1]}")
check("under the retuned session up to nine signers", retuned == list(range(3, 10)))
served = [2 ** tested(t, NEW_KEY, (2 * t - 1) / t, 112 + TAG)[4] for t in (3, 13)]
print(f"a tested key serves {served[0]} signatures at 3 of 5 and {served[1]} at 13 of 25")
check("64 and 16 signatures", served == [64, 16])
lean = {t: (tested(t, NEW_KEY * t / (2 * t - 1) + (2 * t - 1) * TAG, (2 * t - 1) / t, 112 + TAG)[0] + t * TAG) / 1e3 for t in (13, 14, 15)}
print("one tag for each committee, and new keys shared too: " + ", ".join(f"{x:.2f} kB at T = {t}" for t, x in lean.items()))
check("4.7 kB at 13 of 25, and the crossing between 14 and 15 signers", round(lean[13], 1) == 4.7 and lean[14] < helped[14][3] < lean[15])
alone = tenths((tested(t, NEW_KEY)[0] + (2 * t - 2) * TAG) / 1e3 for t in (3, 13))
print(f"the holder that is alone in its committee: {alone[0]} kB at 3 of 5, {alone[1]} kB at 13 of 25")
check("5.1 and 8.5 kB", alone == [5.1, 8.5])
roots = [(committed(t, 2 * t - 1, NEW_KEY + root)[0], nilas_of(t, NEW_KEY + root, 1440) / 1e3) for t, root in ((3, 267_000), (13, 1_370_000))]
print(f"under a root, tested committees and a signer of Nilas on keys of a day: Rime at 3 of 5, {roots[0][0]:.2f} and {roots[0][1]:.2f} kB; "
      f"helped Moulin at 13 of 25, {roots[1][0]:.1f} and {roots[1][1]:.2f} kB")
check("3.8 against 4.9 kB under Rime, and 17 against 6.1 under helped Moulin",
      tenths(roots[0]) == [3.8, 4.9] and (round(roots[1][0]), round(roots[1][1], 1)) == (17, 6.1))

known = lambda t, f: (1 / (1 - f / t), (f / t) ** 2 / ((f / t) * (1 - f / t)))  # information with no test, and given z
f = 4 if CONTROLS else 8
print(f"a test on the sum lengthens a life by at most {known(17, f)[0] / known(17, f)[1]:.3f} at f = {f}")
check("17 / 8 beside 8 of 17 makers", abs(known(17, f)[0] / known(17, f)[1] - 17 / 8) < 1e-9)
t, b, p = 17, 0.0294, 0.9 if CONTROLS else 0.5
floor = 0.047 / (1 + 16 * (1 + log(2 / p)) / (t * b * b)) / (t * b * b / 4)
print(f"Theorem 1 of local-nonce-sharing.md at T = {t}, p = {p}: 1/{1 / floor:.0f} of T b^2 / 4")
check("about a two-hundredth", 195 < 1 / floor < 210)
close()
