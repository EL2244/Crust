"""The forms with no code in proofs/frazil-levers.md, section 10: parties that take messages, and plays for the rows of Tables 4 and 5.
Labels that start with 6 number the rules of the centred row, which section 7 gives in words.

Run:  python3 frazil_levers_inputs.py   (one to three minutes)

Part 1 signs for a stock verifier. Part 2 plays moves of the coordinator and at most one cheater among five holders, or faults of a profile. Each must fail under all rules and work with the rules of its row dropped.
Then come rules without which no play was found. Part 3 has checks on values, each with a control. Rules that only frazil_forms_inputs.py plays are kept here and are not counted.
"""
import _frazil_levers as L
import frazil_forms_inputs as parent
from _frazil_levers_plays import *

bad, total = [], Counter()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def signs(name, n, **more):
    def run(net):
        st, pools, sets, lists = Store(net, **more), defaultdict(list), set(), Counter()
        W, c = st.W, st.c
        st.data = F.true_file() if W.row0 else None
        for i in range(n):
            S, sig = tuple(sorted(W.rng.choice(W.all if W.by else W.pro["prep"], W.pro["T"], replace=False).tolist())), None
            if i == n // 2:      # a restart spends the stock of this party, and drops its files
                W.p[S[1]].restart()
            at, prep = (S, S) if W.by else (0, W.pro["prep"])
            pool = [a for a in pools[at] if all(W.p[j].held(a) for j in prep)]
            while not sig:
                pool += st.batch(3, 1, 0, S=S)[0] if len(pool) < 3 else []
                R = st.start(pool[:3], S=S)
                assert st.send(R)
                hit = next((i for i in range(3) if c.open(R, i)), None)
                c.close(R) if hit is None else c.show(R, hit)
                used, pool = (pool[:3], pool[3:]) if hit is None else (pool[:hit + 1], pool[hit + 1:])
                [W.p[j].spend(item=x) for j in set(prep) - set(S) for x in used]
                sig = hit is not None and c.finish(R, hit)
                assert sig is not False or hit is None
                lists.update(passed=hit is not None, signed=bool(sig))
            W.K.verifier.verify(sig, R["msg"])
            pools[at] = pool
            sets.add(S)
        total.update({"all": n, "by batch": n * W.by, "centred": n * W.row0, "releases on the centred row": lists["passed"] * W.row0})
        print(f"   {name}: {n} of {n} verify, from {lists['passed']} releases, under {len(sets)} signer sets; refusals: {len(net.refused)}", flush=True)
        return not net.refused
    return run


HONEST = (signs("by batch, 3 of 5, row 3", 16), signs("the same, row 2f", 10, row="2f"), signs("5 of 7, degree 2, row 3", 6, N=7, f=2, T=5, corrupt=(1, 6)), signs("4 of 5, row 2, option (5)", 6, T=4, row="2", opts="1B5"),
          signs("3 of 4, with the values of (A) and terms of 7 bits", 8, N=4, opts="1BA", cut=7), signs("3 of 4 preparers among 5, terms of 10 bits", 6, M=4, opts="A", cut=10),
          signs("a centred row, 3 of 4 preparers among 5", 16, M=4, opts="R"), signs("a centred row by batch, row 2f, terms of 8 bits", 8, opts="1BR", row="2f", cut=8))
P = parent.P
NONE = P(two, dict(S=None, prep=FIVE))
OUT, SPLIT, STEP, NAME = P(two, dict(out=(4, 5))), P(two, dict(prep=FIVE, tell={j: dict(S=OTHER) for j in (4, 5)})), P(late, False), P(late, True)
TABLE = (
    ("long cut", "4.5, the lower end of the cut: a stored key gets no signature from ten releases", P(short_cut)),
    ("a value for each holder", "4.8, a value for each holder: the opened numbers give the nonce", P(opened_x, S0, opts="1BA") + P(opened_x, (1, 2, 3, 4), opts="A", M=4)),
    ("roles in S", "5.2, roles in S: a stored key gets no attempt", P(no_attempt)),
    ("garblers", "5.2, f + 1 garblers in S: an honest run releases a refused response", P(no_garbler)),
    ("size of S", "5.5, T holders: attempts beyond the cap", P(past, 4)),
    ("preparers are S", "5.6, the preparers are S: the same", P(past, 4, True)),
    ("names S", "5.5 and 5.6 on a request with no S: the same", P(past, 4, named=False)),
    ("names S, S of items", "5.5 and 5.6 on a request with no S, with 5.12: s1 from two signer sets", NONE),
    ("no outsider, member of S, S of items", "5.6, 5.13 and 5.12, outsiders: s1 from two signer sets", OUT),
    ("count", "5.7, the count: attempts beyond the cap", P(past)),
    ("share of the cap", "5.7, the share of the cap: the same", P(past)),
    ("S in the name, preparers are S", "5.8 with 5.6: s1 from two signer sets", SPLIT),
    ("all sets", "5.9, sets over all holders: s1 from one response", P(seeds_known)),
    ("numbers at Commit", "5.10, numbers and not ranks: s1 modulo 5 from three responses", P(ranked)),
    ("own digest, tables kept", "6.5 with 6.6, its own digest and the tables that a list keeps: a signature on a picked challenge", NAME),
    ("file of the list", "6.8, the tables of its list: the same", STEP))
IDLE = (
    ("no outsider", "the refusal of outsiders at a preparer, alone", OUT),
    ("member of S", "the refusal at a holder outside S, alone", OUT),
    ("S of items", "the S of each item, alone", OUT + NONE + P(two, dict(S=(2, 3, 4)), (1, 3, 4)) + P(two, dict(S=(2, 3, 4)), (1, 2, 4))),
    ("S in the name", "S in the name, alone", SPLIT),
    ("own digest", "its own digest, alone", NAME),
    ("tables kept", "the tables that a list keeps, alone", NAME),
    ("digest in d1", "the digest in d1", P(split) + STEP),
    ("wide shift", "the wide shift", P(ahead, False)),
    ("distinct strings", "the test on equal strings", P(ahead, True)))
OLD = {x for r in parent.TABLE + parent.IDLE for x in r[0].split(", ")} - {x for r in TABLE + IDLE for x in r[0].split(", ")}


class Met(set):
    def add(s, x): return x in OLD or super().add(x)


def make(seed, drop):
    n = Net(seed, drop)
    n.met = Met()
    return n


def values():
    rng, K, C = np.random.default_rng(6), centred(), consts("3", 1, 5)
    tab = [L.table(t, v, i, True) for t, v, i in ((52, L.mpf(8) / 3, 3), (64, L.mpf(8), 4))]
    cost = lambda d, g, n: log2(sum(m * L.overflow(t, 17, x, d, 4096) for m, x, t in zip(n, g, tab)))
    def pair(t):
        """The value of Lemma D for two places that read one deep coin."""
        m, left = ([L.mpf(x) / 2 ** t["bits"] for x in v] for v in (t["m"], L.shallow(t, 17)["left"]))
        law = lambda x, y: m[x] * m[y] - left[x] * left[y] + (x == y) * left[x] / 2 ** 17
        return float(L.mp.log(sum(law(x, y) ** 4096 * (m[x] * m[y]) ** -4095 for x in range(len(m)) for y in range(len(m)) if m[x] and m[y])) / 4095)
    a, b = min(log2(pair(t)) for t in tab), max(cost(5, (64, 64), n) for n in ((1, 0), (0, 1)))
    check("4.3, the counter: with one coin for all deep places one pair has the value 2^%.1f or more, and the formula gives 2^%.1f for a group (computed)" % (a, b), a > 4 and b < -76)
    a, b = cost(5, (64, 64), (20, 24)), cost(4, (64, 64), (20, 24))
    check("4.4, the test on groups: Lambda_D is 2^%.1f on five deep coins and 2^%.1f on four (computed)" % (a, b), a <= -71.4 < b - 10)
    a, b = cost(5, (80, 96), (16, 16)), max(cost(5, (80, 96), n) for n in ((1, 0), (0, 1)))
    check("4.4, all groups of a nonce: for groups of 80 and 96 it is 2^%.1f, and 2^%.1f for one group (computed)" % (a, b), b <= -71.4 < a - 1)
    cs = [c for c in (sample_in_ball(rng.bytes(48)) for _ in range(600)) if (star(c, c)[1:128] ** 2).sum() <= FILTER]
    nu = [times(c, K.s[1280:1536]) for c in cs]
    rows = ((0, 1280, C.var, C.d1), (1280, 1536, C.vars[1], 2 * C.d2), (1536, 2816, C.vars[1], C.d2))      # variance and step of each part of the key
    exact = np.array([sum((lambda v: v @ v)(times(c, K.s[i:j])) / (2 * var * d ** 2) for i, j, var, d in rows) for c in cs])
    whole = (np.array([1, 12, 12]) @ [star(K.s[i:j], K.s[i:j]) for i, j, _, _ in rows])[:128]
    a, b = (np.array([np.r_[1, [2] * 127] * star(c, c)[:128] @ gam for c in cs]) / (2 * C.var * C.d1 ** 2) - exact for gam in (K.gam, whole))
    check("6.2, a quarter of the weight: the term of the key fits the exact one within 2^-50, and with the whole weight the pass rate falls by 2^%.1f to 2^%.1f with the challenge, beside an aim of 2^-42 (computed)" % (log2(b.min()), log2(b.max())), abs(a).max() < 2.0 ** -50 and b.max() - b.min() > 2.0 ** -15)
    xs, p = C.tab[1].xs, C.tab[1].p
    tilt = lambda t: (lambda w: (w @ xs) / w.sum(1))(p * np.exp(-np.outer(t, xs)))      # the mean of a place that passes
    lean = lambda wu, step: np.mean([1 + step * C.d2 * (tilt(wu * v / (C.var * C.d1)) @ v) / (v @ v) for v in nu])
    a, b, c_ = (round(lean(*x), 3) + 0.0 for x in ((1, 2), (2, 2), (1, 1)))
    check("6.3 and 6.4: responses keep %.3f of the shift on row 0, %.3f with the weight 2 in u, and %.3f with the scale k_2 (computed)" % (a, b, c_), abs(a) < 0.001 and b < -0.9 and c_ > 0.4)

    def rate(half, n=6000):
        hits = 0
        for _ in range(n):
            o, (lo, hi), theta = int(rng.integers(2 ** RING)), C.coin(rng), rng.normal(-0.001, 0.045)
            hits += C.bits_of(o, hi)[C.first(int(((o - lo) / 2 ** RING - theta / C.L + half / 2) % 1 * PP))]
        return hits / n
    a, b = rate(0), rate(1)
    check("6.3, lifts on one bit more: a top bit that a cheater moves turns the number by half the circle if one coefficient of c s2 is odd, and the test passes %.2f in place of %.2f" % (b, a), a - b > 0.2)
    a, b = (log2(L.ratios(tab[1], s, 2 * C.d2, sizes=(30, 196))[1]) for s in (1.7, 1.7 / 4))
    check("6.4, the variance: the constant of Lemma 6 for a place of row 0 is 2^%.0f, and 2^%.0f with the noise of the other rows (computed)" % (a, b), a < -83 and b > -60)
    got = []
    for data in (F.true_file(), rng.bytes(F.LENGTH)):
        st = row0(make(9, ()))
        st.data = data
        got.append(sum(bool(st.c.finish(R, 0)) for R in [st.until([1], short=False) for _ in range(8)]))
    check("6.9, on messages: of eight releases %d give a signature on the true file, and %d on a file of random bytes" % tuple(got), got[0] > 5 and got[1] == 0)
    flat, n, w = tables(F.with_v0(F.true_file(), np.zeros(256, np.int64))), 20, lambda: rng.integers(0, Q, 1536)
    a, b = (sum(len({x[2].tobytes() for x in t.best(w())}) < 16 for _ in range(n)) for t in (tables(F.true_file()), flat))
    check("6.8: two of the 16 strings are equal in %d of %d picks on the true file, and in %d on a file with a zero vector" % (a, n, b), a == 0 and b == n)


if __name__ == "__main__":
    print("1. Signing, and 2. moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, HONEST, make)
    n = make(0, ("names S",))
    check("where a request with no S is taken, 5.12 refuses a list on its items", not NONE[0](n) and {x[2] for x in n.refused} == {"S of items"})
    print("   signatures:", ", ".join("%s %d" % x for x in total.items()))
    print("   %d plays in %d rows that work, on %d rules, and %d idle rows with %d plays" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE), sum(len(r[2]) for r in IDLE)))
    print("3. On values")
    values()
    sys.exit(1 if bad else 0)
