"""The forms of Frazil with no code (proofs/frazil.md, section 9): parties that take messages, and plays for the rows of Tables A to C and for rules on nonces.

Run:  python3 frazil_forms_inputs.py   (two to five minutes)

Part 1 signs for a stock verifier, in three runs also with an option under which the first nonce of a stalled list takes fresh noise. Part 2 plays moves of the coordinator and one cheater among four to six holders, or two among six. The rows on A1, A2 and A5 to A7 start from two profiles, or from one with the fault. Four further rows grant more and say so: a second profile,
a dealer of the adversary, a set-up with the seeds of another, or pads that cancel under two digests. Each play must fail under all rules and work with the rules of its row dropped. Then come rules without which no play was found. Part 3 has six checks on values, each with a control.
"""
from math import erfc

from _frazil_forms_plays import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def signs(name, n, fixed=None, **more):
    def run(net):
        st, pool, sets, renewed = Stock(net, **more), [], set(), 0
        W, c = st.W, st.c
        sus = [W.su] + [W.setup(x, admit=True) for x in W.pro["sets"][1:]]
        for i in range(n):
            su = st.how["su"] = sus[i * len(sus) // n]
            prep = W.setups[su]["hs"] if W.four else W.pro["prep"]
            if i == n // 2:      # a restart spends the stock
                W.p[prep[1]].restart()
            pool = [a for a in pool if all(W.p[j].held(a) for j in prep)]
            S, sig = fixed or tuple(sorted(W.rng.choice(prep, W.pro["T"], replace=False).tolist())), None
            while not sig:
                pool += st.batch(4, 1, 0)[0] if len(pool) < 4 else []
                if "F" in W.pro["opts"]:      # a list stalls after Mask, and its first nonce takes fresh noise
                    a = st.batch(1, 1, 0)[0]
                    R = st.start(a, S=S)
                    c.step(R, 1), c.close(R)
                    pool, renewed = st.renew(*a) + pool, renewed + 1
                R = st.start(pool[:4], S=S)
                assert st.send(R)
                hit = next((i for i in range(4) if c.open(R, i)), None)
                c.close(R) if hit is None else c.show(R, hit)
                used, pool = (pool[:4], pool[4:]) if hit is None else (pool[:hit + 1], pool[hit + 1:])
                [W.p[j].spend(item=x) for j in set(prep) - set(S) for x in used]
                sig = hit is not None and c.finish(R, hit)
                assert sig is not False or hit is None
            KEYS[0].verifier.verify(sig, R["msg"])
            sets.add(S)
        print(f"   {name}: {n} of {n} verify, under {len(sets)} signer sets and {len(sus)} set-ups" + (f", with {renewed} nonces under fresh noise" if renewed else "") + f"; refusals: {len(net.refused)}", flush=True)
        return not net.refused
    return run


HONEST = (signs("3 of 4 preparers among 5 holders, row 3", 16), signs("the same, row 2f", 12, row="2f"), signs("5 of 5 preparers among 6, degree 2, row 2f, option (5)", 6, N=6, M=5, f=2, T=5, row="2f", opts="5", corrupt=(1, 6)),
          signs("option (1), a fixed 3 of 5, row 2", 8, (1, 2, 3), M=5, row="2", opts="1", how=dict(S=(1, 2, 3))), signs("options (2) and (5), two slots, row 3", 12, opts="25", slots=(0, 7), how=dict(spread=True)),
          signs("option (2), row 2f", 8, row="2f", **SPREAD), signs("options (4) and (5), row 3", 12, **dict(FOUR, opts="45")), signs("option (4), row 2f", 8, row="2f", **FOUR), signs("fresh noise, row 3", 12, opts="F"),
          signs("options (1) and (5), row 2f", 4, (1, 2, 3), M=5, row="2f", opts="15", how=dict(S=(1, 2, 3))), signs("option (2) with fresh noise", 6, **dict(SPREAD, opts="2F")),
          signs("options (1), (2), (4), (5) and fresh noise", 6, (2, 3, 4), opts="1245F", slots=(0, 7), sets=FOUR["sets"], how=dict(S=(2, 3, 4), spread=True)))
P = lambda play, *a, **k: [lambda net: play(net, *a, **k)]
OUT, ONE = P(two_sets, (1, 5, 6), N=6, how=dict(out=(5, 6))), dict(M=5, opts="1")
TABLE = (
    ("sizes", "A2, 2T - M over f: s1 from two signer sets among five", P(two_sets, M=5)),
    ("arcs of the row", "A4, B12, arcs of this row: an honest run releases a refused response", P(other_arcs)),
    ("lanes apart", "A5, lanes apart from all holders: s1 is the share of a holder that does not prepare", P(on_a_point, False)),
    ("slots apart", "A5, slots apart from all holders: the same", P(on_a_point, True)),
    ("roles prepare", "A6, roles among the preparers: a stored key gets no attempt", P(no_commit)),
    ("garblers", "A6, f + 1 garblers for each S: a refused response opens", P(lone_garbler)),
    ("own bits", "A7, bits of their own: a response shows the size of all places, or the nonce drops out of differences", P(one_magnitude, False) + P(paired)),
    ("dealt profile", "A1, A9, one list of preparers: attempts beyond the cap, from two lists", P(past_cap, "lists")),
    ("all sets", "A10, all sets of holders: s1 from one response", P(known_seeds, "family")),
    ("whole pads", "A11, whole pads over K: a verdict bit at an index that the coordinator picks, on a false D", P(short_pads)),
    ("whole covers", "A11, whole covers of rows: all verdict bits of a kit, up to a flip, with no cheater", P(short_covers)),
    ("numbers", "A12, numbers and not ranks: s1 from three responses", P(ranks)),
    ("prepares, no outsider, members of S", "A13, B1, B3, C1, holders that do not prepare: s1, from two honest ones that sign", OUT),
    ("admitted set", "B2, an admitted set: s1 from two signer sets on the set-up of all five", P(two_sets, su=True, **FOUR)),
    ("terms", "B2, the f of the profile, granted a second profile with a smaller f: s1 from one response", P(known_seeds, "degree")),
    ("admitted", "B2, admitted by the caller, granted a dealer of the adversary: s1 from one response", P(known_seeds, "dealt")),
    ("preparers", "B3, the preparers of the profile: attempts beyond the cap", P(past_cap, "prep")),
    ("names S, S of attempts, S of kits, S of coins", "B4, C1, a batch names S, with S of all items: s1 from two signer sets", P(two_sets, **ONE)),
    ("listed circuit", "B5, a circuit of the profile: a response shows the size of all places", P(one_magnitude, True)),
    ("count", "B6, the count: attempts beyond the cap, after a restart", P(past_cap, "restart")),
    ("count over set-ups", "B6, the smaller count under (4): the same, on two set-ups", P(past_cap, "sets")),
    ("S in the name", "B7, S in the name: s1 from two signer sets", P(two_sets, how=dict(S=S0, tell={j: dict(S=(1, 4, 5)) for j in (4, 5)}), **ONE)),
    ("r once", "B8, r stands once: e_u shows u modulo 2", P(parts, False)),
    ("one place", "B8, no part opens alone: the part of u in the second slot shows", P(parts, True)),
    ("slot of the place", "B11, the slot of the place: the nonce drops out of the response at the places of the other slot", P(wrong_slot)),
    ("members of S", "C1, S among the preparers: s1, with a cheater that does not prepare", P(two_sets, (3, 4, 5), (1, 2, 5), corrupt=(5,))),
    ("members of S", "C1, S inside the set-up under (4), on a run of all five holders: an integer sum on Gamma, from one kit in two lists", P(masked_twice, False)),
    ("S of attempts, S of kits, S of coins", "C1, S of all items: s1 from two signer sets", P(two_sets, how=dict(S=S0), **ONE)),
    ("S of attempts", "C1, S of attempts: the same", P(two_sets, how=dict(S=S0), late=dict(S=(1, 4, 5)), **ONE)),
    ("S of coins", "C1, S of coins: one coin opens on two lists, and a response follows", P(other_set, False)),
    ("S of kits", "C1, S of kits: the difference of two log-ratios", P(other_set, True)),
    ("one setup", "C2, one set-up for a list: the same", P(masked_twice, True)),
    ("spare bits", "C4, spare bits zero: a response on a picked challenge", P(coins, "spare", opts="") + P(coins, "spare", "2f")),
    ("d1 in the label", "C5, d1 in the label: a response on an old coin", P(coins, "old") + P(coins, "old", "2f")),
    ("d1 in the label", "C5, d1 in the label, one false coin in three lists, no cheater: a response on a picked coin, with a new signer, or on a coin of another key or set-up",
     P(thrice, "picked") + P(thrice, "picked", "2f") + P(thrice, "new signer") + P(thrice, "new signer", "2f") + P(thrice, "key") + P(thrice, "set-up")),
    ("d1 in the label, kid in the label", "C5, d1 with kid: a response on a coin of another key, in one list", P(coins, "old", other="key")),
    ("d1 in the label, set-up in the label", "C5, d1 with the set-up, granted a set-up with equal seeds: the same, on a coin of this set-up", P(coins, "old", other="set-up")),
    ("d1 in the label, coin in the label", "C5, d1 with the coin: a response on a picked coin, on the keys of an earlier list, in one list", P(coins, "again") + P(coins, "again", "2f")),
    ("d1 in the label, owner of a key", "C5, C6, d1 with positions for the key of each owner: a response on an old coin, with a signer that was not in its list, in one list", P(coins, "new signer") + P(coins, "new signer", "2f")),
    ("coin in the label", "C5, the coin in the label, granted pads that cancel under two digests: the keys of both honest chains, on two false coins", P(split_coin, True)),
    ("own d1", "C5, d1 from the record: a response on an old coin", P(coins, "told")),
    ("owner of a blind", "C6, a blind for each owner: a response on a picked coin", P(coins, "blind")),
    ("key apart from blind", "C6, key and blind apart: the same", P(coins, "wire")),
    ("two parts", "C6, two parts of a blind: the same", P(coins, "both")),
    ("key over all sets", "C6, a key over all sets without its owner: the same", P(coins, "lone")),
    ("key in the chain", "C7, the key in the chain: the same", P(coins, "none") + P(coins, "none", "2f")),
    ("carried once", "each nonce once: two responses on one nonce", P(two_tests, "twice")),
    ("not tested", "bound or loose, so not tested: a response on a nonce whose verdict has shown", P(two_tests, "open")),
    ("not locked, still locked", "not locked, with still locked: two responses on one nonce", P(two_tests, "side")),
    ("spend the old attempt", "the old attempt is spent: the same", P(two_tests, "old")),
    ("lock, still locked", "the lock, with still locked: the same, from two batches side by side", P(two_tests, "side")),
    ("new mu", "a new mu: the noise comes off a response", P(averaged, False)),
    ("slots of the nonce", "the slots of the nonce: it drops out of the response", P(wrong_slot, again=True, opts="F", how={}) + P(wrong_slot, again=True, opts="2F")),
    ("count renewals", "a new attempt counts: attempts beyond the cap", P(past_cap, "renew")),
    ("new pads", "labels of the new attempt: the noise comes off a quarter of a response", P(averaged, True)),
    ("fresh bytes, name in the seed", "fresh bytes with the new name in the seed: a response on a picked challenge fits the first commitment of the nonce", P(same_commitment)),
    ("mark tested", "the mark: a response on a nonce whose verdict has shown", P(two_tests, "closed")))
IDLE = (
    ("prepares", "the refusal of a holder that does not prepare, alone", OUT),
    ("no outsider", "the refusal of outsiders, alone", OUT),
    ("names S", "the test that a batch names S, alone", P(two_sets, **ONE)),
    ("form of S", "the form of S in a request", P(short_set)),
    ("listed spread", "the test that the profile admits spread nonces", P(wrong_slot, opts="")),
    ("spread in the name", "the spread in the name", P(wrong_slot, split=True)),
    ("set-up in a layer key", "the set-up in a layer key", P(one_run)),
    ("kid in the label", "kid in the label, on two keys", P(coins, "old", other="key")),
    ("set-up in the label", "the set-up in the label, on two set-ups with equal seeds", P(coins, "old", other="set-up")),
    ("coin in the label", "the coin in the label, alone", P(coins, "again") + P(coins, "again", "2f") + P(split_coin, False)),
    ("owner of a key", "positions for the key of each owner, alone", P(coins, "new signer") + P(coins, "new signer", "2f")),
    ("lock", "the lock, alone, where the pass makes no attempt", P(two_tests, "side")),
    ("not locked", "the test on a locked nonce, alone", P(two_tests, "side")),
    ("still locked", "the test at the pass, alone", P(two_tests, "side")),
    ("fail drops", "the drop at a failure", P(two_tests, "failed")),
    ("fresh bytes", "fresh bytes in the seed, alone", P(same_commitment)),
    ("the mark stays", "the mark that stays at Reclaim", P(two_tests, "behind")),
    ("a tested nonce goes", "the drop of a tested nonce", P(two_tests, "kept")))


def tied(C, both):
    """The least and the largest share of the shift that a pass keeps, over the range that Lemma 5 gives in two rounds for the gap of the opened number to its arc. Scores are normal, and masses have 40 bits."""
    G, step, cells = C.G, C.L / C.G / 16, []
    for w in (np.append(np.exp(-np.arange(G - 1 - C.k0) * C.L / G) * -np.expm1(-C.L / G), [np.exp(-(G - 1 - C.k0) * C.L / G)] + [0] * C.k0), np.exp(-np.arange(16) * step)):
        mass = [int(x) for x in np.rint(w / w.sum() * len(w) * 2 ** 40)]
        mass[0] += len(w) * 2 ** 40 - sum(mass)
        cells.append((np.array(mass) / sum(mass),) + alias(mass, 40)[:2])
    law = np.outer(cells[0][0], cells[1][0])
    if both:
        law = np.zeros((G, 16))
        for i in range(G):
            cuts = sorted({0, 2 ** 40, cells[0][1][i], cells[1][1][i // 2]})
            for a, b in zip(cuts, cuts[1:]):
                law[tuple(j if a < keep[j] else to[j] for j, (_, keep, to) in zip((i, i // 2), cells))] += (b - a) / 2 ** 40 / G
    mass, theta, out = law.ravel(), np.linspace(-8, 8, 3201) * C.B - C.B ** 2 / 2, []
    tail, weight_ = np.append(np.cumsum(mass[::-1])[::-1], 0), np.exp(-((theta + C.B ** 2 / 2) / C.B) ** 2 / 2)
    for gap in np.linspace(0, C.L / G + 5 * C.L / C.last, 128, endpoint=False):
        t = (C.lam + gap - theta) / step
        k = np.floor(t).astype(int)
        p = weight_ * (tail[k + 1] + mass[k] * (np.exp(-(t - k) * step) - np.exp(-step)) / -np.expm1(-step))
        out.append(1 - ((p * theta).sum() / p.sum() + C.B ** 2 / 2) / C.B ** 2)
    return min(out), max(out)


def values():
    rng, K, C = np.random.default_rng(5), KEYS[0], consts("2f", 1, 5)
    cs = [c for c in (sample_in_ball(rng.bytes(48)) for _ in range(60)) if (star(c, c)[1:128] ** 2).sum() <= FILTER]
    nu = times(cs[0], K.s)
    parts_, size, hid = (nu[:1280], nu[1280:]), nu[:1280] @ nu[:1280] + WG * (nu[1280:] @ nu[1280:]), np.array(C.hid)
    norm = np.sqrt([v @ v for v in parts_])
    look = [np.repeat(x.xs, np.diff(np.rint(np.concatenate([[0], np.cumsum(x.p)]) * 2 ** 16).astype(int))).astype(np.float32) for x in C.tab]      # the tables on 16 bits, for speed
    draw = lambda x, n: x[rng.integers(0, 2 ** 16, n, np.uint16)]

    def lean(count, shared=False, slope=1.0):
        """The share of the shift c s2 that is left in responses that pass, over all of them and over those whose narrow part has the magnitude 0 or 1."""
        m = [abs(draw(x, count)) for x in look]
        t = [np.concatenate([(m[i][a:a + 2000, None] * (1 - 2 * rng.integers(0, 2, (2000, len(v)), np.int8)) if shared else draw(look[i], (2000, len(v)))) @ v.astype(np.float32) for a in range(0, count, 2000)]) for i, v in enumerate(parts_)]
        theta = -(t[0] + WU * t[1] + size / (2 * C.d1)) / (C.var * C.d1)
        ok = rng.exponential(size=count) > slope * (C.lam - theta)
        z = (C.d2 * (t[1] / norm[1] + rng.normal(0, 1, count) * sqrt(hid[1])) + norm[1]) / norm[1]
        return [(v.mean(), v.std() / sqrt(len(v))) for v in (z[ok], z[ok & (m[1] < 2)])]
    own, other, shared = lean(300000)[0], lean(300000, slope=1.713 / C.L)[0], lean(200000, True)[1]
    check("A4, the coin of this row: responses keep %.2f +- %.2f of the shift c s2 on row 2f, and %.2f +- %.2f under a coin for the circle of row 2s" % (own + other), abs(own[0]) < 3 * own[1] and other[0] > 4 * other[1])
    check("A7, one magnitude for all places: the short responses keep %.2f +- %.2f of this shift" % shared, shared[0] > 8 * shared[1] and shared[0] > 0.5)
    kept = [[round(x, 3) + 0.0 for x in tied(C, both)] for both in (False, True)]
    check("A7, the parts of a coin: by the opened number, responses keep %.3f to %.3f of the shift on row 2f, and %.3f to %.3f if E_hi and the top digit read one index and one run of bits (computed)" % tuple(kept[0] + kept[1]), max(map(abs, kept[0])) < 0.001 and max(map(abs, kept[1])) > 0.1)
    few, many, W0, M0 = comb(17, 8), comb(25, 8), sqrt(7450), prod(SMALL)
    tail = lambda n, of: log2(erfc(10.9 * sqrt(n / of) * sqrt(6) / sqrt(2)))      # an error has the variance 1/6 in the mean
    check("A4, n_0 from all holders: with the count for 17 preparers among 25 the known error passes the margin with chance 2^%.0f, and with the true count 2^%.0f (normal tails)" % (tail(few, many), tail(many, many)), tail(few, many) > -20 and tail(many, many) < -340)
    miss = []
    for ps in (SMALL, SMALL + (53, 59)):
        m0, v = prod(ps), rng.integers(0, prod(ps), 400000)
        d = sum((2 * 101 * (v % p * pow(m0 // p, -1, p) % p) + p) // (2 * p) for p in ps)
        miss.append(int((abs((d / 101 - v / m0 + .5) % 1 - .5) * 101 > 2.5).sum()))
    check("A3, five primes: the walk is off by more than 5/2 steps in %d of 400,000 draws, and on seven primes in %d" % tuple(miss), miss[0] == 0 < miss[1])
    C, n, tw, got = consts("3", 1, 5), 800, lambda v: np.fft.fft(v.reshape(*v.shape[:-1], -1, 256) * TW), []
    x = np.concatenate([draw(look[0], (n, 1280)), draw(look[1], (n, 1536))], 1).astype(np.int64)
    z = x + rng.normal(0, 1, x.shape) * np.repeat(np.sqrt(np.array(C.hid) * 1.5), [1280, 1536])      # responses in steps
    at = slot_map(SPREAD, True, 0) == 1      # the places of the second slot: 512 of s1, then 768 of s2
    A = tw((z * np.repeat(C.vars / (C.vars + np.array(C.hid) * 1.5) * [1, WU], [1280, 1536]))[:, at])
    for d in (np.array([K.u(v * at) for v in x]), rng.integers(-2000, 2000, (n, 256))):      # the part in this slot, and values that do not read u
        s = np.array([np.linalg.lstsq(A[:, :, k], tw(d)[:, 0, k], rcond=None)[0] for k in range(256)]).T.conj()
        got.append(int((np.rint((np.fft.ifft(s) * TW.conj()).real.ravel()) == K.s[at])[512:].sum()))
    check("B8, parts that open alone: %d responses with the part in the second slot give %d of the 768 coefficients of s2 in this slot, and with other values %d" % (n, *got), got[0] == 768 and got[1] < 200)


if __name__ == "__main__":
    print("1. Signing, and 2. moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, HONEST)
    print("   %d plays in %d rows that work, on %d rules, and %d idle rows with %d plays" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE), sum(len(r[2]) for r in IDLE)))
    print("3. On values")
    values()
    sys.exit(1 if bad else 0)
