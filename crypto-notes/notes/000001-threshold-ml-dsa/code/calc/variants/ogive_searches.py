"""Moves on the toy of proofs/ogive.md that the sentences under its table of dropped rules state (section 6), and two copied holders (section 7).

Run: python3 ogive_searches.py   (about one minute)
Parties, ideal parts and the cheater at place 2 are those of ogive_toy.py. The first line is a model with no messages: nonces have full length, and each gives two counts.
For the two searches on many targets, seals and values show are cut from 32 bytes to 2, with the rule and without it. So 8,192 calls open one target in eight
if each call meets all targets, and have a chance of one in eight to open any if each call meets one.
"""
from copy import copy
from itertools import product
from math import pi

import numpy as np

import ogive_toy as pt
from ogive_toy import G, H, LEVEL, P, PS, SIG, STEP, begin, call, coin_of, ct, decode, finish, first_pass, gen, mask, ml, more, padded_score, seal_of, st, three, use, word, xor

CALLS, WAVE = 8192, np.cos(2 * pi * np.arange(1 << 20) / P)
small = lambda x, cut=0.3: WAVE[x % P].mean(-1) > cut      # short values modulo p' lean toward 0, and uniform ones do not


def seals(k, **off):
    """False calls at 64 misses leave 64 shut halves of place 0. For each the cheater takes off the known responses and the common mask, on both labels that place 0 can hold.
    A call of the hash is a guess at a seal. It names the owner and pb, or with no pb it meets all halves of this owner. How many halves open?"""
    shut = []
    for p, ps, r, b in pt.lists(k, "seals", 999, n=1, **off):
        if not word(r)[0]:
            labels = [H(x, 0, n=64) for x, _, _ in pt.guesses(p, ps[0], ps[0].d, r[1][0], 0, [r[0][0]])]
            rel, c, j = call(ps, r, 0), ps[2].picks[0][3], ps[2].list[0]
            z = p.z(2, j, c)
            shut.append((rel.pb[0], np.array([rel[0][0] - gen(k.key(0, 1, 2), x).integers(0, P, 640) - z[:640] + z[640:] for x in labels]), p.z(0, j, c)[:640]))
            if len(shut) == 64:
                break
    every, opened = np.array([x[1] for x in shut]), set()
    for n in range(CALLS):
        meets, guess = (range(64), n) if off else ([n % 64], n // 64)
        m = mask(b"" if off else shut[n % 64][0], 0, guess.to_bytes(2, "little"))
        for t, x in zip(*np.nonzero(small(3 * (every[meets, :, :128] - m[:128])))):
            half = (every[meets[t], x] - m) % P
            if small(3 * half):
                assert (half == shut[meets[t]][2]).all()
                opened.add(meets[t])
    return len(opened), 64


def slots(k, **off):
    """Lists in two rounds on one pool leave shut slots of party 0. A call of the hash is a guess at a value show. It names the party, its link string and a chain value,
    which is open at live places only. With no chain value it meets all slots under this link string. How many shut slots open?"""
    shut, live = [], []
    for ps, r in pt.each(k, 12000, 3, count=40, **off):
        seen = pt.walk(r, ps[2].d)
        passed, parts = [x[3][0] for x in seen if x[0]], [ps[0].part(at) for at, b in enumerate(ps[0].bits) if b]
        for t in range(3):
            if t != len(passed) - 1 or pt.joint(r, ps[2].d) is None:      # the slot of the first joint pass opens by the protocol
                live += [(len(shut), ch) for ch in passed[t:t + 1]]
                shut.append((pt.unpack(r[0][3][t]), parts[t] if t < len(parts) else None))
    every, opened = np.array([x[0] for x in shut]), set()
    for n in range(CALLS):
        (at, ch), guess = live[n % len(live)], n if off else n // len(live)
        meets = range(len(shut)) if off else [at]
        m = pt.unpack(pt.slot(b"" if off else ch, guess.to_bytes(2, "little"), 0, r[0][4]))
        for t in np.flatnonzero(small(every[meets, :128] ^ m[:128], 0.6)):
            assert (every[meets[t]] ^ m == shut[meets[t]][1]).all()
            opened.add(meets[t])
    return len(opened), sum(x[1] is not None for x in shut)


def labels(d, stages):
    """All labels lb that fit the public values: two free pieces for each place up to the called one. A stage is its values o, the claimed bits and what the next digest adds."""
    o, hit, after = stages[0]
    for x in product((0, 1), repeat=2 * len(hit)):
        a, b = np.array(x, np.uint8).reshape(2, -1)
        e = H(H(d, o, hit.tobytes(), a.tobytes(), b.tobytes(), (a ^ b ^ hit).tobytes(), n=64), *after, n=64)
        yield from labels(e, stages[1:]) if stages[1:] else [e]


def outside(k, **off):
    """The mask of a seal reads lb in place of pb. A coordinator that holds no seed is not sent lb, and tries labels until the sum of two halves is short. Stages have two places.
    Gives the most tries at each place of a list, and the signatures that verify. Under the rule it forms pb and tries nothing."""
    p, ps = three(k, (0, 1, 2), "outside", 1, **off)
    most, signed = {}, 0
    for t in range(24):
        pt.stock(ps, 4)
        r = begin(ps, b"m", sorted(ps[0].mark)[-4:], 2)
        d, stages = ps[0].d, []      # the digest of a first stage is public
        if not word(r).any():
            o, kit = [x[0] for x in r], ps[0].kits
            r = more(ps, r, 2)
            stages.append((o, np.zeros(len(o[0]), np.uint8), (len(r[0][0]), kit, *[x[2] for x in ps[0].picks.values()])))
        if (at := first_pass(word(r))) is not None:
            stages.append(([x[0] for x in r], np.eye(at + 1, dtype=np.uint8)[at], (at,)))
            rel, place = call(ps, r, at), sum(len(x[1]) for x in stages)
            names = rel.pb
            if off:
                every = list(labels(d, stages))
                fits = [x for x in every if small(rel[0][0] - mask(x, 0, seal_of(rel, 0)) + rel[2][0] - mask(x, 2, seal_of(rel, 2)))]
                assert len(every) == 4**place and fits == [ps[0].d]
                most[place], names = max(most.get(place, 0), every.index(fits[0]) + 1), fits * 3
            sig = finish(k, ps[0].picks[ps[0].called], decode([rel[i][0] - mask(names[i], i, seal_of(rel, i)) for i in range(3)]))
            signed += bool(sig) and ml.stock_verify(PS, k.pk, b"", b"m", sig)
        for s in ps:
            s.close()
    return most, signed


class ByIndex(dict):
    """Marks that read the index of an attempt and not its pool."""
    def __contains__(m, j): return super().__contains__(j[0])
    def __getitem__(m, j): return super().__getitem__(j[0])
    def __setitem__(m, j, x): super().__setitem__(j[0], x)
    def pop(m, j): return super().pop(j[0])


def by_index(k, **off):
    """An attempt of pool 0 is released and spent. Then Take runs in pool 1 at the same index, and a new list names the spent attempt. Two responses on one nonce give a forgery."""
    pools = [pt.Pool(k, (0, 1, 2), ("index", x)) for x in (0, 1)]
    ps = [pt.Keeper(pools, i, **off) for i in range(3)]
    for s in ps:
        s.mark = ByIndex() if off.get("index") else s.mark
    for j in range(120):
        seen = []
        for x in (0, 1):
            use(ps, x)
            pt.stock(ps, 1)
            h = [s.listing(b"m%d %d" % (j, x), [(j, 0)]) for s in ps]
            if None not in h and len(seen) == x:
                coin, kit = coin_of(h), ps[0].kits
                r = pt.Replies(pt.bare([s.score(1, kit, coin) for s in ps]), [pt.asked(ps[0].d1, 1, kit, coin, None)] * 3)
                if word(r).any():
                    rel, c = call(ps, r, 0), ps[2].picks[0][3]
                    seen.append((c, decode([pt.unseal(rel, i) for i in range(3)]) - pools[0].z(1, j, c) - pools[0].z(2, j, c)))
            for s in ps:
                s.close()
        if len(seen) == 2:
            return pt.tally([pt.solved(k, *seen)])
    return 0, 1


def holders(k, copies):
    """All rules hold, all three signers are honest, and the named places are copied after Take. The true run and the copies list two attempts and ask for one kit.
    A place that is not copied refuses this kit, so it is asked for the next one. Does the difference of two counts of group 0 show to the coordinator?"""
    p, ps = three(k, (0, 1, 2), "holders", 32)
    out = []
    for t in range(16):
        twins = [copy(s) if s.i in copies else s for s in ps]
        for s in twins:
            s.mark = dict(s.mark)
        kit = max(s.kits for s in ps)
        first = begin(ps, b"m", [2 * t], 1, kit)[0][0][0] - ps[0].read("count", 0, 0)
        coin = coin_of([s.listing(b"m", [2 * t + 1]) for s in twins])
        r = pt.bare([s.score(1, kit + (s.i not in copies), coin) for s in twins])
        out.append((first - r[0][0][0] + twins[0].read("count", 0, 0)) % G == 0)
    return pt.tally(out)


def spread(k, count=400_000, batch=1000):
    """Differences of two counts of one nonce, pad value and dither. Their squares are fitted to the autocorrelation of the difference of the two challenges.
    Gives the correlation of the fitted values at the shifts 1 to 127 with the autocorrelation of the hidden share, both less that of the pieces that the cheater holds,
    the same under two masks, and the slope of the fit on the autocorrelation."""
    rng, cs = np.random.default_rng(3), []
    while len(cs) < 1500:
        c = ml.sample_in_ball(PS, rng.bytes(48))
        cs += [c] * st.admissible(PS, c)
    twist = np.exp(1j * pi * np.arange(256) / 256)
    auto = lambda x: (np.fft.ifft(abs(np.fft.fft(x * twist))**2) / twist).real[..., :128]
    share, cs = k.share((0, 1, 2), 2), np.array(cs)
    v = np.array([ml.times(c, share) / 3 / SIG for c in cs])
    gram, sums = np.zeros((128, 128)), np.zeros((128, 2))
    for _ in range(count // batch):
        y, xi = np.rint(rng.standard_normal((batch, 2816)) * SIG) / SIG, rng.standard_normal(batch)
        dither, (a, b) = 8 * np.log2(1 + rng.random(batch) * (2 ** (1 / 8) - 1)), rng.integers(0, len(cs), (2, batch))
        n = [np.floor((LEVEL / 3 - padded_score(-(y * v[x]).sum(1), (v[x]**2).sum(1), xi)) / STEP + dither) for x in (a, b)]
        seen = [(n[0] - n[1] + m + G // 2) % G - G // 2 for m in (0, rng.integers(0, G, batch))]
        f = auto(cs[a] - cs[b])
        gram, sums = gram + f.T @ f, sums + f.T @ np.array(seen).T**2
    fit = np.linalg.solve(gram, sums)
    true, known = [auto((x / 3 / SIG).reshape(11, 256)).sum(0) / STEP**2 for x in (share, k.s[3] + k.s[4])]
    fits = lambda x, y: np.corrcoef(x[1:], y[1:])[0, 1]
    return fits(fit[:, 0] / 2 - known, true - known), fits(fit[:, 1] / 2 - known, true - known), fit[1:, 0] @ true[1:] / (2 * true[1:] @ true[1:])


if __name__ == "__main__":
    k = ct.Key("toy")
    one, two, slope = spread(k)
    print(f"400,000 differences of two counts under one mask: the fit has the slope {slope:.2f} on the autocorrelation of the hidden share, and correlates at {one:.2f} with its unknown part; under two masks at {two:.2f}")
    assert one > 0.6 and abs(slope - 1) < 0.2 and abs(two) < 0.3
    (most, signed), (_, plain) = outside(k, lb=True), outside(k)
    print("lb in place of pb, a coordinator outside the set: one label of 4, 16, 64 and 256 fits at the places 1 to 4, after at most "
          + ", ".join(str(most[x]) for x in sorted(most)) + f" tries, and {signed} signatures verify; with pb: no tries, and {plain} verify")
    assert sorted(most) == [1, 2, 3, 4] and signed == plain > 0
    pt.attacks(k, (("marks by index alone: a Take in one pool frees a spent attempt of another, then a forgery", by_index, "index"),))
    (won, tried), (kept, of) = holders(k, (0, 1)), holders(k, (0,))
    print(f"outside the model, both holders of a group copied: differences of its counts under one kit: {won} of {tried}; with one holder copied: {kept} of {of}")
    assert won == tried and kept <= 1
    pt.KEY = 2
    seals.odds = slots.odds = 1 / 32, 1 / 64
    pt.attacks(k, ((f"no pb in the mask of a seal, seals of 2 bytes: shut halves that {CALLS:,} calls open", seals, "pb"),))
    st.FILTER[65] = 2048
    pt.attacks(pt.Teams("toy"), ((f"no chain value in the stream of a slot, values show of 2 bytes: shut slots that {CALLS:,} calls open", slots, "chained"),))
