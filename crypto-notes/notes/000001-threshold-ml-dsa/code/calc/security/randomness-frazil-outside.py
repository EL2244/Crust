"""Frazil for outside signers under copies and repeats (security/randomness-seeds.md), on the toy of its proof file.

Run:  python3 randomness-frazil-outside.py   (about two minutes)

Three helpers and three signers. A copy is the memory of a signer at an earlier step. Cheaters run the honest code on any memory that they like,
so "hit" below names one honest signer that is copied beside two cheaters, or all three copied and none corrupt. In each control signer 1 is
good: its one process goes on, and the coordinator puts its old message in place of the one that it refuses. The toy has no approvals and no
test on salts, so a repeated salt is the old name of a batch that is live again. The plays on hand-offs and on opened responses run on values.
"""
import copy
import sys
from math import log2, pi
from pathlib import Path

toy = Path(__file__).resolve().parent.parent / "variants" / "outside_tables_toy.py"
sys.path.insert(0, str(toy.parent))
exec(toy.read_text().split("good = [run(")[0].replace("__file__", repr(str(toy))))

save = lambda w: copy.deepcopy((w.st, w.rec, w.live))
def back(w, m, good):
    m = copy.deepcopy(m)
    for j in w.S:
        if j not in good: w.st[j], w.rec[j], w.live[j] = m[0][j], m[1][j], m[2][j]
def forge(s1):
    """A signature on a new message from s1 and the public key alone."""
    mu = MT.message_representative(KEY.pk, b"new")
    for _ in range(200):
        y = rng.integers(-2 ** 18, 2 ** 18, 1280); w1, ct, c, _ = MT.challenge(mu, MT.rd(KEY.A.times(y)))
        if KEY.finish(b"new", y + MT.times(c, s1), w1, ct, c): return True
    return False
def won(z, c): s1 = over(z, c); return abs(s1).max() <= 4 and forge(s1)
def parts(w, lid, msg, pos, who):
    """List to Respond at position 0 by these signers, with the true seeds and any D and e. Their responses, and the challenge."""
    sd = w.items[lid]
    for j in who: w.step1(j, lid, msg, pos); w.fix(j, lid, sd); w.step2(j, lid, 0); w.step3(j, lid, 0, 0); w.step4(j, lid, 0, [fresh("P", 4), fresh("2", 52)])
    return {j: w.step5(j, lid, 0) for j in who}, w.at(lid, 0)["p"][3]
def twice(how, good):
    """One attempt responds under two challenges, with no verdict read."""
    w = small(""); new = w.batch(1, 2, 1); log, m = w.log, save(w); al, k1, k2, coin = new
    w.seeds(coin, b"x", [(al, k1)]); back(w, m, ())      # the seeds of the coin open on the first list; all go back only to rerun it in parts
    a, c = parts(w, coin, b"x", [(al, k1)], w.S)
    if how == "salt":      # a restart, the old salt again, and the recorded Take
        w.restart() if not good else [w.st[j].clear() or w.rec[j].clear() for j in w.S if j not in good]
        for j in w.S:
            if j not in good: w.live[j].add(log[0]); w.take(j, *log)
    else: back(w, m, good)
    b, c2 = parts(w, coin, b"y" if how == "salt" else b"x", [(al, k2)], [j for j in w.S if j not in good])
    b.update({j: a[j] for j in good})
    return won(sum(a.values()) - sum(b.values()) + MT.times_q(c - c2, w.en["s1"]), c - c2)
def after_list(good):
    """A copy from after List, where the challenge is fixed. Two views of Open give the lock keys and both tokens. One resumption."""
    w = small(""); lid = w.start(b"x", 2); D = w.mask(lid, 0); m = save(w); x = w.at(lid, 0); A, it = (w.items[n] for n in x["items"]); en = w.en
    old = {j: w.step3(j, lid, 0, D) for j in w.S}; back(w, m, ()); e = w.open(lid, 0, D)
    mid = save(w); old4 = {j: w.step4(j, lid, 0, e) for j in good}; back(w, mid, ()); s = w.answer(lid, 0, e); first = save(w)
    back(w, m, good); D2 = (D + P * (76 if s[2] else -48) // 128) % P      # far down the tail of the coin, or above its level
    got = [old[j] if j in good else w.step3(j, lid, 0, D2) for j in w.S]
    f = w.forms(w.at(lid, 0)["p"], D2, A["lu0"], en["lamGam"], it["lr0"], en["lam"], en["lam2"], it["lb0"], it["aP"], it["a2"])
    e2 = [plus(X, [f[k]] + [g[k] for g in got]) for k, X in enumerate("P2")]
    locks = same(mp((e[0] - e2[0]) % P, pow(D2 - D, -1, P)), w.lock["lam"]) and same(e[1] ^ e2[1], w.lock["lam2"])
    try:
        w.step4 = lambda j, *x: old4[j] if j in good else World.step4(w, j, *x)      # the old Answer of a good signer
        try: s2 = w.answer(lid, 0, [e[0], e2[1]])
        finally: del w.step4
        second = save(w)
        if s2[2] != 1 - s[2]: raise Refused
        (m0, t0), (m1, t1) = ((first, s), (second, s2)) if s2[2] else ((second, s2), (first, s))
        back(w, m0, good); w.show(lid, 0, 0, t0[1][1]); ask(w, lid, 1); y = w.at(lid, 1); z, c, al = w.respond(lid, 1), y["p"][3], y["items"][0]
        back(w, m1, good); w.show(lid, 0, 1, t1[1][0]); l2, kit = w.free("coin")[0], w.free("kit")[0]
        sd = w.seeds(l2, b"y", [(al, kit)]); w.all(lambda j: w.fix(j, l2, sd)); ask(w, l2, 0)
        return locks, won(z - w.respond(l2, 0), c - w.at(l2, 0)["p"][3]), s[2], w, e[1] ^ e2[1]
    except Refused: return locks, False, s[2], w, e[1] ^ e2[1]
def later(w, lam2, runs):
    """After a restart, with no further copy and all signers honest, each Answer is shifted by the lock key. Attempts that the test refuses, and those that open."""
    w.restart(); no = got = 0
    for _ in range(runs):
        lid, D, _ = one_of(w); e = w.open(lid, 0, D); s = w.answer(lid, 0, [e[0], e[1] ^ lam2]); b = w.items[w.at(lid, 0)["items"][1]]["bits"][w.C.first(D)]
        no += 1 - b; got += (1 - b) * w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0])); w.drop(lid)
    return no, got
def handoffs(C, R, m):
    """On values: m releases, each after R hand-offs of the one honest maker of the wide part. Coefficients of s1 read rightly, of 1,280."""
    num, den = np.zeros((5, 256), complex), np.zeros(256)
    for _ in range(m):
        c = sample_in_ball(rng.bytes(48)); z = C.d1 * C.tab[0].draw(rng, 1280) + MT.times(c, KEY.s[:1280]) + rng.normal(0, (C.V1 / R) ** .5, 1280)
        r, F = ((z / C.d1 + .5) % 1 - .5) * C.d1, np.fft.fft(c * MT.TW); num += F.conj() * np.fft.fft(r.reshape(5, 256) * MT.TW); den += abs(F) ** 2
    return int((np.rint((np.fft.ifft(num / den) * MT.TW.conj()).real).ravel() == KEY.s[:1280]).sum())
def leaning(C, cells, want, count):
    """On values, with the tables, the coin and the cells of the toy. The number is told less some cells, and a response opens if the verdict is want.
    The share of positions that open, the slope of least squares on the true s2, and log2 of the responses at which its error falls to 0.13."""
    ft, back = lambda x: np.fft.fft(x * MT.TW), lambda x: (np.fft.ifft(x) * MT.TW.conj()).real
    spectrum, s2, num, den, got, lists = ft(KEY.s.reshape(11, 256)), KEY.s[1280:], 0, 0, 0, 0
    while got < count:
        c = np.zeros((512, 256)); np.put_along_axis(c, np.argsort(rng.random((512, 256)), 1)[:, :49], rng.choice((-1, 1), (512, 49)), 1)
        F = ft(c); F = F[(back(abs(F) ** 2)[:, 1:128] ** 2).sum(1) < MT.FILTER + .5]; nu = np.rint(back(F[:, None] * spectrum)).reshape(len(F), -1)
        x, keep = np.concatenate([C.tab[0].draw(rng, (len(F), 1280)), C.tab[1].draw(rng, (len(F), 1536))], 1), []
        for a, b in zip(x, nu):
            o, (lo, hi) = int(rng.integers(2 ** 22)), C.coin(rng); keep.append(C.bits_of(o, hi)[C.first(int((-C.theta(a, b) / C.L + (o - lo) / 2 ** 22 - cells / C.G) % 1 * P))] == want)
        keep = np.flatnonzero(keep); lists += len(F); got += len(keep)
        z = C.d2 * x[keep, 1280:] + nu[keep, 1280:] + rng.normal(0, (2 * C.V2 + 2 * (Q / 2 ** C.r) ** 2 / 12) ** .5, (len(keep), 1536))
        num = num + (F[keep, None].conj() * ft(z.reshape(-1, 6, 256))).sum(0); den = den + (abs(F[keep]) ** 2).sum(0)
    est = back(num / den).ravel(); slope = est @ s2 / (s2 @ s2)
    return got / lists, slope, log2(got * (np.std(est - slope * s2) / slope / .13) ** 2)

ok = []
def show(text, a, b, holds): print("%s: %s; with a good party %s" % (text, a, b), flush=True); ok.append(holds)
for how, text in (("copy", "A copy after Take, one coin and message, another kit"), ("salt", "A repeated salt and the recorded Take, another message")):
    a, b = (sum(twice(how, g) for _ in range(6)) for g in ((), (1,))); show(text + ", keys in 6 runs", a, b, a == 6 and b == 0)
a, b = ([after_list(g) for _ in range(12)] for g in ((), (1,)))
show("A copy after List, both lock keys and keys in 12 runs (the coin can make all verdict bits equal)", (sum(x[0] for x in a), sum(x[1] for x in a)), (sum(x[0] for x in b), sum(x[1] for x in b)), sum(x[0] and x[1] for x in a) >= 6 and not any(x[0] or x[1] for x in b))
a, b = later(*next(x for x in a if x[0])[3:], 24), later(*b[0][3:], 24); show("Later batches with no copy, attempts refused and responses of these that open in 24 lists", a, b, a[0] == a[1] > 4 and b[1] == 0 < b[0])
C = MT.Consts(3, 1, 2, 3, 3, r=11)
a, b = [handoffs(C, 2 ** r, 2 ** m) for r, m in ((22, 10), (20, 10), (18, 10))], handoffs(C, 1, 2 ** 10)
print("One honest maker of the wide part, 2^10 releases after 2^22, 2^20 and 2^18 hand-offs each: %s of 1,280 coefficients; after one hand-off %d" % (a, b)); ok.append(a[0] == 1280 and a[2] < 1000 and b < 100)
print("Releases times hand-offs, and releases beside good makers, for an error of 0.13 in each coefficient (log2):")
FREQ = np.linspace(.2, 1, 8001)
def ripple(s2, v, k=0, u=0., nu=FREQ):
    """log2 of the largest trace of the grid, in units of its step: a table of variance s2, noise of variance v and k uniform cuts of width u, read at the best frequency."""
    return np.max(-2 * pi ** 2 * (s2 * (1 - nu) ** 2 + v * nu ** 2) / np.log(2) + k * np.log2(np.sinc(u * nu)))
for M, h, T1, T2, r in ((3, 1, 2, 3, 11), (4, 1, 2, 3, 11), (7, 2, 3, 4, 11), (10, 3, 5, 6, 11), (13, 4, 6, 9, 11), (25, 8, 11, 17, 12)):
    C, need, k = MT.Consts(3, h, T1, T2, comb(M, h), r=r), 49 * .13 ** 2, T2 - h - 1      # a cut for each good maker; new noise dithers the digits of the hit one
    rest = lambda i, V, d, *cut: log2(.5 * (d / 2 / pi) ** 2 / need) - 2 * ripple(C.vars[i], V / d ** 2, *cut)
    print("  %d helpers, %d corrupt, makers %d and %d: wide part %s; narrow part %.0f releases" % (M, h, T1, T2, "%.1f" % log2(C.V1 / need) if T1 == h + 1 else "%.0f releases" % rest(0, (T1 - h - 1) * C.V1, C.d1), rest(1, k * C.V2, C.d2, k, Q / 2 ** r / C.d2)))
x, nu = C.tab[0].xs + .2, FREQ[FREQ > .6]; p = C.tab[0].p * np.exp(-.2 * x / C.vars[0])      # the wide table, moved to the integers plus 0.2
a = log2((abs(np.exp(2j * pi * np.outer(nu, x)) @ p) / p.sum() * np.exp(-2 * pi ** 2 * .3 * nu ** 2)).max())
b = ripple(C.vars[0], .3), ripple(C.vars[0], .3, nu=1.)
print("  the trace on the wide table under noise of variance 0.3: %.2f; by the formula %.2f; control, read at the frequency of the grid %.2f" % (a, *b)); ok.append(abs(a - b[0]) < .05 < abs(a - b[1]))
C = MT.Consts(3, 1, 2, 3, 3, r=11); print("Refused responses that give s2 once the test is off (log2): %.1f" % log2((8 * C.d2 ** 2 + 2 * C.V2 + 2 * (Q / 2 ** 11) ** 2 / 12) * (1 - .58) ** 2 / (49 * .13 ** 2)))
print("Opened responses on values: share of positions that open, size of the slope on s2, log2 of the responses at which the error falls to 0.13")
for text, cells, want, size, holds in (("refused ones, by the lock key for bits", 0, 0, 15, lambda s, n: 25.4 < n < 26.4), ("control: passed ones", 0, 1, 15, lambda s, n: abs(s) < .5),
                                       ("on a number told 52 cells lower, at the edge of the circle", 52, 1, 13, lambda s, n: n < 22), ("49 cells lower, and moved by the lock key for bits", 49, 0, 13, lambda s, n: n < 21)):
    a = leaning(C, cells, want, 2 ** size); print("  %s, from 2^%d: %.2f, %.1f%s" % (text, size, a[0], abs(a[1]), ", %.1f" % a[2] if abs(a[1]) > .5 else ""), flush=True); ok.append(holds(*a[1:]))
print("each play works and each control fails:", all(ok))
sys.exit(0 if all(ok) else 1)
