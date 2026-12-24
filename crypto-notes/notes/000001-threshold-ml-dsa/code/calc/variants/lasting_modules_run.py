#!/usr/bin/env python3
"""The set-up of proofs/glaze-lasting-setup-modules.md at the constants of its Table 2 (rank 18, 17 of 25), and sessions on its store with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_modules_run.py   (from code/calc/variants; needs a C compiler and packages of ../requirements.txt, numba among them; about seven minutes on one thread; --times adds seconds on stderr)

All 25 parties make key, square, all 300 sets of base transfers and both matrices, and one checker tests each proof. Runs, trees and rows are not run: the tie reads the shares themselves,
and sessions take rows that are dealt from the shares. _lasting_modules_full_steps.py, _lasting_full.py and _lasting_whole.py say what else is cut or ideal.
"""
import sys
from functools import cache
from math import erfc, sqrt

import _lasting_whole as whole
from _lasting_modules import parts
from _lasting_modules_full_steps import *

good = []


def check(text, ok):
    good.append(bool(ok))
    print("ok  " if ok else "FAIL", text, flush=True)


def control(text, got, want): check("control, %s: refused at %s" % (text, got), got == want)
total = lambda xs: reduce(wadd, xs)
share = lambda names: ", ".join("%s %.2f" % (k, v) for k, v in ROOM.items() if k.startswith(names))

with meter("upload"):
    M = [Member(i, "run") for i in range(N)]
    drawn = [m.draw() for m in M]
r = [gather(drawn, j) for j in range(N)]
sums = read(total([m.main.sent for m in M]), F.cut, N)
with meter("tests", 1):
    toss = Toss("run")
    fits = toss.blocks()
    toss.second()
check("G1 holds; squared norms over their caps: " + share("G1"), fits)
with meter("tests"):
    own = all([m.project(toss.pi) for m in M])
    z = [total([m.main.z[e] for m in M]) for e in (0, 1)]
    first = [m.claims(toss)[0] for m in M]
    own &= not any(test_sums(m, z, sums, first, toss) for m in M)
    own &= not any(test_handed(x, x.z, c, toss) for m in M for x, c in [*zip(m.pair.values(), m.listed[1:]), *[(m.keys, m.listed[-2])] * len(m.hold)])
check("own tests, G2 and G3 hold at all 25 parties and 300 pairs; largest shares of the bounds: " + share("own"), own)
print("sums less the own part:", share("G2"))
length = lambda x: log2(np.linalg.norm(real(x)))
print("log2 lengths of the lists, as sums over 24 parties or for one sender, beside those that G2 bounds:", ", ".join("%.1f; %.1f" % x for x in zip(
    [length(total([m.main.secrets for m in M[1:]])), length(total([m.main.phase for m in M[1:]])), *[length(getattr(x, y)) for x in (M[0].lists()[1], M[0].keys) for y in ("secrets", "phase")]],
    [log2(b * (N - 1 if e < 2 else 1)) / 2 - log2(5) for e, b in enumerate(F.bound)])))

one, two_ = Code(F.k1, F.opened), Code(F.k2, F.opened)
beta = ints(uniform(len(M[0].listed), "beta"))
with meter("check", 1):
    w1 = one.spread(toss.weights(beta))
verdicts = [prove(m, one, m.first(), w1, beta.dot(m.listed), "first") for m in M]
check("all 25 proofs on first matrices of %d values pass" % len(M[0].first()), not any(verdicts))

with meter("products", 1):
    hat = forward(sums)
with meter("products"):
    opened, rest = rounded(read(total([m.product(hat[:K], hat[K:]) for m in M]), F.open_cut, N), F.step)
    moved = reduce(add, [m.move(r[m.i]) for m in M])
sk = sum(m.s for m in M).reshape(K, DEG)
key = forward(of64(sk))
tr, lifts = real(centre(backward(mul(key[FIRST], key[SECOND])))).astype(np.int64).reshape(-1), np.zeros(F.tri, np.int64)
for m in M:
    lifts[m.mine] += real(m.w).astype(np.int64)
check("all %d opened products are the square plus the masks; rounding drops %.3f in deviation and %.2f at most, of 0.5; the largest entry is %.2f of its range"
      % (F.tri, rest.std(), abs(rest).max(), abs(opened).max() / 2.0 ** (131 - F.step)), (opened == tr + lifts).all())
print("as normal values: a false entry %.0e, a wrap %.0e; the key has the deviation %.1f and its square entries up to 2^%.1f"
      % (F.tri * erfc(0.5 / rest.std() / sqrt(2)), F.tri * erfc(2.0 ** (131 - F.step) / opened.std() / sqrt(2)), sk.std(), log2(abs(tr).max())))
fit, off = 0, []
for h in M:
    for j in h.grow:
        g = M[j]
        with meter("products"):
            keys, handed = g.hand(h.i, h.pair[j].own)
            v, got, bits, d = h.take(j, g.keys.own, handed)
        D = wide(g.D)[:, None] % PRIME
        fit += int(((keys + (bits - d) * D) % PRIME == got).all(0).sum())
        off.append((((v - STEP2 * got + Q // 2) % Q - Q // 2) / STEP2).astype(float))
off = np.array(off)
check("all %d base transfers fit; rounding drops %.3f in deviation and %.2f at most, of 0.5, so a miss has %.0e as normal values" % (fit, off.std(), abs(off).max(), off.size * erfc(0.5 / off.std() / sqrt(2))), fit == 300 * BASE)
stored = lambda r, moved: [add(add(x, moved), join(zeros(F.n), of64(opened))) for x in r]
shares = stored(r, moved)
rng, v = np.random.default_rng(1), join(of64(sk), of64(tr))
rebuilt = lambda S, f: reduce(lambda o, x: axpy(o, *x), zip(weight([j + 1 for j in S], 0), [f[j] for j in S]), zeros(len(v)))
check("five random sets of 17 rebuild key and square, and a set of 16 does not", all((rebuilt(rng.choice(N, T, False).tolist(), shares) == v).all() for _ in range(5)) and (rebuilt(range(T - 1), shares) != v).any())

omega, omega0, (b1, *word) = uniform(F.n, "omega"), uniform(F.n, "omega0"), ints(uniform(1 + N - T, "toss A"))
dual = [LAM[j] * (j + 1) * sum(c * (j + 1) ** e for e, c in enumerate(word)) % Q for j in range(N)]
rho = [(dot(omega, of64(m.s).reshape(-1, 3)) + m.Yt) % Q for m in M]
tied = lambda f: (sum(LAM[j] * dot(omega, f[j][:F.n]) + dual[j] * dot(omega0, f[j][:F.n]) + M[j].Yt for j in range(N)) - sum(rho)) % Q == 0
with meter("check", 1):
    w2 = two_.spread(join(axpy(omega.copy(), b1, toss.omega), fe([b1, 1])))
check("the tie holds, and all 25 proofs on second matrices pass", tied(shares) and not any([prove(m, two_, m.second(), w2, b1 * m.listed[-1] + rho[m.i], "second") for m in M]))
model = parts(F)
mean = {k: sum(m.sent[k] for m in M) / N for k in ("square", "pairs", "proofs", "shares")}
check("bytes sent in the mean, counted; by the costs script: " + ", ".join("%s %d; %d" % (k, x, model[k][0]) for k, x in mean.items()), all(abs(x / model[k][0] - 1) < 0.005 for k, x in mean.items()))
done = sum(WORK.values())
print("work of a party with 16 checks of each proof, in millions: products modulo Q %.0f (%s); ring products %.3f; transforms of 256 values %.4f; table draws %.0f; bytes hashed for matrices %.0f"
      % (done[0] / 1e6, ", ".join("%s %.0f" % (k, x[0] / 1e6) for k, x in WORK.items()), done[1] / 1e6, done[2] / 1e6, done[3] / 1e6, done[4] / 1e6))
streams = 16 * done[3] + 64 * F.sizes[1] + 16.5 * ((N - 1) * (2 * F.tri + F.n + 2 * BATCH) + R1 * R1 * DEG)
print("streams that a build would expand for these steps, at 16 bytes a table draw: %.2f GB" % (streams / 1e9))
if "--times" in sys.argv:
    print("seconds of a party: %.1f (%s)" % (done[5], ", ".join("%s %.2f" % (k, x[5]) for k, x in WORK.items())), file=sys.stderr)

cheat, judge, far, near = M[-1], M[0], 2**80, 2**76      # both pass the lengths that G2 bounds, and their projections fit the bits of z
bump = lambda x, by: add(x, join(fe([by]), zeros(x.size // 3 - 1)).reshape(x.shape))
shifted = bump(sums, far)
control("a sum of samples that is shifted by 2^80", test_sums(judge, z, shifted, first, toss), "G3")
followed = [z[0], wadd(z[1], words([far * int(x) % 2**128 for x in toss.pi.m[:, 0]], 2))]
control("the same with its true projection", test_sums(judge, followed, shifted, first, toss), "G2")
check("this projection fits its bits and meets G3", abs(real(followed[1])).max() < N * 2.0 ** (ZBITS[1] - 1)
      and (sum(first[1:]) - target(toss, [wsub(followed[e], judge.main.z[e]) for e in (0, 1)], sub(shifted, judge.main.own))) % Q == 0)
gap = (target(toss, [wsub(z[e], judge.main.z[e]) for e in (0, 1)], sub(shifted, judge.main.own)) - sum(first[1:])) % Q
lied = first[:-1] + [(first[-1] + gap) % Q]
check("a cheater's listed value can take up the shift, so that G3 passes", test_sums(judge, z, shifted, lied, toss) is None)
args = cheat, one, cheat.first(), w1, beta.dot(cheat.listed) + beta[0] * gap, "first"
control("this false claim under the true answer", prove(*args), "sum")
control("an answer that is moved to fit the false sum", prove(*args, lie=lambda x, a: (a[0], bump(a[1], beta[0] * gap * pow(F.k1, -1, Q)))), "second formula")


def forged(x, a):
    x.v[-1] = add(x.v[-1], fe([beta[0] * gap * pow(F.k1, -1, Q)] * x.v.shape[1]))
    return a[0], bump(a[1], beta[0] * gap * pow(F.k1, -1, Q))


control("the same with the mask changed after the root", prove(*args, lie=forged), "path")
control("a false first polynomial", prove(judge, two_, judge.second(), w2, b1 * judge.listed[-1] + rho[0], "second", lie=lambda x, a: (bump(a[0], 1), a[1])), "first formula")
control("another piece in the second matrix", prove(judge, two_, bump(judge.second(), 1), w2, b1 * judge.listed[-1] + rho[0] + ints(omega[0])[0], "second"), "sum")
x = cheat.pair[cheat.grow[0]]
kept, value = x.z, cheat.listed[1]
x.send(bump(x.own, near))
control("a holder's sample with noise of 2^76", test_handed(x, kept, value, toss), "G3")
x.project(toss.pi, 5)
control("the same with its true projection", test_handed(x, x.z, value, toss), "G2")
check("this projection fits its bits and meets G3", abs(real(x.z[1])).max() < 2.0 ** (ZBITS[3] - 1) and target(toss, x.z, read(x.sent, x.c, 1)) == value)


def digit(place):
    """The cheater adds 1 to this coefficient of its first digit, and forms samples, projections and listed value on the result. The matrix has a place for the constant only."""
    y, old = zeros(TAU, R1, DEG), cheat.keys
    y[0, 0, place] = fe([1])[0]
    secrets = wadd(old.secrets, words([place == 0] + [0] * (len(old.secrets) - 1), 2))
    cheat.keys = x = Lists(4, secrets, add(old.maps, right(forward(y), tight(y[:, 0]), STEP2)), F.pair_noise, F.pair_cut, cheat.name, 5)
    x.project(toss.pi)
    listed = [*cheat.listed[:-2], x.claim(toss), cheat.listed[-1]]
    out = test_handed(x, x.z, listed[-2], toss) or prove(cheat, one, cheat.first(), w1, beta.dot(listed), "first")
    cheat.keys = old
    return out


check("another constant digit passes G2, G3 and the first proof", digit(0) is None)
control("a grower's digit that is no constant, which passes G2 and G3", digit(1), "sum")
control("an offset in one share of the key", "G5" * (not tied([bump(shares[0], 1)] + shares[1:])), "G5")
higher = [gather(drawn[:-1] + [x], j) for x in [cheat.draw(1)] for j in range(N)]
higher = stored(higher, reduce(add, [m.move(higher[m.i]) for m in M]))
check("drawn polynomials of degree T still give the true sum over all 25", sum(LAM[j] * ints(higher[j][0])[0] for j in range(N)) % Q == int(sk[0, 0]) % Q)
control("these shares", "G5" * (not tied(higher)), "G5")
control("an error in the moved sum", "G5" * (not tied(stored(r, bump(moved, 1)))), "G5")
tries = [Signs(F.sizes[3], "more", i) for i in range(200)]
top = lambda a, b: max(np.linalg.eigvalsh(p.gram(a, b).astype(float))[-1] for p in tries) / cap(b - a)
print("G1 on 200 more matrices, largest share of the cap: %.2f, %.2f, %.2f and %.2f on 10, 256, 4,608 and 4,864 columns" % (top(0, TAU), top(0, DEG), top(DEG, F.sizes[2]), top(0, F.sizes[3])))
del M, tries, toss, higher, shifted, args, cheat, judge, drawn, r, w1, hat


class Store(whole.Disk):
    """The shares of this set-up, with dealt trees and tags."""

    def __init__(k, form, net):
        k.f, k.T, k.N, k.name, k.root = form, T, N, net.rng.bytes(16), net.rng.bytes(32)
        k.share, k.seeds = cache(k.share), cache(k.seeds)

    def share(k, i):
        f = ints(shares[i])
        val = np.transpose(whole.limbs(k.f.rows(f[:k.f.nx]), k.f.size), (1, 0, 2))
        return k.f.ring.to(k.f.cut(f)), tight(val[:, :k.f.split]), tight(val[:, k.f.split:])


net = whole.Net(7)
net.nodes, net.theta, net.room = {}, {}, {}
world, tally = (net, Store(whole.Form("late 256"), net), whole.Group(net.rng)), Counter()
for _ in range(10):
    whole.honest(world, ("late", 19, 2, 2), tally)
check("sessions on this store sign", whole.report(world, tally, 5))
print("all checks and controls hold" if all(good) else "FAILED")
sys.exit(0 if all(good) else 1)
