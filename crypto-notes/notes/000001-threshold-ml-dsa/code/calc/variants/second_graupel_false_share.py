"""A false share beside true pair keys gives Graupel's key (proofs/second-committees.md, section 5), at the sizes of the specification.

Run: python3 second_graupel_false_share.py   (numpy, cryptography, mpmath, pycryptodomex; about seven minutes and 1.7 GB)
Hosts and messages are those of _second_graupel_sized.py, which says what is real and what is ideal. A blind write replaces the share of honest holder 1 and leaves the rest of its record, on hosts that test no checksum at a load.
T - 1 other holders are corrupt. The move lies outside the model, where a writer to a store counts as corrupting its party, and duty (K) bars it. It runs through resharing alone, and no batch is used.
The dealers pass all tests and deal a/b times the opening key plus a known vector, for a fraction a/b that their numbers fix. So the public lists show a/b times a weighted sum of the errors of the zero rows, plus the blinds.
Times b this is a small integer, and modulo b the blinds drop out. If b passes twice the size of the sum, each list gives one exact equation on the key. R5 ends each such run, and the operators tell the request again.
"""
from fractions import Fraction
from itertools import combinations, product
from math import log2, prod

from _second_graupel_sized import *
from _solve_modulo import mm, red, solve

ring_ = importlib.import_module("ring")
P0 = PRIMES[0]
bad = []


def check(text, ok):
    bad.append(not ok)
    print("ok  " if ok else "FAIL", text, flush=True)


def factor(i, S, C): return 1 - prod(Fraction(j, j - i) for j in S if j != i) * prod(Fraction(j - i, j) for j in C)


class Reader:
    """What the adversary forms from the lists, the table, its own shares and the value that it wrote."""

    def __init__(a, K, S, C, written):
        a.K, a.L, a.f = K, K.net.tables[K.gk[-64:]], factor(1, S, C)
        a.rest = through({0: 0 * written, **{j: K.rec(j)["share"] for j in C}}, 1)      # the true share of holder 1 is this plus a multiple of the key
        a.zero, a.known = phases(a.L, 0 * written), phases(a.L, lag(S, 1) * (written - a.rest) % PC)
        k = ring_.ctx(0)
        a.back, a.mix = red(ml.intt_mod(np.eye(256, dtype=np.int64), P0, k.zetas).T.astype(float), P0), red((np.kron(np.array(k.M7i, object), np.array(k.M11i, object)) % P0).T.astype(float), P0)

    def sums(a, m):
        """The weights of this run, and the weighted sums of errors modulo the denominator."""
        wt, n, d = weights(m.rid, b"".join(m.fresh)), a.f.numerator, a.f.denominator
        zero = lift(weighed(wt, a.zero))
        return wt, zero, [centred(centred(d * (v - k) + n * z) * pow(n, -1, d), d) for v, k, z in zip(lift(through({i: m.listed[i] for i in (1, 2)}, 0)), lift(weighed(wt, a.known)), zero)]

    def rows(a, m):
        """Forty equations modulo the first prime, on the key in evaluation form."""
        wt, zero, e = a.sums(m)
        u = red(wt.reshape(-1, 256).astype(float) @ a.back, P0).reshape(BL * 3, 60, 256).transpose(1, 0, 2).reshape(60, -1)
        u = mm(a.mix, u, P0).reshape(60, BL, 3, 256).astype(np.int64)
        row = sum(u[:, :, z] * a.L.rows["zero"][z][1][0][:, None] % P0 for z in range(3)).transpose(1, 0, 2).reshape(BL, DEG)
        return red(np.concatenate([row, np.array([[(x - y) % P0] for x, y in zip(e, zero)])], 1).astype(float), P0)


def true_sums(wt): return [centred(v) for v in lift(weighed(wt, phases(born("one")[1], born("one")[0]["ok"].reshape(1, DEG) % PC)))]      # a judge


def start(seed, T, N, C, S, write=True, drop=("the checksum at a load",)):
    """A dealt key, a known value that is written over the share of holder 1, and a move to an honest list 2 of 2."""
    net = World(seed, drop)
    K, x = scene(net, C, T, N), net.rng.integers(0, PC, (6, DEG))
    write and K.hosts[0].overwrite(K.at(1), x)
    return K, x, Move(K, machines(net, "B", 2), 2, S)


def best(T):
    """The largest denominator at T of 2T - 1, with the T honest holders as dealers."""
    N = range(1, 2 * T)
    return max(factor(i, S, set(N) - set(S)).denominator for S in combinations(N, T) for i in S)


def failed(m):
    """One run. True if all dealt, all listed and R5 refused."""
    m.dealt, k = {}, len(m.net.refused)
    return not m.whole() and m.listed is not None and [x[2] for x in m.net.refused[k:]] == ["R5"] * 2


odd, even = list(range(1, 14, 2)), list(range(2, 13, 2))
size = 6 * 4.53 * (3 * DEG * (256**2 - 1) / 12) ** .5
print("this reading needs a denominator above twice six deviations of a weighted sum of errors, 2^%.1f" % log2(2 * size))
print("largest denominators: " + ", ".join("%d of %d: 2^%.1f" % (T, 2 * T - 1, log2(best(T))) for T in range(2, 7)) + "; one choice at 7 of 13: 2^%.1f, at 17 of 25: 2^%.1f" % (
    log2(factor(1, odd, even).denominator), log2(factor(1, [*range(1, 18, 2), *range(18, 26)], [*range(2, 17, 2), *range(18, 26)]).denominator)))

K, x, m = start(1, 7, 13, even, odd, False)
done = m.whole()
wt, _, e = Reader(K, odd, even, x).sums(m)
check("control, 7 of 13 with no write: the move ends well, and the same reading gives none of the 40 sums", done and not any(a == b for a, b in zip(e, true_sums(wt))))

K, x, m = start(6, 7, 13, even, odd, drop=())
check("control, the write on hosts that test the checksum: holder 1 refuses at admission", 1 not in m.tell(*odd).first and [x[2] for x in K.net.refused] == ["the checksum at a load"])

net = World(2)
K = scene(net, even, 7, 13)
K.hosts[0].lose(K.at(1))
F = planted(K, K.com, K.hosts, (1,))
m = Move(K, machines(net, "B", 2), 2, odd).tell(*odd).join()
one = m.deal(1, {j: m.forged(j, 1, F.dealer.pair[j][0])[j] for j in odd[1:]})
check("control, a false share in a record of a second dealer, so with other pair keys: the six true dealers refuse at step 2, and nobody lists", F.took[1] and one and not any(m.deal(j) for j in odd[1:]) and not m.lists()
      and [x[2] for x in net.refused] == ["tags among dealers"] * 6 + ["tags on a dealing"] * 2)

K, x, m = start(3, 2, 3, [3], [1, 2])
ok = failed(m)
wt, _, e = Reader(K, [1, 2], [3], x).sums(m)
check("2 of 3 with holder 3 corrupt, a known share: the same reading gives the 40 sums modulo 3 only", ok and e == [centred(v, 3) for v in true_sums(wt)])


def holes(write, runs=3, h=8):
    """Before each run zeros go over the next h values of the share. The values of the key that fit the lists, or the number of guesses that fit if it is not 1."""
    K, _, m = start(4, 2, 3, [3], [1, 2], False)
    a, found = Reader(K, [1, 2], [3], np.zeros((6, DEG), np.int64)), []
    for n in range(h, h * runs + 1, h):
        write and K.hosts[0].overwrite(K.at(1), 0, n)
        assert failed(m) if write else m.whole()
        wt = weights(m.rid, b"".join(m.fresh))[:4]
        moved = lambda x: np.array(lift((weighed(wt, phases(a.L, x)) - weighed(wt, a.zero)) % PC), object)
        unit = lambda c: moved(np.where(np.arange(DEG) == c, lag([1, 2], 1) * lag([0, 3], 0, 1) % PC, 0))
        left = np.array(lift(through(m.listed, 0)[:, :4]), object) + moved(lag([1, 2], 1) * a.rest * (np.arange(DEG) < n) % PC) + sum(s * unit(c) for c, s in enumerate(found))
        cols = [unit(c) for c in range(n - h, n)]
        fit = [t for t in product((-1, 0, 1), repeat=h) if all(abs(centred(v)) < 2**85 for v in left + sum(s * c for s, c in zip(t, cols)))]
        if len(fit) != 1:
            return len(fit)
        found += fit[0]
    return found


check("2 of 3, zeros over 8 more values of the share before each run: three runs give 24 of the 15,360 values of the key (1,920 writes and runs at this rate)", holes(True) == born("one")[0]["ok"].ravel()[:24].tolist())
check("control, no write: the move ends well, and no guess fits", holes(False, 1) == 0)

K, x, m = start(5, 7, 13, even, odd)
a, A, ok = Reader(K, odd, even, x), np.zeros((DEG, DEG + 1), np.int32), True
for n in range(DEG // BL):
    ok = ok and failed(m)
    A[BL * n:BL * (n + 1)] = a.rows(m)
check("7 of 13 with the six even holders corrupt, a known share at holder 1: the seven odd holders pass step 2 and deal, and R5 refuses in each of %d runs" % (DEG // BL), ok)
guess = centred(ring_.coef_R2(solve(A, P0).reshape(60, 256), 0), P0).reshape(1, DEG)
check("the %d equations give the opening key, and OpenSSL accepts a signature on a fresh message" % DEG, the_key(K, guess))
sys.exit(any(bad))
