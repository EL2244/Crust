"""Graupel, two honest builds that round Switch differently: without the second halves in LockHash they give the opening key.

Run: python3 attacks-graupel-switch.py   (about four minutes on four cores)
Parties: those of _graupel.py on the ring of the specification. Two honest signers run unequal builds, and the adversary
holds the coordinator and T - 1 shares. Corrupt signers act as one, and the coordinator returns the true v.
Rule: LockHash names the second halves of the five outputs of Switch (specs/graupel.md, sections 12.1 and 12.3).
Builds: "exact" divides by Q' with the centred remainder. "fast" takes the sum of the two terms of the Chinese remainder
theorem with no correction, a value in [0, 2 Q'). "slip" is exact but adds 1 to the second half of the fifth output.
Move: the pads cancel, and on an accepted attempt the two messages sum to a third of the short vector
I = sum P^j B_j (D0_j + D1_j ok) modulo Q, for the public differences D of the outputs. So each coordinate shows I
modulo 3, also under the unlock symbols. Elimination over three elements gives the ternary ok.
The third comes from the numbers of the honest and corrupt parties, and numbers that give an integer show nothing.
"""
from multiprocessing import Pool

from _graupel_builds import *

MESSAGE = b"approved"


class Fast(Build):
    name = "fast"

    @staticmethod
    def remainder(y29, y30):
        a, b = QS[29], QS[30]
        return y29 * pow(b, -1, a) % a * b + y30 * pow(a, -1, b) % b * a


class Slip(Build):
    name = "slip"

    def products(self, loaded, B, k, cv, hv, v):
        cts, halves = EXACT.products(loaded, B, k, cv, hv, v)
        c1 = (cts[4][1] + 1) % MODS
        return cts[:4] + [(cts[4][0], c1)], halves[:4] + [Hash("ciphertext-half", pack_q(loaded.ring.co(c1)))]


class Setting:
    def __init__(self, T, N, honest, corrupt, signing):
        self.deal, self.honest, self.corrupt, self.signing = Deal(T, N, "switch"), honest, corrupt, signing
        self.S, self.deal.loaded.products, self.deal.loaded.ev.values = sorted(honest + signing), Memo(14), Memo(7)
        self.alpha = weights(honest[1], self.S, corrupt)[0]

    def batch(self, n, build, drop):
        """One batch of one block. For each attempt: rows on ok with their values modulo 3 and the count of thirds that
        are not zero, or None if the sum lies near no thirds."""
        deal, R, S, builds = self.deal, self.deal.ring, self.S, dict(zip(self.honest, (EXACT, build)))
        honest = {i: deal.party(i, source=Source(f"{i}, {n}"), build=b, drop=drop) for i, b in builds.items()}
        corrupt = crowd(deal, self.signing, f"corrupt, {n}") if self.signing else {}
        held = {c: deal.party(c) for c in self.corrupt}
        co, out = Coordinator(deal.group), []
        one, two, _ = prepare(co, {**corrupt, **honest})
        tid = Hash("task", co.task(1, S))
        pieces = b"".join(G("coin-piece", tid, i, two[i]).read(64) for i in S)
        B = deal.loaded.ev.evaluate(G("block", G("coin", tid, bytes(S), co.relay(one), pieces).read(64), 0).read(48))
        v, view3, sent = run_to_R3(co, honest, corrupt, range(7), MESSAGE)
        for j in v:
            cv, hv = deal.loaded.ev.ct_v(B, j, co.picked[j][3])
            made = {i: b.products(deal.loaded, B, j, cv, hv, v[j]) for i, b in builds.items()}
            matrices, count = EXACT.matrices(co.bid, j, co.picked[j][2], v[j], len(S)), lock_shape(len(S))[1] * len(S)
            y, known = sum(co.parts(j, sent[i])[0] for i in honest), [0] * 5
            for i in honest:
                src = hv if drop else Hash("lock-ciphertexts", hv, *made[i][1])
                for c in self.signing:
                    held[c].b = dict(S=S)
                    y = y + held[c].pad("pad-lock", view3, j, src, LOCK_MOD, count, [i])
                alpha, of = weights(i, S, self.corrupt)
                part = sum(R.mul(held[c].ok, residues(w)) for c, w in of.items()) % MODS
                first = residues((i == S[0]) - alpha)
                known = [(x + R.mul(ct[1], part) + R.mul(ct[0], first)) % MODS for x, ct in zip(known, made[i][0])]
            step = LOCK_MOD >> lock_shape(len(S))[0]
            y = (y - fractions(lock_map(R, [R.co(x) for x in known], matrices, count), LOCK_MOD)) % step * 3 / step
            if np.cos(2 * np.pi * y).mean() < 0.3:
                out.append(None)
                continue
            sure = np.abs(y - np.rint(y)) < 0.28
            third = np.rint(y[sure]).astype(np.int64) * step * pow(LOCK_MOD, -1, 3) % 3
            rows, value = 0, -third * (Q % 3) * pow(self.alpha.numerator, -1, 3)
            for x, a, b in zip(matrices, *(m[0] for m in made.values())):
                d0, d1 = (centred(R.co1((b[h][0] - a[h][0]) % QS[0], 0), QS[0]) for h in range(2))
                x = centred(lock_rows(x, R.c, count), 3)[sure].astype(np.float32)
                value = value - (x @ d0[:, :16].ravel().astype(np.float32)).astype(np.int64)
                rows = rows + (x @ product_rows(STRUCTURE, d1, range(16)) if d1.any() else 0)
            rows = np.broadcast_to(rows, (sure.sum(), R.n)).astype(np.int16)
            out.append((planes(np.hstack([rows, value[:, None].astype(np.int16)])), int((third > 0).sum())))
        return out


def work(setting, n, build, drop):
    return SETTINGS[setting].batch(n, BUILDS[build], drop)


def signs(deal, S, builds, drop):
    parties, co = {i: deal.party(i, build=b, drop=drop) for i, b in zip(S, builds)}, Coordinator(deal.group)
    prepare(co, parties, 2)
    v, sent = session(co, parties, range(14), MESSAGE)
    return sum(stock_accepts(deal.pk, MESSAGE, s) for s in (co.finish(j, sent) for j in v) if s), len(v)


def take(name, build, drop, enough, most=100):
    runs, got = gather(POOL, work, [(name, n, build, drop) for n in range(most)], enough, 4)
    return runs, len(got), sum(x[1] for x in got), np.concatenate([x[0] for x in got]) if got else None


BUILDS, DROP, MANY, TWO = {"exact": EXACT, "fast": Fast(), "slip": Slip()}, ["lock halves"], [2, 3, *range(5, 18)], "signers 1 and 2 of 3, party 3 corrupt and silent"
SETTINGS = {"17 signers, all but 1 and 4 corrupt": Setting(16, 17, [1, 4], MANY, MANY), TWO: Setting(2, 3, [1, 2], [3], []),
            "signers 2 and 3 of 3, party 1 corrupt and silent": Setting(2, 3, [2, 3], [1], [])}
STRUCTURE = structure(Ring(60))
print("signatures of two signers on the fast build: %d of %d attempts" % signs(SETTINGS[TWO].deal, [1, 2], [BUILDS["fast"]] * 2, []))
print("signatures of two signers on unequal builds, under all rules: %d of %d attempts" % signs(SETTINGS[TWO].deal, [1, 2], [EXACT, BUILDS["fast"]], []))
with Pool(4) as POOL:
    for name, s in SETTINGS.items():
        n, ok, three = s.deal.ring.n, s.deal.secret["ok"], lambda got: len(got) == 3
        if s.alpha.denominator == 1:
            runs, read, thirds, _ = take(name, "fast", DROP, three, 4)
            assert read
            report("limit", f"{name}, weight {s.alpha}, exact and fast, rule dropped: {thirds} thirds other than zero in {read} accepted attempts", thirds)
            continue
        runs, read, _, _ = take(name, "fast", [], len, 4)
        report("control", f"{name}, exact and fast, under all rules: thirds show in {read} of {runs} attempts", read)
        runs, read, thirds, _ = take(name, "exact", DROP, three, 4)
        assert read
        report("control", f"{name}, equal builds, rule dropped: {thirds} thirds other than zero in {read} accepted attempts", thirds)
        runs, read, _, rows = take(name, "fast", DROP, lambda got: sum(len(x[0]) for x in got) >= n + 20)
        rank, agree, x = solve3(rows, n)
        print(f"{name}, weight {s.alpha}, exact and fast, rule dropped: {len(rows)} rows from {read} of {runs} attempts, rank {rank}, "
              f"all rows agree: {agree}, wrong values of ok: {(x != ok.ravel()).sum()}")
        report("play", f"{name}: after {runs} attempts s1 signs a new message for the stock verifier",
               forges(s.deal.pk, s1_from_ok(s.deal.loaded, x.reshape(ok.shape))))
    for need in (7, 8):
        runs, read, _, rows = take(TWO, "slip", DROP, lambda got: len(got) == need)
        rank, agree, x = solve3(rows, n)
        ok = SETTINGS[TWO].deal.secret["ok"]
        report("play" if need == 8 else "count", f"{TWO}, exact and slip, rule dropped: {len(rows)} rows from {read} of {runs} attempts, "
               f"rank {rank}; the 960 values of ok at X^0 to X^15", (x.reshape(ok.shape)[:, :16] == ok[:, :16]).all())
