#!/usr/bin/env python3
"""The test against passing faults in Rime (Table D of proofs/rime.md): its bound, multiples of q and untested flags.
Run: python3 attacks-rime-fault-test.py      (about seven minutes on four cores)

Party 1 is honest. It runs the Python reference with the test, keeps nonces and images in its state, and has one wrong
value in each session, which strikes after Commit. A process starts anew for each session. The coordinator knows the
fault, and it plays party 2 with a made-up commitment. Steering takes the best of the first 512 offsets, since the proof
takes any public score. A judge holds the verdict that Accept gives with no fault."""
from functools import lru_cache
from itertools import combinations
from math import erfc, lcm, log2, sqrt
from multiprocessing import Pool

from _rime_fractions import *


def exact(times, c, x):
    """Products with integers of any size."""
    return times(c, x) if object not in (c.dtype, x.dtype) else sum(c[j] * core.rotate(core.big(x), j) for j in np.flatnonzero(c))


def wrapped(dot, x, y):
    """An inner product whose sum wraps at 64 bits inside each polynomial, as in code/rime/src/arith.rs."""
    return sum((dot(a, b) + 2**63) % 2**64 - 2**63 for a, b in zip(split(x, 256), split(y, 256)))


@lru_cache(64)
def few(_, P, rho, w):
    a0, a1, turns = core.columns(P.suite.level, rho)
    w, r = core.phase(np.frombuffer(w, np.int64)), (core.isqrt(P.hid**2 + P.dsa.tau * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    near = core.excess(r, (turns + core.coarse(w + a1).astype(np.int16)) % 256 - 128).astype(np.float32)
    e = int(np.argmin(np.einsum("ep,ep->e", near, near)))
    return e, w + a1 + core.rotate(a0, e)


def at_zero(size, value):
    x = np.zeros(size, object)
    x[0] = value
    return x


class Tested(sign.Signer):
    """fault is (place, value), and drop names the parts of the test that are left out. Faults on one attempt strike the
    first that has a pick, and those after the flags strike the first response."""
    square = 1152  # six deviations of the first part: 6^2 * 32

    def __init__(self, a, fault=("", 0), drop=(), wrap=False):
        super().__init__(a)
        self.fault, self.drop, self.wrap = fault, drop, wrap

    def nonce(self, s, k):
        if k not in vars(s).setdefault("y", {}):
            s.y[k] = super().nonce(s, k)
            vars(s).setdefault("w", {})[k] = core.image(self.P, self.g.rho, s.y[k])
        return s.y[k]

    def verdicts(self, s):
        coins = lambda k: [core.num(core.F(self.a.key, core.COIN, j, core.H(self.P, b"coin", [s.tk, s.lb, le(k, 2)]))[:8]) for j in range(64)]
        with changed("times", exact), changed("dot", wrapped if self.wrap else lambda dot, x, y: dot(x, y)):
            return np.array([k in s.c and core.accept(self.P, s.c[k], s.share, s.y[k], coins(k)) for k in range(self.P.K)], np.int64)

    def set_flags(self, s, nonces):
        """Steps 13 to 15."""
        P, (place, value), k = self.P, self.fault, min(nonces)
        s.strings, s.c = [p.ctilde if p else bytes(48) for p in s.picks], {j: s.picks[j].c for j in nonces}
        s.lb, s.share = core.H(P, b"challenges", [s.ssid, b"".join(s.strings)]), core.share(P, self.a.pieces, self.i, s.S)
        self.due, self.struck = self.verdicts(s), k
        if place == "challenge":
            s.c[k] = s.c[k] + at_zero(256, value)
        if place == "nonce":
            s.y[k] = s.y[k] + at_zero(P.n1 + P.n2, value)
        if place in self.a.pieces:
            s.share = core.share(P, self.a.pieces | {place: self.a.pieces[place] + at_zero(P.n1 + P.n2, value)}, self.i, s.S)
        if place == "share times":
            s.share = s.share * value
        if place == "second part plus":
            s.share = s.share + value * (np.arange(P.n1 + P.n2) >= P.n1)
        s.flags = self.verdicts(s)
        return core.pack(s.flags, 1)

    def responses(self, s, nonces, wanted):
        """Step 16, with the test on the value to which the masks are then added."""
        P, out, late = self.P, b"", self.fault[0]
        for k in map(int, np.flatnonzero(wanted)):
            L = 1 if late == "L" else P.L
            if late == "string":
                s.strings[k] = xor(s.strings[k], b"\1")
            if late == "wiped nonce":
                s.y[k] = 0 * s.y[k]
            with changed("times", exact):
                z = ((late != "skipped nonce") * s.y[k][:P.n1] + core.times(s.c[k], s.share[:P.n1]) * pow(L, -1, q)) % q
                core.require(not (why := self.refuses(s, k, z, L)), why)
            for j in set(s.S) - {self.i}:
                z = z + (1 if j > self.i else -1) * core.mask(P, self.a.pair[j], self.i, j, core.H(P, b"mask", [s.lb, le(k, 2)]))
            out, late = out + core.pack_mod_q((z % q).astype(np.int64)), ""
        return out

    def refuses(self, s, k, z, read):
        """The tests of Table D. Gives the name of the first that fails."""
        P, g, n1, y, share = self.P, self.g, self.P.n1, s.y[k], s.share
        L, strings = lcm(*range(1, min(P.T, P.N - P.T + 1) + 1)), list(s.strings)
        c = fips.sample_in_ball(65, strings[k])
        one = core.centred(L * z % q) if "first part" in self.drop else L * y[:n1] + core.times(c, share[:n1])
        both = np.concatenate([one, L * y[n1:] + core.times(c, share[n1:] // 4)])
        sets = [U for U in combinations(range(1, P.N + 1), P.T - 1) if self.i not in U]
        goal = L * s.w[k] + core.times(c, sum(L // len(set(s.S) - set(U)) * g.images[U] for U in sets) % q)
        rows = {"L": L == read, "lb": core.H(P, b"challenges", [s.ssid, b"".join(strings)]) == s.lb, "equal c": (c == s.c[k]).all(),
                "tie to z": not ((one - L * z) % q).any(), "four divides": not (share[n1:] % 4).any(),
                "bound": np.abs(both).max() <= L * core.isqrt(self.square * P.places[0].V),
                "image": not ((core.image(P, g.rho, (both % q).astype(np.int64)) - goal) % q).any()}
        return next((name for name, holds in rows.items() if not holds and name not in self.drop), "")


def up_to_sign(key, x, name):
    """Offer, Commit and Reveal of party 1 beside a made-up party 2. Gives the coordinator and the Sign request."""
    sd = fresh(f"{name}/sd", 48)
    cm, pad = sign.commitment(key.g, 2, sd)
    co = sign.Session(key.g, {1: x.offer(fresh(f"{name}/offer", 48)), 2: bytes(64)})
    asks = co.commit_requests({i: fresh(f"{name}/salt") for i in (1, 2)})
    co.take_commitments({1: x.commit(asks[1], fresh(f"{name}/next", 48)), 2: cm + core.pack(pad, 10) + bytes(64)})
    return co, co.sign_requests({1: x.reveal(co.reveal_requests(b"", b"approved")[1], yes), 2: sd})[1]


def struck(job):
    """One session of suite 1 at 2 of 3. Gives the refusal, or the responses that left, with those on the first attempt, and those that Accept refuses with no fault."""
    fault, drop, wrap, square, n = job
    key = born(1, 2, 3)
    x = Tested(key.shares[1], fault, drop, wrap)
    x.square = square
    with changed("_best_offset", few):
        co, ask = up_to_sign(key, x, n)
        try:
            got = responses(key.P, x.sign(ask))
        except Abort as e:
            return str(e), 0, 0, 0
    return "", len(got), x.struck in got, sum(not x.due[k] for k in got)


def flag(job):
    """One session of suite 2 at 2 of 2, which ends after the flags. Gives challenge and flag of the first attempt with a pick, and all verdicts."""
    fault, fewer, n = job
    key = born(34, 2, 2, "key", fewer)
    x = Tested(key.shares[1], fault)
    with changed("_best_offset", few):
        co, ask = up_to_sign(key, x, n)
        flags = core.unpack(x.sign(ask), 1)[:fewer]
    return co.picks[x.struck].c.astype(np.int8), int(flags[x.struck]), flags, x.due


def fitted(rows, size, P):
    """A flag is 1 with chance about min(1, exp(-(ln M + slope (c s)_0))). A logistic fit, scaled to the known variance of
    a piece and rounded, gives a start. Steps of 1 in single coefficients then raise the likelihood under that law."""
    C = np.array([core.conj(c.astype(np.int64)) for c, *_ in rows])
    flags, place = np.array([f for _, f, *_ in rows]), P.places[0]
    slope, shift, s, F = 2 * P.L * size / place.Z, place.lnMZ / place.Z, np.zeros(256), C.astype(float)
    for _ in range(30):
        p = 1 / (1 + np.exp(np.clip(((F @ s) * slope + shift - 0.7) / 0.6, -30, 30)))
        s = s - np.linalg.solve((F.T * (p * (1 - p) + 1e-4)) @ F * slope / 0.6 + 1e-3 * np.eye(256), F.T @ (flags - p)) / 2
    s = np.clip(np.rint(s * sqrt(20 / 3) / s.std()), -4, 4).astype(np.int64)
    spread = np.array([-2.0, -1.0, 0.0, 1.0, 2.0]) * 0.05  # the other terms of the exponent
    law = np.clip(np.exp(-np.maximum(shift + slope * np.arange(-200, 201)[:, None] + spread, 0)) @ [0.06, 0.24, 0.4, 0.24, 0.06], 1e-4, 1 - 1e-4)
    score, w, moved = np.log(np.stack([1 - law, law])), C @ s + 200, True
    while moved:
        moved = False
        for j in range(256):
            at = np.flatnonzero(C[:, j])
            for step in (1, -1):
                if abs(s[j] + step) <= 4 and (score[flags[at], w[at] + step * C[at, j]] - score[flags[at], w[at]]).sum() > 0:
                    s[j], w[at], moved = s[j] + step, w[at] + step * C[at, j], True
    return s


def multiple(rest):
    """The least positive multiple of q that is rest modulo 2^64."""
    return rest * pow(q, -1, 2**64) % 2**64 * q


if __name__ == "__main__":
    born(1, 2, 3), born(34, 2, 2, "key", 3), born(34, 2, 2, "key", 5)
    pool = Pool(4)
    print("The bound L B of the test, for B at six deviations, over the rows of suites 1 to 8, 11, 12, 15 and 17 to 19. The MSIS instance of Table 2 has the bounds 1,048,182 and 1,047,554")
    rows = [P for b in (*range(1, 9), 11, 12, 143, 145, 146, 147) for N in range(2, 17) for T in range(2, N + 1) if (P := suites.params(suites.suite_of(b), T, N))]
    for L in sorted({P.L for P in rows}):
        bounds = [L * core.isqrt(1152 * P.places[0].V) for P in rows if P.L == L]
        print(f"L = {L}: {len(bounds)} rows, 2 L B from {2 * min(bounds):,} to {2 * max(bounds):,}, above q / 2 in {sum(2 * b > q // 2 for b in bounds)}; L B above q / 2 in {sum(b > q // 2 for b in bounds)}")
    P = born(1, 2, 3).P
    M, chance = np.exp(P.places[0].lnMZ / P.places[0].Z), lambda x: 1 - (1 - erfc(x / sqrt(2)))**1280
    print(f"An honest response fails if one of 1,280 normal values passes the bound. A session at 2 of 3 has {P.K} attempts, each flagged with chance 1 / {M:.3f}")
    print("deviations | chance by this rule | refusals by this rule | refusals in sessions with no fault")
    for x, count in ((4, 40), (4.5, 120), (6, 40)):
        r = pool.map(struck, [(("", 0), (), False, int(32 * x * x), f"honest/{x}/{n}") for n in range(count)], 1)
        print(f"{x} | 2^{log2(chance(x)):.1f} a response | {count * (1 - (1 - chance(x) / M)**P.K):.1f} of {count} | {sum(bool(w) for w, *_ in r)}")

    print("\nFive parts of the test at work, in suite 1 at 2 of 3. The other two, equal c and bound, refuse in the next table")
    print("fault | refusals in four sessions, and the first part that fails")
    for fault, words in ((("L", 0), "the product reads L = 1"), (("string", 0), "a bit of a kept ctilde flips after the flags"), (("skipped nonce", 0), "the sum skips the nonce"),
                         (("second part plus", 3), "the second part of the share gains 3"), (("wiped nonce", 0), "the nonce is wiped after the flags")):
        r = pool.map(struck, [(fault, (), False, 1152, f"parts/{n}") for n in range(4)], 1)
        print(words, "|", sum(bool(w) for w, *_ in r), *sorted({w for w, *_ in r}))

    print("\nOne coefficient gains a multiple of q. Suite 1 at 2 of 3 among {1, 2}, 24 sessions a row. Party 1 carries the piece of {2} at weight 2 and that of {3} at weight 1")
    print("place | value | sums in e | part left out | refusals | responses that left | on the first attempt | that Accept refuses with no fault")
    c100, s15, names = multiple(100), multiple(2**15), {"": "no fault", "challenge": "first challenge", (2,): "piece of {2}", (3,): "piece of {3}"}
    for place, value, words, wrap, drops in [("", 0, "none", False, [()]),
                                            ("challenge", q, "q", False, [("equal c",)]),
                                            ("challenge", c100, f"100 modulo 2^64, {c100.bit_length()} bits", False, [(), ("equal c",)]),
                                            ((2,), 32 * q, "32 q", False, [("first part",)]),
                                            ((2,), s15, f"2^15 modulo 2^64, {s15.bit_length()} bits", False, [(), ("first part",)]),
                                            ((2,), 32 * q, "32 q", True, [(), ("first part",)]),
                                            ((3,), 32 * q, "32 q", True, [("first part",)]), ((3,), 64 * q, "64 q", True, [("first part",)])]:
        for drop in drops:
            r = pool.map(struck, [((place, value), drop, wrap, 1152, f"multiple/{n}") for n in range(24)], 1)
            print(names[place], "|", words, "|", "wrap at 64 bits" if wrap else "exact", "|", *drop or ["none (control)"], "|",
                  sum(bool(w) for w, *_ in r), *sorted({w for w, *_ in r} - {""}), *(f"| {sum(x[j] for x in r)}" for j in (1, 2, 3)), flush=True)
    key, passed = born(143, 2, 3), np.zeros(3, int)
    x, S = shaped.ShapedSigner(key.shares[1]), (1, 2)
    for n in range(24):
        y, ahead = x.shaped(Record(S=S, tk=fresh(f"shaped/{n}", 64)), 0)
        c, share = fips.sample_in_ball(65, fresh(f"shaped/c/{n}", 48)), x.constants(S)[0]
        with changed("times", exact):
            wrong = c + at_zero(256, c100)
            low = shaped.exponent(key.P, wrong, share, y, ahead) % 2**70
            with changed_in(shaped, "exponent", lambda *_: low):
                uncapped = shaped.accept(key.P, wrong, share, y, ahead, [0] * 70)
            passed += [shaped.accept(key.P, c, share, y, ahead, [0] * 70), shaped.accept(key.P, wrong, share, y, ahead, [0] * 70), uncapped]
    print("suite 15, shaped, Accept alone on the best coins, 24 nonces: passes with no fault %d; with the multiple of 86 bits on c %d; the same if e is read modulo 2^70 %d" % tuple(passed))

    print("\nFlags are not tested. Suite 2 at 2 of 2 with the whole test and fewer attempts, and the coordinator asks for no response")
    r = pool.map(flag, [(("share times", 20), 5, n) for n in range(40)], 1)
    print(f"K = 5, the share is 20 times too long: {sum((f != d).sum() for *_, f, d in r)} of {40 * 5} flags differ from the true verdicts,",
          f"at the places {sorted({int(k) for *_, f, d in r for k in np.flatnonzero(f != d)})}")
    key = born(34, 2, 2, "key", 3)
    true = key.shares[1].pieces[2,][:256]
    for words, size in (("coefficient 0 of the first nonce gains 255 q", 255 * q), ("no fault (control)", 0)):
        r = pool.map(flag, [(("nonce", size), 3, n) for n in range(12000 if size else 1500)], 50)
        print(f"K = 3, {words} | coefficients right in the first polynomial of the share:",
              ", ".join(f"{int((fitted(r[:m], 255 * q, key.P) == true).sum())} of 256 after {m} sessions" for m in (1500, 3000, 6000, 12000) if m <= len(r)), flush=True)
