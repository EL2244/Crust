#!/usr/bin/env python3
"""Two builds of Rime that compute a step differently, on the Python reference at full size (suite 1).
Run: python3 randomness-rime-builds.py      (about seven minutes on four cores)

Party 1 is honest and runs another build, which makes its slip at each use inside Sign, in Steer too unless the label
says otherwise. Its other steps and all other parties run the reference. In the second table a wrong constant or table
serves in all steps of its holder. The coordinator knows both builds, reads the messages and goes on where pad seeds do not open. In each attempt that all signers answered it adds the responses.
If the masks cancel, L times the sum shows (c' - c) times L times the share of party 1 modulo L, for the challenge c' of
its build. The second part follows from the opened sum and the public images."""
from contextlib import nullcontext
from dataclasses import replace
from multiprocessing import Pool

from _rime_fractions import *


def short_signs(_, level, ctilde):
    """SampleInBall of ML-DSA-65 on six bytes of signs, so that the last of the 49 terms is always +1."""
    stream, c = fips.shake256(ctilde), np.zeros(256, np.int64)
    signs = int.from_bytes(stream.read(8)[:6], "little")
    for i in range(207, 256):
        while (j := stream.read(1)[0]) > i:
            pass
        c[i], c[j] = c[j], 1 - 2 * (signs >> i - 207 & 1)
    return c


class Unmoved(suites.Params):
    moves = 0


def with_row(a, **row):
    P = replace(a.g.P, places=(replace(a.g.P.places[0], **row),))
    return Record(**vars(a) | {"g": Record(**vars(a.g) | {"P": P})})


def after_steer(steer, g, mu, w):
    """The pick of the reference, and a challenge from another hash of its ctilde for Accept and the response."""
    pick = steer(g, mu, w)
    return pick and Record(**vars(pick) | {"c": fips.sample_in_ball(65, pick.ctilde + b"\0")})


BUILDS = {
    "the reference": nullcontext,
    "c loses its term X^255": lambda: changed("sample_in_ball", lambda f, level, x: f(level, x) * (np.arange(256) < 255)),
    "the last sign of c is +1": lambda: changed("sample_in_ball", short_signs),
    "c comes from another hash": lambda: changed("sample_in_ball", lambda f, level, x: f(level, x + b"\0")),
    "c comes from another hash after Steer alone": lambda: changed("steer", after_steer),
    "Steer moves no coefficient": lambda: changed("steer", lambda f, g, mu, w: f(Record(**vars(g) | {"P": Unmoved(**vars(g.P))}), mu, w)),
    "masks hash j before lb": lambda: changed("H", lambda f, P, tag, parts, *size: f(P, tag, parts[::-1] if tag == b"mask" else parts, *size)),
}


def wrong_table(): return changed("powers", lambda f, *a: [*(p := f(*a))[:35], p[34], *p[36:]])


class Other(sign.Signer):
    """A refusal at Sign sends nothing and keeps its reason."""

    def __init__(self, a, build, table=nullcontext):
        super().__init__(a)
        self.build, self.table, self.refused = BUILDS[build], table, ""

    def reveal(self, request, approves):
        with self.table():
            return super().reveal(request, approves)

    def sign(self, request):
        try:
            with self.build(), self.table():
                return super().sign(request)
        except Abort as e:
            self.refused = str(e)


def row_digest(P):
    place = P.places[0]
    tables = core.powers(place.Z, 64, 192), core.table(32 * place.V, 1), core.table(place.V, 1)
    return core.HK(b"row", [repr((P.K, place.V, P.hid, place.lnMZ, place.nom, P.tilt, P.off, place.nb, tables)).encode()])


def digest_in_ssid(): return changed("session_id", lambda f, g, *a, **k: core.H(g.P, b"session-row", [f(g, *a, **k), row_digest(g.P)]))


def one(job):
    """One session. Gives the attempts on which both builds pick one hash, whether it signs, how many sums are short,
    and c' - c with the lifted sum modulo L for each short sum that is not 0 modulo L."""
    size, S, build, swapped, hedge, n = job
    key = born(*size)
    P, g, slip = key.P, key.g, dict(lnMZ=30230 * 10**6)
    shares = {i: with_row(key.shares[i], **slip) if i in swapped and "P" not in swapped else key.shares[i] for i in S}
    signers = {i: Other(shares[i], build if i == 1 else "the reference", wrong_table if (i, "P") == swapped else nullcontext) for i in S}
    with digest_in_ssid() if hedge else nullcontext(), changed("require", lambda f, holds, why, *who: why == "opening" or f(holds, why, *who)):
        co, values, _ = session(signers, b"approved", job)
    if refused := [x.refused for x in signers.values() if x.refused]:
        return Record(K=P.K, refused=refused)
    sums = core.opened(P, co.total, [m.pad for m in co.m.values()])
    with BUILDS[build]():
        theirs = [sign.steer(g, co.mu, w) for w in sums]
    same = sum(getattr(a, "ctilde", None) == getattr(b, "ctilde", None) for a, b in zip(co.picks, theirs))
    got, short, shown = {i: responses(P, v) for i, v in values.items()}, 0, []
    for k in (k for k in got[1] if co.picks[k] and all(k in got[i] for i in S)):
        c = {i: theirs[k].c if i == 1 else co.picks[k].c for i in S}
        x = lift(g, sum(got[i][k] for i in S), sums[k], [(c[i], share_image(g, i, S)) for i in S])
        short += is_short(x)
        if is_short(x) and (x % P.L).any():
            shown.append((theirs[k].c - co.picks[k].c, x % P.L))
    try:
        sig = co.finish(values)
    except Abort:
        sig = None
    return Record(same=same, K=P.K, signs=bool(sig) and verifies(g, b"approved", sig), short=short, shown=shown, sent=len(got[1]), refused=[])


def shows(size, S, corrupt, shown):
    """What the sums show modulo each prime factor of L, against the true pieces. Where c' - c has even weight, the
    equations modulo 2 reach rank 255 at most, which leaves open a flip of all bits of a polynomial."""
    key, out = born(*size), []
    for p in (p for p in (2, 3) if key.P.L % p == 0):
        found, rows = "nothing", []
        for d, x in shown:
            weights, x = hidden_part(key.P, 1, S, held_by(key, corrupt), d, x)
            sets = [U for U, w in weights.items() if w % p]
            if sets and (d % p).any():
                true, names = sum(weights[U] * pieces(key)[U] for U in sets), " + ".join("".join(map(str, U)) for U in sets)
                rows.append((matrix(d), x))
                if (s := solve_mod(p, [(d, x)])) is not None:
                    found = f"{names}, {right(s, true, p)}"
                    break
                if p == 2 and (s := solve_bits(rows)) and s[1] == 255:
                    found = f"{names}, {right_up_to_ones(s[0], true)} of 11 polynomials up to a flip, sums used: {len(rows)}"
                    break
        out.append(f"mod {p}: {found}")
    return "; ".join(out)


def table(rows, second=False):
    for size, S, corrupt, build, swapped, hedge, count in rows:
        r = pool.map(one, [(size, S, build, swapped, hedge, n) for n in range(count)], 1)
        words = f"{size[1]} of {size[2]}, K = {r[0].K} | {set(S)} | {set(corrupt) or 'none'} | {build}"
        if second:
            words = f"{'bound' if size[0] > 128 else 'plain'} | {build} | {'entry 35 of P at 1' if 'P' in swapped else f'lnMZ at {set(swapped)}' if swapped else 'none' + ' (control)' * (build == 'the reference')} | {'yes' if hedge else 'no'}"
        if refused := [why for x in r for why in x.refused]:
            print(words, f"| {count} | {len(refused)} of {count * len(S)} Sign requests are refused, with no flag:", *set(refused))
            continue
        rate = sum(x.same for x in r) / (r[0].K * count)
        print(words, f"| {count} | {rate:.3f}, {rate**r[0].K:.3f} | {sum(x.same == x.K for x in r)} | {sum(x.sent for x in r)} | {sum(x.short > 0 for x in r)} |",
              sum(x.signs for x in r), "|", sum(bool(x.shown) for x in r), "|", shows(size, S, corrupt, [y for x in r for y in x.shown]), flush=True)


if __name__ == "__main__":
    small, large, few = (1, 2, 3), (1, 3, 5), (33, 3, 5, "key", 12)
    for size in (small, large, few, (129, 2, 3)):
        born(*size)
    pool = Pool(4)
    tail = ("sessions | share of attempts with one pick in both builds, and its K-th power | sessions with all picks equal | flags set and masked responses of party 1 | "
            "sessions with a short sum | that sign | with a short sum that is not 0 modulo L | pieces that show, by their sets, and coefficients right")
    same, drops, signs, _, late = list(BUILDS)[:5]
    print("size | signers | corrupt | build of party 1 |", tail)
    table([(small, (1, 2), (), build, (), False, 40) for build in BUILDS])
    table([(large, (1, 2, 3), (), same, (), False, 4), (large, (1, 2, 3), (), late, (), False, 4), (large, (1, 2, 4), (4, 5), late, (), False, 4),
           (large, (1, 2, 3), (), drops, (), False, 36), (large, (1, 2, 4), (4, 5), drops, (), False, 36), (large, (1, 2, 3), (), signs, (), False, 12)])
    table([(few, S, (4, 5), signs, (), False, 60) for S in ((1, 2, 3), (1, 2, 4))])
    print("In this table the rows on the reference are the controls, and K = 12 is the option of fewer attempts.")
    print("\nA digest of the row and its tables in ssid, at 2 of 3 among {1, 2}. A wrong lnMZ has two digits swapped, 30230 for 30320, and a wrong entry of P repeats the one before it.")
    print("form | code of party 1 | wrong values | digest |", tail)
    table([(size, (1, 2), (), same, swapped, hedge, 12) for size in (small, (129, 2, 3)) for swapped, hedge in (((1,), False), ((1,), True), ((), True))], True)
    table([(small, (1, 2), (), same, (1, "P"), False, 12), (small, (1, 2), (), same, (1, "P"), True, 12), (small, (1, 2), (), same, (1, 2), True, 12), (small, (1, 2), (), drops, (), True, 12)], True)
