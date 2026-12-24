#!/usr/bin/env python3
"""Cheaters that spoil sessions or the key of Rime under all its rules and are not named, and twin sessions.
Run: python3 attacks-rime-spoilers.py      (it imports code/rime/reference; about four minutes on four cores)

Honest parties run the reference of suite 1. Cheaters are subclasses that read their own state and, where a play says
so, the replies that honest signers have sent. A session signs if the coordinator outputs a signature that the verifier
of the package cryptography accepts, and a play stops if one of its tests names a party. The play on a false response
takes Mask as a random function: its second world moves each mask by the error, as the proof of Proposition V5 in
proofs/rime-variants.md does, and its control has no masks. In twin sessions the coordinator lies and nobody is corrupt."""
import copy
from math import exp
from multiprocessing import Pool

from _rime_play import *


def run(signers, name, late=(), show=None):
    """One session. The signers in late answer Sign after the others, whose accept bits they are shown."""
    g = next(iter(signers.values())).g
    co = sign.Session(g, {i: x.offer(fresh(f"{name}/offer/{i}", 48)) for i, x in signers.items()})
    asks = co.commit_requests({i: fresh(f"{name}/salt/{i}") for i in signers})
    seen = [{i: signers[i].commit(b, fresh(f"{name}/next/{i}", 48)) for i, b in asks.items()}]
    co.take_commitments(seen[-1])
    seen.append({i: signers[i].reveal(b, yes) for i, b in co.reveal_requests(b"", b"m").items()})
    asks = co.sign_requests(seen[-1])
    values = {i: signers[i].sign(b) for i, b in asks.items() if i not in late}
    for i in late:
        signers[i].others = [set(responses(g.P, v)) for v in values.values()]
        values[i] = signers[i].sign(asks[i])
    seen.append(dict(sorted(values.items())))
    sig = co.finish(seen[-1])      # It raises Abort if a test fails.
    return Record(co=co, seen=seen, signs=bool(sig) and verifies(g, b"m", sig), flags={i: m.flags for i, m in co.m.items()})


def combined(co):
    """The attempts that all signers accepted, and how many of them give a signature."""
    ks = [k for k in range(co.P.K) if all(k in m.z for m in co.m.values())]
    sigs = [core.combine(co.g, co.picks[k], (co.picks[k].offset + sum(m.z[k] for m in co.m.values())) % q) for k in ks]
    return len(ks), sum(bool(s) and verifies(co.g, b"m", s) for s in sigs)


# False rejections. A cheater sets its accept bits by a plan, and answers truly where it sets one.

class Rejecter(sign.Signer):
    def __init__(self, a, plan): super().__init__(a); self.plan = plan

    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        p = exp(-self.P.places[0].lnMZ / self.P.places[0].Z)
        for k in nonces:
            u = core.num(core.HK(b"shared by the cheaters", [s.ssid, le(k, 2)], 8)) / 2**64
            if self.plan == "sees":      # no pass where both others pass, and such rates elsewhere that all pairs look alike
                s.flags[k] = u < [p * (1 - 2 * p) / (1 - p)**2, p / (1 - p), 0][sum(k in x for x in self.others)]
            elif self.plan == "plain":      # the same with one rate elsewhere
                s.flags[k] = u < p / (1 - p**2) and not all(k in x for x in self.others)
            else:
                s.flags[k] = {"low": u < p, "high": u >= 1 - p, "none": False}[self.plan]
        return core.pack(s.flags, 1)


def rejections(job):
    plans, n = job
    key = born(1, 3, 5)
    signers = {i: Rejecter(key.shares[i], plans[i]) if i in plans else sign.Signer(key.shares[i]) for i in (1, 2, 3)}
    r = run(signers, f"reject/{n}", late=[i for i in plans if plans[i] in ("sees", "plain")])
    a, b, c = r.flags.values()
    return [r.signs, sum(map(bool, r.co.picks)), *(int(x.sum()) for x in (a, b, c, a & b, a & c, b & c, a & b & c))]


# A false masked response. Two worlds give the coordinator the same bytes.

class Adder(sign.Signer):
    def responses(self, s, nonces, wanted):
        true = split(super().responses(s, nonces, wanted), 3680)
        return b"".join(core.pack_mod_q((core.unpack(z, 23) + error(k)) % q) for k, z in zip(map(int, np.flatnonzero(wanted)), true))


def error(k): return core.unpack(fresh(f"error/{k}", 3680), 23) % q


def world(cheater, masks):
    """2 of 3, signers 1 and 2. In the world where 2 cheats, the mask of attempt k is moved by the error, which keeps it uniform."""
    key = born(1, 2, 3)
    signers = {i: (Adder if i == cheater else sign.Signer)(key.shares[i]) for i in (1, 2)}
    moved = {}

    def labels(H, P, tag, parts, *size):
        out = H(P, tag, parts, *size)
        if tag == b"mask":
            moved[out] = core.num(parts[1])
        return out

    def mask(old, P, pair, i, j, label): return (old(P, pair, i, j, label) + (cheater == 2) * error(moved[label])) % q * masks
    with changed("H", labels), changed("mask", mask):
        r = run(signers, "worlds")
    return r, [i for i in (1, 2) if not all(fits(r.co, i, k) for k in r.co.m[i].z)]


def fits(co, i, k):
    """The test of a bare response: A L z - c times the image of the share lies near L times the committed cells."""
    P, m = co.P, co.m[i]
    w = core.opened(Record(cells=True, T=1, n2=P.n2), m.sw, [m.pad])[k]
    Az = core.image(P, co.g.rho, np.concatenate([P.L * m.z[k] % q, np.zeros(P.n2, np.int64)]))
    gap = core.centred((P.L * w - Az + core.times(co.picks[k].c, core.share_image(P, co.g.images, i, co.S))) % q)
    return np.abs(gap).max() < P.L * (8 * P.places[0].V**0.5 + 4100)


# A spoiled key. The dealer of a piece lists its image plus a vector, and cheaters certify with no test.

class Cheater(keygen.Party):
    shift = {}

    def padded_images(self):
        true = super().padded_images()
        if not true:
            return true
        pad = self.image_pad(self.i, self.opening, len(true))
        images = dict(zip(core.dealt(self.P, self.i), split(xor(true, pad)[64:], keygen.image_size(self.P))))
        for U in images.keys() & self.shift.keys():
            images[U] = core.pack_mod_q((core.unpack(images[U], 23) + self.shift[U](self.rho)) % q)
        return xor(bytes(64) + b"".join(images.values()), pad)

    def certify(self):
        with changed("load", lambda old, *a: None):
            return super().certify()


class Helper(sign.Signer):
    """It adds c x to its responses."""

    def __init__(self, a, x): super().__init__(a); self.x = x

    def responses(self, s, nonces, wanted):
        true = split(super().responses(s, nonces, wanted), 3680)
        ks = map(int, np.flatnonzero(wanted))
        return b"".join(core.pack_mod_q((core.unpack(z, 23) + core.times(s.picks[k].c, self.x)) % q) for k, z in zip(ks, true))


X = core.unpack(fresh("another short vector", 480), 3) - 4


def spoiled(T, N, corrupt, U, how):
    """A run in which the dealer of U shifts its image. Gives the shares, or the reason why an honest party refuses."""
    P = suites.params(suites.suite_of(1), T, N)
    shift = {"uniform": lambda rho: core.unpack(fresh("uniform", 4416), 23),
             "image": lambda rho: core.image(P, rho, np.concatenate([X, np.zeros(P.n2, np.int64)]))}.get(
        how, lambda rho: core.unpack(fresh("wide", 3072), 16) * (2 * how + 1) // 2**16 - how)      # entries from -how to how
    seeds = {i: fresh(f"spoil/seed/{i}") for i in range(1, N + 1)}
    description = keygen.describe(P, b"spoil", [keygen.identity(x)[0] for x in seeds.values()])
    parties = {i: (Cheater if i in corrupt else keygen.Party)(x, description, fresh(f"spoil/run/{i}")) for i, x in seeds.items()}
    parties[core.dealer(P, U)].shift = {U: shift}
    co, messages = keygen.Coordinator(description), {i: p.message() for i, p in parties.items()}
    try:
        for _ in range(4):
            messages = {i: parties[i].step(b) for i, b in co.replies(messages).items()}
    except Abort as e:
        assert (str(e), e.party) == ("piece", 0)
        return "control: an honest holder refuses at (V8)"
    data = co.recovery_data(messages)
    shares = {i: keygen.recover(seeds[i], description, data) for i in seeds if i not in corrupt}
    g = keygen.check(data)
    for i in corrupt:      # A cheater loads its pieces against the images that they have.
        own = copy.copy(g)
        own.images = g.images | {U: (g.images[U] - shift(g.rho)) % q}
        shares[i] = keygen.load(own, i, keygen.open_box(seeds[i], g.gid, i, g.boxes[i]))
        shares[i].g = g
    return shares


def spoil(job):
    T, N, corrupt, U, how, S, helps, count = job
    shares, total = spoiled(T, N, corrupt, U, how), np.zeros(3, int)
    assert isinstance(shares, str) == (len(corrupt) <= N - T)
    if isinstance(shares, str):
        return shares
    for n in range(count):
        r = run({i: Helper(shares[i], X) if i == helps else sign.Signer(shares[i]) for i in S}, f"spoil/{n}")
        total += r.signs, *combined(r.co)
    share = total[2] / total[1]
    assert share > 0.8 if how == 0 or helps else 0 < share < 0.2 if isinstance(how, int) else share == 0
    return f"{total[0]} of {count} sessions sign, {total[2]} of {total[1]} accepted attempts combine"


# Twin sessions: nobody is corrupt, and the coordinator shows two sums that differ in the first attempt alone.

def twins(shift):
    key = born(1, 2, 2)
    signers = {i: sign.Signer(a) for i, a in key.shares.items()}
    cos = {i: sign.Session(key.g, handles) for handles in [{i: x.offer(fresh(f"twins/{i}", 48)) for i, x in signers.items()}] for i in signers}
    values = {i: signers[i].commit(b, fresh(f"twins/next/{i}", 48)) for i, b in cos[1].commit_requests(dict.fromkeys(signers, bytes(32))).items()}
    for co in cos.values():
        co.take_commitments(values)
    cos[2].m[1].sw = (cos[2].m[1].sw + shift * (np.arange(len(cos[2].m[1].sw)) < 1536)) % 1024
    opened = {i: signers[i].reveal(cos[i].reveal_requests(b"", b"m")[i], yes) for i in signers}
    z = {i: responses(key.P, signers[i].sign(cos[i].sign_requests(opened)[i])) for i in signers}
    same = [k for k, (a, b) in enumerate(zip(cos[1].picks, cos[2].picks)) if a and b and a.ctilde == b.ctilde]
    both = [k for k in same if k in z[1] and k in z[2]]
    sigs = [core.combine(key.g, cos[1].picks[k], (cos[1].picks[k].offset + z[1][k] + z[2][k]) % q) for k in both]

    def completes(l):
        """What the seed of party l would give: it takes the mask off the responses of the other party, and adds its own."""
        i, a = 3 - l, key.shares[l]
        tk, done = core.H(key.P, b"token", [key.g.gid, le(l, 2), cos[i].m[l].hd, bytes(32)]), 0
        for k in both:
            pick, y = cos[i].picks[k], sign.Signer(a).nonce(Record(tk=tk), k)[:1280]
            total = pick.offset + unmasked({l: a}, i, (1, 2), label(cos[i]), k, z[i][k]) + y + core.times(pick.c, core.centred(rest(key, {l}, (1, 2))))
            sig = core.combine(key.g, pick, total % q)
            done += bool(sig) and verifies(key.g, b"m", sig)
        return done
    return label(cos[1]) == label(cos[2]), len(same), len(both), sum(map(bool, sigs)), completes(1), completes(2)


if __name__ == "__main__":
    pool, P = Pool(4), born(1, 3, 5).P
    p = exp(-P.places[0].lnMZ / P.places[0].Z)
    print(f"False rejections at 3 of 5, signers 1, 2 and 3, twelve sessions. Honest rates: one signer {p:.2f}, two {p**2:.2f}, three {p**3:.2f}.")
    print("cheaters | sessions that sign | share of attempts that pass at 1, 2, 3 | at 12, 13, 23 | at all three")
    for words, plans in (("none (control)", {}), ("2 and 3 divide the attempts, and see no reply", {2: "low", 3: "high"}),
                         ("3 alone, after it has seen the accept bits of 1 and 2", {3: "sees"}),
                         ("the same, with no care for the rates of pairs", {3: "plain"}), ("3 alone, with no view of them", {3: "none"})):
        t = np.sum(pool.map(rejections, [(plans, n) for n in range(12)], 1), 0)
        rate = [f"{x / t[1]:.2f}" for x in t[2:]]
        print(words, "|", t[0], "of 12 |", " ".join(rate[:3]), "|", " ".join(rate[3:6]), "|", rate[6])
        assert t[0] == (0 if plans else 12) and ("none" in plans.values() or all(abs(x / t[1] - p) < 0.05 for x in t[2:5]))
        alike = abs((t[6] + t[7]) / 2 / t[1] - p**2) < 0.03      # the mean rate of the two pairs with party 3
        assert (t[8] == 0) == bool(plans) and alike == (plans in ({}, {3: "sees"}))

    print("\nA false response at 2 of 3, signers 1 and 2. One of them adds an error to each response.")
    print("masks | the two worlds send equal bytes | signs | parties whose responses fail the test of a bare response: 1 cheats; 2 cheats")
    for masks in (1, 0):
        (a, x), (b, y) = world(1, masks), world(2, masks)
        print("yes" if masks else "no (control)", "|", a.seen == b.seen, "|", a.signs, b.signs, "|", x, ";", y)
        assert (a.seen == b.seen, a.signs or b.signs, x, y) == ((True, False, [1, 2], [1, 2]) if masks else (False, False, [1], [2]))

    print("\nA spoiled key. Unless a line says otherwise, all honest parties certify and recover, and no test names a party.")
    print("T of N | corrupt | the dealer adds to its image | signers | outcome")
    jobs = [(2, 2, {2}, (1,), how, (1, 2), helps, 16) for how, helps in ((0, 0), ("uniform", 0), (5000, 0), (6000, 0), ("image", 0), ("image", 2))]
    jobs += [(3, 4, {3, 4}, (1, 2), how, S, helps, 3) for how, S, helps in ((0, (1, 2, 3), 0), ("uniform", (1, 2, 3), 0), ("image", (1, 2, 3), 3),
                                                                            ("image", (1, 2, 3), 0), ("image", (1, 2, 4), 0))]
    jobs += [(3, 4, {3}, (1, 2), "image", (1, 2, 3), 3, 1), (2, 3, {1}, (3,), "image", (1, 2), 1, 1)]
    words = {0: "nothing (control)", "uniform": "a uniform vector", "image": "A x for a short x of its own"}
    for (T, N, C, U, how, S, helps, _), out in zip(jobs, pool.map(spoil, jobs, 1)):
        print(f"{T} of {N} |", *sorted(C), "|", words.get(how, f"a vector with entries up to {how}"), "|", *S, f"(party {helps} adds c x)" * bool(helps), "|", out)

    print("\nTwin sessions at 2 of 2. The sums differ in the first attempt alone, and each party answers its own.")
    print("sums | labels equal | attempts with equal challenges | of these accepted by both | signatures from their sums | with the seed of 1 | of 2")
    for shift in (1, 0):
        row = twins(shift)
        print("differ" if shift else "equal (control)", "|", " | ".join(map(str, row)))
        assert row[:2] == (not shift, 12 - shift) and bool(row[3]) != bool(shift) and row[4] and row[5]
