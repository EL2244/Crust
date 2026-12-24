"""Unaided Moulin: reads of keys, memories and disks over time (security/adaptive-attacks-unaided.md, section 5), and the leak of share conversion.

Run: python3 adaptive-moulin-unaided-reads.py   (about five minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). All are honest while they run, but in part 4. The adversary records the wire and later reads what a line names, and nothing else.
"The key" means that the adversary signs a message that nobody approved, for the stock verifier. Part 1 also tests A s1 + s2 = t.
Real: all messages, ML-KEM-1024, streams and pads. The lines marked so run on the lattice engine, and the others take the engine as ideal.
1. A1: decapsulation keys open the dealt points of a recorded resharing or key generation. Three tests of C1 refuse a host that keeps its key. The second program holds one, and HOST adds the others.
2. A2: the signers of a live batch hold a second sharing of s1. Old shares that were not erased give the key. The second program has no step 3 for old shares (section 9), so the play does the erasing.
3. A3: a form that stores the pairwise keys of the session itself.
4. Each conversion shows s1 under wide noise, and spends a consent at the honest dealer and at each new party. The count is measured on narrower masks and scaled.
"""
import math

import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, q, WHOLE

APART = K.Rule("no key is listed in both committees (9, C1)", ("reshare", " and not set(old.eks) & set(newc.eks)", ""))
HOST = K.Rule("no rule is dropped: a new party refuses keys that were drawn for a key generation (9) or serve another committee (1)",
              ("reshare", "ok = ok and all(s.rho == rho", "ok = ok and not place.for_keygen and place.serves is None and all(s.rho == rho"))
ONE_WAY = K.Rule("a stored pairwise key is derived one way (2)",
                 ("channel", 'return PRF(self.keys[j], "stored", min(self.idx, j), max(self.idx, j), self.sid).read(32)', "return self.keys[j]"))
narrow = lambda m: K.Rule("no rule: wide integers from Chain(%d)" % m, ("deal", "for k in range(4)], 1301, 13)", "for k in range(4)], 1301, %d)" % m))
NK, DEALT = 5895, 5901
PRF, Hash, kem = WHOLE.encoding.PRF, WHOLE.encoding.Hash, WHOLE.fips203


def is_key(g, secret):
    s = K.centred(secret[:2816], P).reshape(11, 256)
    return bool(np.abs(s).max() <= 4 and (WHOLE.signing.matrix(g.public.rho).abar(s % q) == g.public.t).all()) and K.judge_key(g.pk, s[:5])


def pair_key(s, context, i, j, dk):
    """The key of section 3.2 from the two recorded ciphertexts. dk maps the indices to the keys that were read. For a missing one a key of the adversary's own stands in."""
    own = kem.keygen(bytes(64))[1]
    ct = {(a, b): s.message(1, a, "kem")[b] for a, b in ((i, j), (j, i))}
    ctx = [context] + [ct[a, b] for a, b in sorted(ct)]
    return WHOLE.channel.xor(*(PRF(kem.decaps(dk.get(b, own), ct[a, b]), "pair", a, b, *ctx).read(32) for a, b in ct))


def point(s, sid, key, i, j):
    """The values modulo P and modulo q that i dealt to j."""
    data, cut, run = s.message(2, i, "dealt")[j], (44 * DEALT + 7) // 8, WHOLE.channel.Run(j, [i], keys={i: key})
    run.sid = sid
    return run.Decrypt(i, K.unpack(data[:cut], DEALT, P), K.unpack(data[cut:], 1301, q))


def at_zero(points, m):
    return sum(K.mul(v, w) if m == P else v * w % m for v, w in zip(points.values(), K.lagrange(list(points), m))) % m


def sid_of(g, s):
    return Hash("sid", *g.task, *s.got[0][0]["nonce"])


# ---- 1: decapsulation keys

def recorded_move(b, lasting, old_read, new_read, until=None, lattice=False):
    """Parties 1 and 2 of 2 of 3 move the key to 2 of 3. With lasting keys the same hosts keep their keys, so a read gives the key of an old and of a new place."""
    g = K.Group(b, "move", 2, 3)
    g.keygen(lattice)
    new = K.Group(b, "move/new", 2, 3, order=1)
    if lasting:
        for p, o in zip(new.places, g.places):
            p.ek, p.dk, p.for_keygen, p.serves = o.ek, o.dk, True, g.com
        new = K.Group(b, "move/new", 2, 3, order=1, places=new.places)
    s = g.open_reshare([1, 2], new, lattice=lattice).run(until)
    if s.aborts:
        return False, "refused by " + ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()))
    dk = {i: g[i].dk for i in old_read} | {128 + j: new[j].dk for j in new_read}
    got = lambda j: sum(point(s, sid_of(g, s), pair_key(s, Hash("task", *g.task), i, 128 + j, dk), i, 128 + j)[0] for i in (1, 2)) % P
    masks = at_zero({j: got(j) for j in (sorted(new_read) + [1, 2, 3])[:2]} if len(new_read) > 1 else {j: got(j) for j in (1, 2)}, P)
    return is_key(g, masks[:NK] + K.unpack(s.got[11][0]["load"], NK + 1301, P)[:NK])


def recorded_birth(T, N, read):
    """Each dealer's polynomial follows from the points that it sent to T others."""
    g = K.Group(WHOLE, "birth", T, N)
    s = g.keygen()
    dk, R = {i: g[i].dk for i in read}, 0
    for i in range(1, N + 1):
        R = R + at_zero({j: point(s, sid_of(g, s), pair_key(s, g.com.hash(), i, j, dk), i, j)[0] for j in [j for j in range(1, N + 1) if j != i][:T]}, P)
    return is_key(g, R[:NK] + K.unpack(s.got[17][0]["open"], NK + 2, P)[:NK])


def one_pair(read):
    """The points that old party 1 dealt to new party 2. The judge finds them as the sum that this party holds, less the points of the other dealer."""
    g, new = K.Group(WHOLE, "pair", 2, 3), K.Group(WHOLE, "pair/new", 2, 3, order=1)
    g.keygen()
    s = g.open_reshare([1, 2], new).run(until=3)
    held, sid = K.judge_memory(s, 130)["deal"].f.copy(), sid_of(g, s)
    truth = (held - point(s, sid, K.judge_memory(s, 2)["run"].keys[130], 2, 130)[0][:NK]) % P
    dk = {i: (new[i - 128] if i > 128 else g[i]).dk for i in read}
    return bool((point(s.run(), sid, pair_key(s, Hash("task", *g.task), 1, 130, dk), 1, 130)[0][:NK] == truth).all())


# ---- 2: memories and old shares

def live_batch(ended, early):
    """Parties 1 and 2 hold a ready batch. Host 1 is read if early is set. The key moves, the old places erase keys and stored shares, and then host 2 is read, with its new place."""
    g, new = K.Group(WHOLE, "live", 2, 3), K.Group(WHOLE, "live/new", 2, 3, order=1)
    g.keygen()
    sid, _ = g.batch([1, 2])
    first = g[1].batches[sid].s1.copy() if early else 0
    g.reshare([1, 2], new)
    for p in g.places:
        p.dk = p.hk = None
        p.shares.clear()
        if ended:
            p.batches.clear()
    later = [b.s1 for b in g[2].batches.values()] + [w * new[2].shares[new.name].sq.reshape(5, 256) % q for S in ([1, 2], [3, 2]) for w in K.lagrange(S, q)[1:]]
    return any(K.judge_key(new.pk, (first + x) % q) for x in later)


def old_shares(n):
    g, new = K.Group(WHOLE, "old", 3, 4), K.Group(WHOLE, "old/new", 3, 4, order=1)
    g.keygen()
    g.reshare([1, 2, 3], new)
    return is_key(g, at_zero({i: g[i].shares[g.name].sh for i in (2, 3, 4)[:n]}, P))


# ---- 3: stored session keys

def one_disk(b, wanted):
    """The disk of party 1 of 2 of 3, and the recorded key generation. The reader tries the stored pairwise keys, and the keys that its one decapsulation key gives."""
    g = K.Group(b, "disk", 2, 3)
    while True:
        s = g.open_keygen().run(until=2)
        wide = K.judge_memory(s, 1)["deal"].wide.copy()
        its, dg = K.judge_memory(s.run(until=23), 1), s.memory(0)["run"].dg
        held = its["deal"].f.copy()
        bare = (np.concatenate([its["conv"].m[0, :1280] + its["conv"].tie[0, :1280], its["conv"].m[:, 1280:].ravel()]) - wide) % P
        if s.run().passed():
            break
    sid, shown = sid_of(g, s), set()
    for keys in (g[1].shares[s.out[0]].keys, {j: pair_key(s, g.com.hash(), 1, j, {1: g[1].dk}) for j in (2, 3)}):
        dealt, got = {j: point(s, sid, keys[j], 1, j) for j in (2, 3)}, [point(s, sid, keys[j], j, 1)[0] for j in (2, 3)]
        own = (2 * dealt[2][0] - dealt[3][0]) % P                     # a line at 1, from its values at 2 and 3
        tests = {"points": ((own + sum(got))[:NK] % P == held).all(), "wide integers": (at_zero({j: v[1] for j, v in dealt.items()}, q) == wide % q).all(),
                 "the bare message of round 23": ((s.values(23, 1, "convert") - K.pad(1, [1, 2, 3], keys, 1301, P, "load", dg)) % P == bare).all()}
        shown |= {name for name, good in tests.items() if good}
    return len(shown) >= wanted, ", ".join(sorted(shown))


# ---- 4: conversions

def conversions(b, g, new, n, name):
    """Party 2 is corrupt. Each run of the move ends after the values Xi have opened. It shows s1 - wm and 21 sums <cw, s1> + wb, less the cheater's integers."""
    out = []
    for p in g.places + new.places:
        p.rand = K.Source("%s/%d/%d" % (name, p.i, p.for_keygen))
    for _ in range(n):
        s = g.open_reshare([1, 2], new).run(until=3)
        wide = s.memory(2)["deal"].wide.copy()
        s.run(until=16)
        mem = s.memory(0)
        out.append((mem["dq"] + wide[:1280], mem["deal"].cw, K.centred(K.unpack(s.got[15][0]["convert/y"], 21, P) - wide[1280:], P)))
    return out


def until_right(samples, right, step, most=10**9):
    """Least squares on all values so far, until the rounded fit passes the test or the samples end. Gives the count and the fit."""
    G, y, n = np.zeros((1280, 1280)), np.zeros(1280), 0
    while True:
        part = [next(samples) for _ in range(step)]
        W = np.concatenate([w for _, w, _ in part]).astype(float)
        G, y, n = G + W.T @ W + step * np.eye(1280), y + W.T @ np.concatenate([x for *_, x in part]) + sum(d for d, *_ in part), n + step
        fit = np.linalg.solve(G, y)
        if right(np.rint(fit).astype(np.int64)) or n >= most:
            return n, fit


def width(m):
    return 13.2 * math.hypot(*WHOLE.signing.chain_weights(m))


def in_the_clear(m, step, seed):
    """Step 2 of the signing functionality, with the sampler of the program."""
    rng = np.random.default_rng(seed)
    s1 = rng.integers(-4, 5, 1280)

    def samples():
        while True:
            wide = WHOLE.signing.chain_vector([WHOLE.encoding.G("draw", rng.bytes(32), k) for k in range(4)], 1301, m)
            cw = rng.integers(-128, 128, (21, 1280))
            yield s1 - wide[:1280], cw, cw @ s1 + wide[1280:]
    n, fit = until_right(samples(), lambda guess: (guess == s1).all(), step)
    return n, (fit - s1).std()


def on_messages(b, each):
    """The adversary stops when t - A s1 is short."""
    g, new = K.Group(b, "convert", 2, 3, {2}), K.Group(b, "convert/new", 2, 3, order=1)
    g.keygen()
    runs, A = sum(K.each([lambda k=k: conversions(b, g, new, each, "part %d" % k) for k in range(4)]), []), WHOLE.signing.matrix(g.public.rho)
    n, fit = until_right(iter(runs), lambda x: np.abs(K.centred(g.public.t - WHOLE.fips204.matvec(A.hat, x.reshape(5, 256)), q)).max() <= 4, 10, len(runs))
    return n, (fit - K.centred(K.judge_secret(g)[:1280], P)).std(), K.judge_key(g.pk, np.rint(fit).astype(np.int64))


def error_after(n, m):
    """The rule: n conversions give 21 n sums with weights of mean square 5,461.5 on 1,280 unknowns, and n values of each unknown."""
    return width(m) / math.sqrt(5461.5 * (21 * n - 1280) + n)


def main():
    KEY, OPEN = ("the key", "no key"), ("the points open", "they stay hidden")
    lasting = K.build(APART)
    K.table([("event", "1. lasting keys and none of the three tests, a recorded refresh on the lattice engine, the keys of hosts 1 and 2", lambda: recorded_move(lasting, True, {1, 2}, {1, 2}, lattice=True), KEY),
             ("event", "1. the same on the ideal engine, a run that ends after its loading", lambda: recorded_move(lasting, True, {1, 2}, {1, 2}, until=12), KEY),
             ("control", "1. the key of host 1 alone", lambda: recorded_move(lasting, True, {1}, {1}), KEY),
             ("control", "1. the keys of hosts 1 and 3, where 1 and 2 dealt", lambda: recorded_move(lasting, True, {1, 3}, {1, 3}), KEY),
             ("control", "1. lasting keys, the test that no key is in both committees, in a direct refresh", lambda: recorded_move(WHOLE, True, {1, 2}, {1, 2}), KEY),
             ("control", "1. lasting keys, the two tests at new parties", lambda: recorded_move(K.build(APART, HOST), True, {1, 2}, {1, 2}), KEY),
             ("control", "1. fresh keys, the keys of all new places", lambda: recorded_move(WHOLE, False, (), {1, 2, 3}), KEY),
             ("control", "1. fresh keys, one dealer's key and all new ones", lambda: recorded_move(WHOLE, False, {1}, {1, 2, 3}), KEY),
             ("event", "1. limit: fresh keys, the keys of both dealers and of two new parties", lambda: recorded_move(WHOLE, False, {1, 2}, {2, 3}), KEY),
             ("event", "1. limit: fresh keys, the keys of one dealer and one receiver", lambda: one_pair({1, 130}), OPEN),
             ("control", "1. the dealer's key alone", lambda: one_pair({1}), OPEN),
             ("control", "1. the receiver's key alone", lambda: one_pair({130}), OPEN),
             ("event", "1. beyond the bound: a recorded key generation, 2 of 3, all three keys", lambda: recorded_birth(2, 3, {1, 2, 3}), KEY),
             ("event", "1. 3 of 5, all five keys", lambda: recorded_birth(3, 5, {1, 2, 3, 4, 5}), KEY),
             ("control", "1. 2 of 3, two keys", lambda: recorded_birth(2, 3, {1, 2}), KEY),
             ("control", "1. 3 of 5, four keys", lambda: recorded_birth(3, 5, {1, 2, 3, 4}), KEY),
             ("control", "1. 3 of 3, all three keys", lambda: recorded_birth(3, 3, {1, 2, 3}), KEY),
             ("event", "2. a batch outlives its committee, one host read before the move and one after", lambda: live_batch(False, True), KEY),
             ("control", "2. the batch ends with the committee", lambda: live_batch(True, True), KEY),
             ("control", "2. the later read alone", lambda: live_batch(False, False), KEY),
             ("event", "2. limit: three old shares of 3 of 4 after a move", lambda: old_shares(3), KEY),
             ("control", "2. two old shares", lambda: old_shares(2), KEY),
             ("event", "3. stored session keys, one disk", lambda: one_disk(K.build(ONE_WAY), 3), ("all three show", "not all show")),
             ("control", "3. all rules", lambda: one_disk(WHOLE, 1), ("some show", "none shows"))])
    (n, error, good), (n13, error13, good13) = on_messages(K.build(narrow(3)), 70), on_messages(WHOLE, 60)
    assert abs(error13 / error_after(n13, 13) - 1) < 0.1
    K.table([("event", "4. masks from Chain(3), runs of a move beside one cheater", lambda: (good, "after %d conversions" % n), KEY),
             ("control", "4. masks from Chain(13)", lambda: (good13, "after %d conversions the error has deviation 2^%.1f, where the rule gives 2^%.1f" % (n13, math.log2(error13), math.log2(error_after(n13, 13)))), KEY)])
    clear = K.each([lambda: in_the_clear(3, 10, 1), lambda: in_the_clear(3, 10, 2), lambda: in_the_clear(4, 250, 1), lambda: in_the_clear(4, 250, 2)])
    for (count, seen), m, where in zip([(n, error)] + clear, (3, 3, 3, 4, 4), ["on messages"] + ["in the clear"] * 4):
        assert abs(seen / error_after(count, m) - 1) < 0.1
        print("4. Chain(%d), %s: s1 after %d conversions, at an error of deviation %.3f, where the rule gives %.3f" % (m, where, count, seen, error_after(count, m)))
    even = lambda m: 1280 / 21 + (width(m) / 0.1445)**2 / (21 * 5461.5)      # at the deviation 0.1445 all 1,280 values round well in half of the cases
    print("4. counts that suffice in half of the cases, by least squares and rounding alone (a search on t needs fewer): %d at Chain(3), %d at Chain(4), 2^%.1f at Chain(13), of width 2^%.1f" % (even(3), even(4), math.log2(even(13)), math.log2(width(13))))


main()
